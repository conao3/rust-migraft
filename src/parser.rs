use crate::error::Error;
use crate::model::model::{
    ColumnDef, ConstraintDef, ConstraintKind, EnumDef, FunctionDef, IndexDef, Schema, SequenceDef,
    TableDef, TriggerDef, ViewDef,
};
use pg_query::NodeEnum;
use pg_query::protobuf::{
    self, AlterTableType, ConstrType, FunctionParameterMode, KeywordKind, OnCommitAction,
    SortByDir, SortByNulls, VariableSetKind, a_const,
};

const MAX_IDENTIFIER: usize = 63;

pub fn parse_schema(sql: &str) -> Result<Schema, Error> {
    let parsed = pg_query::parse(sql, 0).map_err(|e| {
        let msg = e.to_string();
        let line = syntax_error_line(sql, &msg);
        Error::Syntax(format!("line {line}: {msg}"))
    })?;
    let mut builder = Builder::default();
    for raw in &parsed.protobuf.stmts {
        let Some(node) = raw.stmt.as_ref().and_then(|n| n.node.as_ref()) else {
            continue;
        };
        let line = first_token_line(sql, raw.stmt_location);
        builder.current_line = line;
        builder.statement(node).map_err(|e| with_line(e, line))?;
    }
    builder.finish()
}

fn with_line(err: Error, line: usize) -> Error {
    if line == 0 {
        return err;
    }
    let prefix = |m: String| {
        if m.starts_with("line ") {
            m
        } else {
            format!("line {line}: {m}")
        }
    };
    match err {
        Error::Syntax(m) => Error::Syntax(prefix(m)),
        Error::Unsupported(m) => Error::Unsupported(prefix(m)),
        Error::Invalid(m) => Error::Invalid(prefix(m)),
        other => other,
    }
}

fn line_at_byte(sql: &str, byte_offset: usize) -> usize {
    let end = byte_offset.min(sql.len());
    sql.as_bytes()[..end]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1
}

fn first_token_line(sql: &str, start_offset: i32) -> usize {
    let bytes = sql.as_bytes();
    let mut i = (start_offset.max(0) as usize).min(bytes.len());
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' | 0x0c => i += 1,
            b'-' if i + 1 < bytes.len() && bytes[i + 1] == b'-' => {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'*' => {
                i += 2;
                let mut depth = 1usize;
                while i < bytes.len() && depth > 0 {
                    if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                        depth += 1;
                        i += 2;
                    } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
            }
            _ => break,
        }
    }
    line_at_byte(sql, i)
}

fn scan_tokens(
    sql: &str,
) -> std::result::Result<Vec<pg_query::protobuf::ScanToken>, pg_query::Error> {
    if sql.bytes().all(|b| b.is_ascii_whitespace()) {
        return Ok(Vec::new());
    }
    pg_query::scan(sql).map(|r| r.tokens)
}

fn syntax_error_line(sql: &str, err_msg: &str) -> usize {
    if let Ok(tokens) = scan_tokens(sql) {
        if tokens.is_empty() {
            return 1;
        }
        if err_msg.ends_with("at end of input") {
            let last = tokens.last().expect("tokens is non-empty");
            return line_at_byte(sql, (last.end.max(0) as usize).min(sql.len()));
        }
        let mut lo = 0usize;
        let mut hi = tokens.len() - 1;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let end = (tokens[mid].end.max(0) as usize).min(sql.len());
            match pg_query::parse(&sql[..end], 0) {
                Ok(_) => lo = mid + 1,
                Err(pg_query::Error::Parse(m)) if m.ends_with("at end of input") => {
                    lo = mid + 1;
                }
                Err(_) => hi = mid,
            }
        }
        let offset = (tokens[lo].start.max(0) as usize).min(sql.len());
        return line_at_byte(sql, offset);
    }
    let mut line_starts = vec![0usize];
    for (idx, b) in sql.bytes().enumerate() {
        if b == b'\n' {
            line_starts.push(idx + 1);
        }
    }
    for k in (0..line_starts.len()).rev() {
        if scan_tokens(&sql[..line_starts[k]]).is_ok() {
            return k + 1;
        }
    }
    1
}

type Name = (String, String);

/// A function as parsed; its phase, dependency rank and enum references are resolved once every object is known.
struct PendingFunction {
    def: FunctionDef,
    min_args: usize,
    max_args: usize,
    type_refs: Vec<Name>,
    body_type_refs: Vec<Name>,
    body_refs: Vec<Name>,
    body_calls: Vec<(String, String, usize)>,
    line: usize,
}

struct PendingView {
    schema: String,
    name: String,
    definition: String,
    refs: Vec<Name>,
    line: usize,
}

struct PendingTrigger {
    def: TriggerDef,
    line: usize,
}

#[derive(Default)]
struct Builder {
    current_line: usize,
    schemas: Vec<String>,
    enums: Vec<EnumDef>,
    tables: Vec<TableDef>,
    indexes: Vec<IndexDef>,
    sequences: Vec<SequenceDef>,
    functions: Vec<PendingFunction>,
    views: Vec<PendingView>,
    triggers: Vec<PendingTrigger>,
}

impl Builder {
    fn finish(self) -> Result<Schema, Error> {
        let is_table = |(schema, name): &Name| {
            self.tables
                .iter()
                .any(|t| &t.schema == schema && &t.name == name)
        };
        let is_view = |(schema, name): &Name| {
            self.views
                .iter()
                .any(|v| &v.schema == schema && &v.name == name)
        };
        let is_enum = |(schema, name): &Name| {
            self.enums
                .iter()
                .any(|e| &e.schema == schema && &e.name == name)
        };
        for f in &self.functions {
            if f.type_refs.iter().any(is_view) {
                return Err(with_line(
                    Error::Unsupported("a function whose parameters or result name a view".into()),
                    f.line,
                ));
            }
            if f.body_refs.iter().any(is_view) || f.body_type_refs.iter().any(is_view) {
                return Err(with_line(
                    Error::Unsupported("a function whose SQL body reads a view".into()),
                    f.line,
                ));
            }
        }
        let functions = resolve_functions(&self.functions, is_table, is_enum)?;
        let mut triggers = Vec::new();
        for pending in self.triggers {
            let t = pending.def;
            let line = pending.line;
            let target = (t.schema.clone(), t.table.clone());
            if is_view(&target) {
                return Err(with_line(
                    Error::Unsupported("triggers on views".into()),
                    line,
                ));
            }
            if !is_table(&target) {
                return Err(with_line(
                    Error::Invalid(format!(
                        "relation \"{}.{}\" does not exist",
                        t.schema, t.table
                    )),
                    line,
                ));
            }
            if t.function[0] != "pg_catalog"
                && !functions.iter().any(|f| {
                    f.schema == t.function[0] && f.name == t.function[1] && f.args.is_empty()
                })
            {
                return Err(with_line(
                    Error::Invalid(format!(
                        "function {}.{}() does not exist",
                        t.function[0], t.function[1]
                    )),
                    line,
                ));
            }
            triggers.push(t);
        }
        let views = view_ranks(&self.views)?;
        Ok(crate::model::model::normalize_schema(Schema {
            schemas: self.schemas,
            enums: self.enums,
            sequences: self.sequences,
            tables: self.tables,
            indexes: self.indexes,
            functions,
            views,
            triggers,
        }))
    }

    fn relation_taken(&self, schema: &str, name: &str) -> bool {
        pg_class_taken_in(
            self.tables.iter(),
            &self.sequences,
            &self.views,
            &self.indexes,
            schema,
            name,
        )
    }

    fn type_taken(&self, schema: &str, name: &str) -> bool {
        self.enums
            .iter()
            .any(|e| e.schema == schema && e.name == name)
            || self
                .tables
                .iter()
                .any(|t| t.schema == schema && t.name == name)
            || self
                .views
                .iter()
                .any(|v| v.schema == schema && v.name == name)
            || self
                .sequences
                .iter()
                .any(|q| q.schema == schema && q.name == name)
    }

    fn create_sequence(&mut self, stmt: &protobuf::CreateSeqStmt) -> Result<(), Error> {
        let relation = stmt
            .sequence
            .as_ref()
            .ok_or_else(|| Error::Syntax("CREATE SEQUENCE without a name".into()))?;
        match relation.relpersistence.as_str() {
            "p" | "" => {}
            "t" => return Err(Error::Unsupported("CREATE TEMPORARY SEQUENCE".into())),
            "u" => return Err(Error::Unsupported("CREATE UNLOGGED SEQUENCE".into())),
            other => return Err(Error::Unsupported(format!("relpersistence {other}"))),
        }
        let (schema, name) = range_name(relation);
        if self.relation_taken(&schema, &name) {
            if stmt.if_not_exists {
                return Ok(());
            }
            return Err(Error::Invalid(format!(
                "relation \"{schema}.{name}\" already exists"
            )));
        }
        if self.type_taken(&schema, &name) {
            return Err(Error::Invalid(format!(
                "type \"{schema}.{name}\" already exists"
            )));
        }
        let options = sequence_options(&stmt.options)?;
        self.sequences.push(SequenceDef {
            schema,
            name,
            options,
        });
        Ok(())
    }

    fn create_function(&mut self, stmt: &protobuf::CreateFunctionStmt) -> Result<(), Error> {
        if stmt.is_procedure {
            return Err(Error::Unsupported("CREATE PROCEDURE".into()));
        }
        let (schema, name) = qualified_name(&stmt.funcname)?;
        let mut args = Vec::new();
        let mut type_refs = Vec::new();
        let mut min_args = 0usize;
        let mut max_args = 0usize;
        let mut variadic = false;
        for p in &stmt.parameters {
            let Some(NodeEnum::FunctionParameter(p)) = p.node.as_ref() else {
                return Err(Error::Syntax("function parameter".into()));
            };
            let t = p
                .arg_type
                .as_ref()
                .ok_or_else(|| Error::Syntax("function parameter without a type".into()))?;
            type_refs.extend(type_ref(t));
            let mode = FunctionParameterMode::try_from(p.mode)
                .unwrap_or(FunctionParameterMode::FuncParamDefault);
            if matches!(
                mode,
                FunctionParameterMode::FuncParamIn
                    | FunctionParameterMode::FuncParamInout
                    | FunctionParameterMode::FuncParamVariadic
                    | FunctionParameterMode::FuncParamDefault
            ) {
                args.push(type_sql(t)?.0);
                if mode == FunctionParameterMode::FuncParamVariadic {
                    variadic = true;
                } else {
                    max_args += 1;
                    if p.defexpr.is_none() {
                        min_args += 1;
                    }
                }
            }
        }
        if variadic {
            max_args = usize::MAX;
        }
        if let Some(t) = &stmt.return_type {
            type_refs.extend(type_ref(t));
        }
        let body_refs = stmt.sql_body.as_deref().map(range_vars).unwrap_or_default();
        let body_type_refs = stmt
            .sql_body
            .as_deref()
            .map(crate::ast::collect_type_names)
            .unwrap_or_default();
        let body_calls = stmt
            .sql_body
            .as_deref()
            .map(crate::ast::collect_func_calls)
            .unwrap_or_default();
        let mut full = stmt.clone();
        full.funcname = vec![name_node(&schema), name_node(&name)];
        full.replace = true;
        for p in &mut full.parameters {
            if let Some(NodeEnum::FunctionParameter(fp)) = p.node.as_mut()
                && let Some(t) = fp.arg_type.as_mut()
            {
                normalize_public_type(t);
            }
        }
        if let Some(t) = full.return_type.as_mut() {
            normalize_public_type(t);
        }
        let definition = deparse(NodeEnum::CreateFunctionStmt(Box::new(full.clone())))?;
        let mut head = full;
        head.replace = false;
        head.options.clear();
        head.sql_body = None;
        let signature = deparse(NodeEnum::CreateFunctionStmt(Box::new(head)))?;
        let args = args.join(", ");
        let def = FunctionDef {
            schema,
            name,
            args,
            signature,
            definition,
            after_tables: false,
            rank: "0000".to_string(),
            enum_refs: Vec::new(),
            call_refs: Vec::new(),
        };
        let pending = PendingFunction {
            def,
            min_args,
            max_args,
            type_refs,
            body_type_refs,
            body_refs,
            body_calls,
            line: self.current_line,
        };
        if let Some(i) = self.functions.iter().position(|f| {
            f.def.schema == pending.def.schema
                && f.def.name == pending.def.name
                && f.def.args == pending.def.args
        }) {
            if !stmt.replace {
                return Err(Error::Invalid(format!(
                    "function {}.{}({}) already exists",
                    pending.def.schema, pending.def.name, pending.def.args
                )));
            }
            self.functions[i] = pending;
        } else {
            self.functions.push(pending);
        }
        Ok(())
    }

    fn create_view(&mut self, stmt: &protobuf::ViewStmt) -> Result<(), Error> {
        let relation = stmt
            .view
            .as_ref()
            .ok_or_else(|| Error::Syntax("CREATE VIEW without a name".into()))?;
        match relation.relpersistence.as_str() {
            "p" | "" => {}
            "t" => return Err(Error::Unsupported("CREATE TEMPORARY VIEW".into())),
            other => return Err(Error::Unsupported(format!("relpersistence {other}"))),
        }
        let (schema, name) = range_name(relation);
        let mut full = stmt.clone();
        full.replace = false;
        full.view = Some(protobuf::RangeVar {
            schemaname: schema.clone(),
            ..relation.clone()
        });
        let definition = deparse(NodeEnum::ViewStmt(Box::new(full)))?;
        let refs = stmt.query.as_deref().map(range_vars).unwrap_or_default();
        let view = PendingView {
            schema,
            name,
            definition,
            refs,
            line: self.current_line,
        };
        if let Some(i) = self
            .views
            .iter()
            .position(|v| v.schema == view.schema && v.name == view.name)
        {
            if !stmt.replace {
                return Err(Error::Invalid(format!(
                    "relation \"{}.{}\" already exists",
                    view.schema, view.name
                )));
            }
            self.views[i] = view;
            return Ok(());
        }
        if self.relation_taken(&view.schema, &view.name) {
            return Err(Error::Invalid(format!(
                "relation \"{}.{}\" already exists",
                view.schema, view.name
            )));
        }
        if self.type_taken(&view.schema, &view.name) {
            return Err(Error::Invalid(format!(
                "type \"{}.{}\" already exists",
                view.schema, view.name
            )));
        }
        self.views.push(view);
        Ok(())
    }

    fn create_trigger(&mut self, stmt: &protobuf::CreateTrigStmt) -> Result<(), Error> {
        if stmt.isconstraint {
            return Err(Error::Unsupported("CREATE CONSTRAINT TRIGGER".into()));
        }
        let relation = stmt
            .relation
            .as_ref()
            .ok_or_else(|| Error::Syntax("CREATE TRIGGER without a table".into()))?;
        let (schema, table) = range_name(relation);
        let (mut fschema, fname) = qualified_name(&stmt.funcname)?;
        if stmt.funcname.len() == 1 && is_builtin_trigger_function(&fname) {
            fschema = "pg_catalog".to_string();
        }
        let mut full = stmt.clone();
        full.replace = false;
        full.relation = Some(protobuf::RangeVar {
            schemaname: schema.clone(),
            ..relation.clone()
        });
        full.funcname = vec![name_node(&fschema), name_node(&fname)];
        let definition = deparse(NodeEnum::CreateTrigStmt(Box::new(full)))?;
        let trigger = TriggerDef {
            schema,
            table,
            name: stmt.trigname.clone(),
            function: vec![fschema, fname, String::new()],
            definition,
        };
        let pending = PendingTrigger {
            def: trigger,
            line: self.current_line,
        };
        if let Some(i) = self.triggers.iter().position(|t| {
            t.def.schema == pending.def.schema
                && t.def.table == pending.def.table
                && t.def.name == pending.def.name
        }) {
            if !stmt.replace {
                return Err(Error::Invalid(format!(
                    "trigger \"{}\" for relation \"{}.{}\" already exists",
                    pending.def.name, pending.def.schema, pending.def.table
                )));
            }
            self.triggers[i] = pending;
        } else {
            self.triggers.push(pending);
        }
        Ok(())
    }

    fn statement(&mut self, node: &NodeEnum) -> Result<(), Error> {
        match node {
            NodeEnum::CreateSchemaStmt(stmt) => self.create_schema(stmt),
            NodeEnum::CreateEnumStmt(stmt) => self.create_enum(stmt),
            NodeEnum::CreateStmt(stmt) => self.create_table(stmt),
            NodeEnum::AlterTableStmt(stmt) => self.alter_table(stmt),
            NodeEnum::IndexStmt(stmt) => self.create_index(stmt),
            NodeEnum::CreateSeqStmt(stmt) => self.create_sequence(stmt),
            NodeEnum::CreateFunctionStmt(stmt) => self.create_function(stmt),
            NodeEnum::ViewStmt(stmt) => self.create_view(stmt),
            NodeEnum::CreateTrigStmt(stmt) => self.create_trigger(stmt),
            NodeEnum::VariableSetStmt(stmt) => check_variable_set(stmt),
            other => Err(Error::Unsupported(statement_name(other))),
        }
    }

    fn create_schema(&mut self, stmt: &protobuf::CreateSchemaStmt) -> Result<(), Error> {
        if !stmt.schema_elts.is_empty() {
            return Err(Error::Unsupported(
                "CREATE SCHEMA with schema elements".into(),
            ));
        }
        let name = stmt.schemaname.clone();
        if name.is_empty() {
            return Err(Error::Unsupported("CREATE SCHEMA AUTHORIZATION".into()));
        }
        if name == "public" {
            return Ok(());
        }
        if self.schemas.contains(&name) {
            if stmt.if_not_exists {
                return Ok(());
            }
            return Err(Error::Invalid(format!("schema \"{name}\" already exists")));
        }
        self.schemas.push(name);
        Ok(())
    }

    fn create_enum(&mut self, stmt: &protobuf::CreateEnumStmt) -> Result<(), Error> {
        let (schema, name) = qualified_name(&stmt.type_name)?;
        let mut values = Vec::new();
        for v in &stmt.vals {
            let value = string_value(v)?;
            if values.contains(&value) {
                return Err(Error::Invalid(format!(
                    "enum label \"{value}\" used more than once"
                )));
            }
            values.push(value);
        }
        if self.type_taken(&schema, &name) {
            return Err(Error::Invalid(format!(
                "type \"{schema}.{name}\" already exists"
            )));
        }
        self.enums.push(EnumDef {
            schema,
            name,
            values,
        });
        Ok(())
    }

    fn create_table(&mut self, stmt: &protobuf::CreateStmt) -> Result<(), Error> {
        let relation = stmt
            .relation
            .as_ref()
            .ok_or_else(|| Error::Syntax("CREATE TABLE without a name".into()))?;
        if !stmt.inh_relations.is_empty() {
            return Err(Error::Unsupported("CREATE TABLE ... INHERITS".into()));
        }
        if stmt.partspec.is_some() || stmt.partbound.is_some() {
            return Err(Error::Unsupported("partitioned tables".into()));
        }
        if stmt.of_typename.is_some() {
            return Err(Error::Unsupported("CREATE TABLE ... OF type".into()));
        }
        if !stmt.options.is_empty() {
            return Err(Error::Unsupported("CREATE TABLE ... WITH".into()));
        }
        if !stmt.tablespacename.is_empty() {
            return Err(Error::Unsupported("CREATE TABLE ... TABLESPACE".into()));
        }
        if !stmt.access_method.is_empty() {
            return Err(Error::Unsupported("CREATE TABLE ... USING".into()));
        }
        if !matches!(
            OnCommitAction::try_from(stmt.oncommit),
            Ok(OnCommitAction::Undefined | OnCommitAction::OncommitNoop)
        ) {
            return Err(Error::Unsupported("CREATE TABLE ... ON COMMIT".into()));
        }
        match relation.relpersistence.as_str() {
            "p" | "" => {}
            "t" => return Err(Error::Unsupported("CREATE TEMPORARY TABLE".into())),
            "u" => return Err(Error::Unsupported("CREATE UNLOGGED TABLE".into())),
            other => return Err(Error::Unsupported(format!("relpersistence {other}"))),
        }
        let (schema, name) = range_name(relation);
        if self.relation_taken(&schema, &name) {
            if stmt.if_not_exists {
                return Ok(());
            }
            return Err(Error::Invalid(format!(
                "relation \"{schema}.{name}\" already exists"
            )));
        }
        if self.type_taken(&schema, &name) {
            return Err(Error::Invalid(format!(
                "type \"{schema}.{name}\" already exists"
            )));
        }
        let mut table = TableDef {
            schema,
            name,
            columns: Vec::new(),
            constraints: Vec::new(),
        };
        let mut pending = Vec::new();
        for elt in &stmt.table_elts {
            match elt.node.as_ref() {
                Some(NodeEnum::ColumnDef(col)) => {
                    let (column, constraints) = column_def(col, &self.enums)?;
                    if table.columns.iter().any(|c| c.name == column.name) {
                        return Err(Error::Invalid(format!(
                            "column \"{}\" specified more than once",
                            column.name
                        )));
                    }
                    for c in constraints {
                        pending.push((Some(column.name.clone()), c));
                    }
                    table.columns.push(column);
                }
                Some(NodeEnum::Constraint(c)) => pending.push((None, c.as_ref().clone())),
                Some(other) => return Err(Error::Unsupported(statement_name(other))),
                None => {}
            }
        }
        for c in &stmt.constraints {
            if let Some(NodeEnum::Constraint(c)) = c.node.as_ref() {
                pending.push((None, c.as_ref().clone()));
            }
        }
        for (column, c) in pending {
            add_constraint(&mut table, column.as_deref(), &c, |cand, tbl| {
                table_holds_pg_class(tbl, cand) || self.relation_taken(&tbl.schema, cand)
            })?;
        }
        self.tables.push(table);
        Ok(())
    }

    fn alter_table(&mut self, stmt: &protobuf::AlterTableStmt) -> Result<(), Error> {
        if stmt.objtype != protobuf::ObjectType::ObjectTable as i32 {
            return Err(Error::Unsupported(alter_relation_name(stmt.objtype).into()));
        }
        let relation = stmt
            .relation
            .as_ref()
            .ok_or_else(|| Error::Syntax("ALTER TABLE without a name".into()))?;
        let (schema, name) = range_name(relation);
        let Some(idx) = self
            .tables
            .iter()
            .position(|t| t.schema == schema && t.name == name)
        else {
            if stmt.missing_ok && !self.relation_taken(&schema, &name) {
                for cmd in &stmt.cmds {
                    if let Some(NodeEnum::AlterTableCmd(cmd)) = cmd.node.as_ref() {
                        check_supported_alter_table_cmd(cmd)?;
                    }
                }
                return Ok(());
            }
            if self.relation_taken(&schema, &name) {
                return Err(Error::Invalid(format!(
                    "\"{schema}.{name}\" is not a table"
                )));
            }
            return Err(Error::Invalid(format!(
                "relation \"{schema}.{name}\" does not exist"
            )));
        };
        let (left, right) = self.tables.split_at_mut(idx);
        let (table, rest) = right.split_first_mut().expect("table index is valid");
        let enums = &self.enums;
        let sequences = &self.sequences;
        let views = &self.views;
        let indexes = &self.indexes;
        for cmd in &stmt.cmds {
            let Some(NodeEnum::AlterTableCmd(cmd)) = cmd.node.as_ref() else {
                continue;
            };
            alter_table_cmd(table, cmd, enums, |cand, tbl| {
                table_holds_pg_class(tbl, cand)
                    || pg_class_taken_in(
                        left.iter().chain(rest.iter()),
                        sequences,
                        views,
                        indexes,
                        &tbl.schema,
                        cand,
                    )
            })?;
        }
        Ok(())
    }

    fn create_index(&mut self, stmt: &protobuf::IndexStmt) -> Result<(), Error> {
        let relation = stmt
            .relation
            .as_ref()
            .ok_or_else(|| Error::Syntax("CREATE INDEX without a table".into()))?;
        if !stmt.index_including_params.is_empty() {
            return Err(Error::Unsupported("CREATE INDEX ... INCLUDE".into()));
        }
        if stmt.nulls_not_distinct {
            return Err(Error::Unsupported(
                "CREATE INDEX ... NULLS NOT DISTINCT".into(),
            ));
        }
        if !stmt.options.is_empty() {
            return Err(Error::Unsupported("CREATE INDEX ... WITH".into()));
        }
        if !stmt.table_space.is_empty() {
            return Err(Error::Unsupported("CREATE INDEX ... TABLESPACE".into()));
        }
        let (schema, table) = range_name(relation);
        let table_def = self
            .tables
            .iter()
            .find(|t| t.schema == schema && t.name == table)
            .ok_or_else(|| {
                Error::Invalid(format!("relation \"{schema}.{table}\" does not exist"))
            })?;
        let mut items = Vec::new();
        let mut columns: Vec<String> = Vec::new();
        for p in &stmt.index_params {
            let Some(NodeEnum::IndexElem(elem)) = p.node.as_ref() else {
                return Err(Error::Unsupported("index parameter".into()));
            };
            if !elem.name.is_empty() && !table_def.columns.iter().any(|c| c.name == elem.name) {
                return Err(Error::Invalid(format!(
                    "column \"{}\" does not exist",
                    elem.name
                )));
            }
            let (item, raw_col) = index_item(elem)?;
            items.push(item);
            let mut col = raw_col.clone();
            let mut pass = 0usize;
            while columns.contains(&col) {
                pass += 1;
                col = format!("{raw_col}{pass}");
            }
            columns.push(col);
        }
        let name = if stmt.idxname.is_empty() {
            choose_name(&table, &columns.join("_"), "idx", |n| {
                self.relation_taken(&schema, n)
            })
        } else {
            stmt.idxname.clone()
        };
        if self.relation_taken(&schema, &name) {
            if stmt.if_not_exists {
                return Ok(());
            }
            return Err(Error::Invalid(format!(
                "relation \"{schema}.{name}\" already exists"
            )));
        }
        let where_clause = match stmt.where_clause.as_deref() {
            Some(node) => Some(expr_sql(node)?),
            None => None,
        };
        let method = if stmt.access_method.is_empty() {
            "btree".to_string()
        } else {
            stmt.access_method.clone()
        };
        self.indexes.push(IndexDef {
            schema,
            table,
            name,
            unique: stmt.unique,
            method,
            items,
            where_clause,
        });
        Ok(())
    }
}

/// Resolves SQL-body function call ranks, transitive table dependencies, and referenced enum keys.
fn resolve_functions(
    functions: &[PendingFunction],
    is_table: impl Fn(&Name) -> bool,
    is_enum: impl Fn(&Name) -> bool,
) -> Result<Vec<FunctionDef>, Error> {
    let deps: Vec<Vec<usize>> = functions
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let mut edges = Vec::new();
            for (cschema, cname, nargs) in &f.body_calls {
                let candidates: Vec<usize> = functions
                    .iter()
                    .enumerate()
                    .filter_map(|(j, g)| {
                        (&g.def.schema == cschema
                            && &g.def.name == cname
                            && (g.min_args..=g.max_args).contains(nargs))
                        .then_some(j)
                    })
                    .collect();
                if candidates.iter().any(|&j| j != i) {
                    edges.extend(candidates.into_iter().filter(|&j| j != i));
                } else {
                    edges.extend(candidates);
                }
            }
            edges.sort_unstable();
            edges.dedup();
            edges
        })
        .collect();
    let mut after_tables: Vec<bool> = functions
        .iter()
        .map(|f| {
            f.type_refs.iter().any(&is_table)
                || f.body_type_refs.iter().any(&is_table)
                || !f.body_refs.is_empty()
        })
        .collect();
    let mut level = vec![0usize; functions.len()];
    let mut cycle_line = 0usize;
    for _ in 0..=functions.len() {
        let mut level_changed = false;
        for (i, d) in deps.iter().enumerate() {
            if !after_tables[i] && d.iter().any(|&j| after_tables[j]) {
                after_tables[i] = true;
            }
            let l = d.iter().map(|&j| level[j] + 1).max().unwrap_or(0);
            if l != level[i] {
                level[i] = l;
                if !level_changed {
                    cycle_line = functions[i].line;
                }
                level_changed = true;
            }
        }
        if !level_changed {
            for _ in 0..functions.len() {
                let mut prop = false;
                for (i, d) in deps.iter().enumerate() {
                    if !after_tables[i] && d.iter().any(|&j| after_tables[j]) {
                        after_tables[i] = true;
                        prop = true;
                    }
                }
                if !prop {
                    break;
                }
            }
            return Ok(functions
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    let mut enum_refs: Vec<Vec<String>> = f
                        .type_refs
                        .iter()
                        .chain(f.body_type_refs.iter())
                        .filter(|n| is_enum(n))
                        .map(|(s, n)| vec![s.clone(), n.clone()])
                        .collect();
                    enum_refs.sort();
                    enum_refs.dedup();
                    let mut call_refs: Vec<Vec<String>> = f
                        .body_calls
                        .iter()
                        .map(|(s, n, _)| vec![s.clone(), n.clone()])
                        .collect();
                    call_refs.sort();
                    call_refs.dedup();
                    FunctionDef {
                        after_tables: after_tables[i],
                        rank: format!("{:04}", level[i]),
                        enum_refs,
                        call_refs,
                        ..f.def.clone()
                    }
                })
                .collect());
        }
    }
    Err(with_line(
        Error::Invalid("functions that call each other in a cycle".into()),
        cycle_line,
    ))
}

/// Views ranked by how deep they read other views, so a view is created after the views it reads.
fn view_ranks(views: &[PendingView]) -> Result<Vec<ViewDef>, Error> {
    let index = |(schema, name): &Name| {
        views
            .iter()
            .position(|v| &v.schema == schema && &v.name == name)
    };
    let deps: Vec<Vec<usize>> = views
        .iter()
        .map(|v| v.refs.iter().filter_map(index).collect())
        .collect();
    let mut level = vec![0usize; views.len()];
    let mut cycle_line = 0usize;
    for _ in 0..=views.len() {
        let mut changed = false;
        for (i, d) in deps.iter().enumerate() {
            let l = d.iter().map(|&j| level[j] + 1).max().unwrap_or(0);
            if l != level[i] {
                level[i] = l;
                if !changed {
                    cycle_line = views[i].line;
                }
                changed = true;
            }
        }
        if !changed {
            return Ok(views
                .iter()
                .zip(level)
                .map(|(v, l)| ViewDef {
                    rank: format!("{l:04}"),
                    schema: v.schema.clone(),
                    name: v.name.clone(),
                    definition: v.definition.clone(),
                })
                .collect());
        }
    }
    Err(with_line(
        Error::Invalid("views that read each other in a cycle".into()),
        cycle_line,
    ))
}

fn sequence_number(node: Option<&protobuf::Node>) -> Result<i128, Error> {
    let text = match node.and_then(|n| n.node.as_ref()) {
        Some(NodeEnum::Integer(i)) => i.ival.to_string(),
        Some(NodeEnum::Float(f)) => f.fval.clone(),
        _ => return Err(Error::Syntax("sequence option without a number".into())),
    };
    text.parse()
        .map_err(|_| Error::Invalid(format!("invalid sequence number {text}")))
}

/// The full option clause of a sequence, with every default resolved.
fn sequence_options(options: &[protobuf::Node]) -> Result<String, Error> {
    let mut data_type = "bigint".to_string();
    let mut increment: i128 = 1;
    let mut min = None;
    let mut max = None;
    let mut start = None;
    let mut cache: i128 = 1;
    let mut cycle = false;
    for o in options {
        let Some(NodeEnum::DefElem(d)) = o.node.as_ref() else {
            continue;
        };
        let arg = d.arg.as_deref();
        match d.defname.as_str() {
            "as" => match arg.and_then(|n| n.node.as_ref()) {
                Some(NodeEnum::TypeName(t)) => data_type = type_sql(t)?.0,
                _ => return Err(Error::Syntax("AS without a type".into())),
            },
            "increment" => increment = sequence_number(arg)?,
            "minvalue" => min = arg.map(|a| sequence_number(Some(a))).transpose()?,
            "maxvalue" => max = arg.map(|a| sequence_number(Some(a))).transpose()?,
            "start" => start = Some(sequence_number(arg)?),
            "cache" => cache = sequence_number(arg)?,
            "cycle" => {
                cycle = match arg.and_then(|n| n.node.as_ref()) {
                    Some(NodeEnum::Boolean(b)) => b.boolval,
                    Some(NodeEnum::Integer(i)) => i.ival != 0,
                    _ => true,
                }
            }
            "owned_by" => {
                let none = matches!(arg.and_then(|n| n.node.as_ref()),
                    Some(NodeEnum::List(l)) if l.items.len() == 1
                        && string_value(&l.items[0]).is_ok_and(|v| v == "none"));
                if !none {
                    return Err(Error::Unsupported("CREATE SEQUENCE ... OWNED BY".into()));
                }
            }
            other => {
                return Err(Error::Unsupported(format!("CREATE SEQUENCE ... {other}")));
            }
        }
    }
    let (low, high): (i128, i128) = match data_type.as_str() {
        "smallint" => (i16::MIN.into(), i16::MAX.into()),
        "integer" => (i32::MIN.into(), i32::MAX.into()),
        "bigint" => (i64::MIN.into(), i64::MAX.into()),
        other => {
            return Err(Error::Unsupported(format!("sequences of type {other}")));
        }
    };
    if increment == 0 {
        return Err(Error::Invalid("INCREMENT must not be zero".into()));
    }
    let min = min.unwrap_or(if increment > 0 { 1 } else { low });
    let max = max.unwrap_or(if increment > 0 { high } else { -1 });
    let start = start.unwrap_or(if increment > 0 { min } else { max });
    if min < low || max > high || min >= max || start < min || start > max || cache < 1 {
        return Err(Error::Invalid("sequence bounds are out of range".into()));
    }
    Ok(format!(
        "AS {data_type} INCREMENT BY {increment} MINVALUE {min} MAXVALUE {max} START WITH {start} CACHE {cache} {}",
        if cycle { "CYCLE" } else { "NO CYCLE" }
    ))
}

fn name_node(name: &str) -> protobuf::Node {
    protobuf::Node {
        node: Some(NodeEnum::String(protobuf::String {
            sval: name.to_string(),
        })),
    }
}

fn deparse(node: NodeEnum) -> Result<String, Error> {
    node.deparse(Default::default())
        .map_err(|e| Error::Unsupported(format!("statement ({e})")))
}

/// The relation a type names, if any: a table row type makes a function come after the tables.
fn type_ref(t: &protobuf::TypeName) -> Option<Name> {
    let names: Vec<String> = t
        .names
        .iter()
        .filter_map(|n| string_value(n).ok())
        .collect();
    match names.as_slice() {
        [name] => Some(("public".into(), name.clone())),
        [schema, name] => Some((schema.clone(), name.clone())),
        _ => None,
    }
}

/// Every external relation a statement names, excluding unqualified CTE references in scope.
fn range_vars(node: &protobuf::Node) -> Vec<Name> {
    crate::ast::collect_range_vars(node)
}

fn is_index_backed_constraint(kind: &ConstraintKind) -> bool {
    matches!(
        kind,
        ConstraintKind::PrimaryKey { .. } | ConstraintKind::Unique { .. }
    )
}

fn table_holds_pg_class(table: &TableDef, name: &str) -> bool {
    table.name == name
        || table
            .constraints
            .iter()
            .any(|c| is_index_backed_constraint(&c.kind) && c.name == name)
}

fn pg_class_taken_in<'a>(
    mut tables: impl Iterator<Item = &'a TableDef>,
    sequences: &[SequenceDef],
    views: &[PendingView],
    indexes: &[IndexDef],
    schema: &str,
    name: &str,
) -> bool {
    tables.any(|t| t.schema == schema && table_holds_pg_class(t, name))
        || sequences
            .iter()
            .any(|q| q.schema == schema && q.name == name)
        || views.iter().any(|v| v.schema == schema && v.name == name)
        || indexes.iter().any(|i| i.schema == schema && i.name == name)
}

fn normalize_public_type(t: &mut protobuf::TypeName) {
    if t.names.len() == 2 && string_value(&t.names[0]).ok().as_deref() == Some("public") {
        t.names.remove(0);
    }
}

fn is_builtin_trigger_function(name: &str) -> bool {
    matches!(
        name,
        "tsvector_update_trigger"
            | "tsvector_update_trigger_column"
            | "suppress_redundant_updates_trigger"
    )
}

fn check_supported_alter_table_cmd(cmd: &protobuf::AlterTableCmd) -> Result<(), Error> {
    let subtype = AlterTableType::try_from(cmd.subtype).unwrap_or(AlterTableType::Undefined);
    match subtype {
        AlterTableType::AtAddConstraint
        | AlterTableType::AtAddColumn
        | AlterTableType::AtColumnDefault
        | AlterTableType::AtSetNotNull
        | AlterTableType::AtDropNotNull => Ok(()),
        other => Err(Error::Unsupported(alter_table_cmd_name(other).into())),
    }
}

fn alter_table_cmd(
    table: &mut TableDef,
    cmd: &protobuf::AlterTableCmd,
    enums: &[EnumDef],
    rel_taken: impl Fn(&str, &TableDef) -> bool,
) -> Result<(), Error> {
    let subtype = AlterTableType::try_from(cmd.subtype).unwrap_or(AlterTableType::Undefined);
    let column = |table: &mut TableDef, name: &str| -> Result<usize, Error> {
        table
            .columns
            .iter()
            .position(|c| c.name == name)
            .ok_or_else(|| Error::Invalid(format!("column \"{name}\" does not exist")))
    };
    match subtype {
        AlterTableType::AtAddConstraint => match cmd.def.as_ref().and_then(|d| d.node.as_ref()) {
            Some(NodeEnum::Constraint(c)) => add_constraint(table, None, c, &rel_taken),
            _ => Err(Error::Syntax("ADD CONSTRAINT without a definition".into())),
        },
        AlterTableType::AtAddColumn => match cmd.def.as_ref().and_then(|d| d.node.as_ref()) {
            Some(NodeEnum::ColumnDef(col)) => {
                let (column, constraints) = column_def(col, enums)?;
                if table.columns.iter().any(|c| c.name == column.name) {
                    if cmd.missing_ok {
                        return Ok(());
                    }
                    return Err(Error::Invalid(format!(
                        "column \"{}\" already exists",
                        column.name
                    )));
                }
                let name = column.name.clone();
                table.columns.push(column);
                for c in constraints {
                    add_constraint(table, Some(&name), &c, &rel_taken)?;
                }
                Ok(())
            }
            _ => Err(Error::Syntax("ADD COLUMN without a definition".into())),
        },
        AlterTableType::AtColumnDefault => {
            let i = column(table, &cmd.name)?;
            table.columns[i].default_expr = match cmd.def.as_deref() {
                Some(node) => Some(default_expr_sql(node)?),
                None => None,
            };
            Ok(())
        }
        AlterTableType::AtSetNotNull => {
            let i = column(table, &cmd.name)?;
            table.columns[i].nullable = false;
            Ok(())
        }
        AlterTableType::AtDropNotNull => {
            let i = column(table, &cmd.name)?;
            let in_pk = table.constraints.iter().any(|c| {
                matches!(
                    &c.kind,
                    ConstraintKind::PrimaryKey { columns } if columns.contains(&cmd.name)
                )
            });
            if in_pk {
                return Err(Error::Invalid(format!(
                    "column \"{}\" is in a primary key",
                    cmd.name
                )));
            }
            table.columns[i].nullable = true;
            Ok(())
        }
        other => Err(Error::Unsupported(alter_table_cmd_name(other).into())),
    }
}

/// The key of the enum that a column type names, alone or as an array, or an empty list.
fn enum_ref(t: &protobuf::TypeName, enums: &[EnumDef]) -> Vec<String> {
    let names: Vec<String> = t
        .names
        .iter()
        .filter_map(|n| string_value(n).ok())
        .collect();
    let (schema, name) = match names.as_slice() {
        [name] => ("public", name.as_str()),
        [schema, name] => (schema.as_str(), name.as_str()),
        _ => return Vec::new(),
    };
    if enums.iter().any(|e| e.schema == schema && e.name == name) {
        vec![schema.to_string(), name.to_string()]
    } else {
        Vec::new()
    }
}

fn column_def(
    col: &protobuf::ColumnDef,
    enums: &[EnumDef],
) -> Result<(ColumnDef, Vec<protobuf::Constraint>), Error> {
    let type_name = col
        .type_name
        .as_ref()
        .ok_or_else(|| Error::Syntax(format!("column \"{}\" has no type", col.colname)))?;
    if col.coll_clause.is_some() {
        return Err(Error::Unsupported("COLLATE on a column".into()));
    }
    if !col.compression.is_empty() {
        return Err(Error::Unsupported("column COMPRESSION".into()));
    }
    if !col.storage_name.is_empty() {
        return Err(Error::Unsupported("column STORAGE".into()));
    }
    let (data_type, serial) = type_sql(type_name)?;
    let mut column = ColumnDef {
        name: col.colname.clone(),
        data_type,
        nullable: !(serial || col.is_not_null),
        default_expr: match col.raw_default.as_deref() {
            Some(node) => Some(default_expr_sql(node)?),
            None => None,
        },
        type_ref: enum_ref(type_name, enums),
        generated: None,
    };
    let mut saw_not_null = col.is_not_null;
    let mut saw_null = false;
    let mut rest = Vec::new();
    for c in &col.constraints {
        let Some(NodeEnum::Constraint(c)) = c.node.as_ref() else {
            continue;
        };
        match ConstrType::try_from(c.contype).unwrap_or(ConstrType::Undefined) {
            ConstrType::ConstrNotnull => {
                saw_not_null = true;
                column.nullable = false;
            }
            ConstrType::ConstrNull => {
                saw_null = true;
                column.nullable = true;
            }
            ConstrType::ConstrDefault => {
                column.default_expr = match c.raw_expr.as_deref() {
                    Some(node) => Some(default_expr_sql(node)?),
                    None => None,
                }
            }
            ConstrType::ConstrIdentity => {
                return Err(Error::Unsupported("GENERATED ... AS IDENTITY".into()));
            }
            ConstrType::ConstrGenerated => {
                if c.generated_kind != "s" {
                    return Err(Error::Unsupported("VIRTUAL generated columns".into()));
                }
                let expr = c
                    .raw_expr
                    .as_deref()
                    .ok_or_else(|| Error::Syntax("GENERATED without an expression".into()))?;
                column.generated = Some(expr_sql(expr)?);
            }
            _ => rest.push(c.as_ref().clone()),
        }
    }
    if saw_null && (serial || saw_not_null) {
        return Err(Error::Invalid(format!(
            "conflicting NULL/NOT NULL declarations for column \"{}\"",
            column.name
        )));
    }
    if column.generated.is_some() && (serial || column.default_expr.is_some()) {
        return Err(Error::Invalid(format!(
            "both default and generation expression specified for column \"{}\"",
            column.name
        )));
    }
    if serial && column.default_expr.is_some() {
        return Err(Error::Invalid(format!(
            "multiple default values specified for column \"{}\"",
            column.name
        )));
    }
    Ok((column, rest))
}

fn add_constraint(
    table: &mut TableDef,
    column: Option<&str>,
    c: &protobuf::Constraint,
    rel_taken: impl Fn(&str, &TableDef) -> bool,
) -> Result<(), Error> {
    if c.deferrable || c.initdeferred {
        return Err(Error::Unsupported("DEFERRABLE constraints".into()));
    }
    if !c.indexspace.is_empty() {
        return Err(Error::Unsupported("USING INDEX TABLESPACE".into()));
    }
    if c.without_overlaps {
        return Err(Error::Unsupported("WITHOUT OVERLAPS constraints".into()));
    }
    if c.fk_with_period || c.pk_with_period {
        return Err(Error::Unsupported("PERIOD foreign key constraints".into()));
    }
    let contype = ConstrType::try_from(c.contype).unwrap_or(ConstrType::Undefined);
    let keys = |nodes: &[protobuf::Node]| -> Result<Vec<String>, Error> {
        if nodes.is_empty() {
            return Ok(column.map(|c| vec![c.to_string()]).unwrap_or_default());
        }
        nodes.iter().map(string_value).collect()
    };
    let (kind, label, cols) = match contype {
        ConstrType::ConstrPrimary => {
            if !c.including.is_empty() || !c.options.is_empty() || !c.indexname.is_empty() {
                return Err(Error::Unsupported("PRIMARY KEY options".into()));
            }
            let cols = keys(&c.keys)?;
            for name in &cols {
                let col = table
                    .columns
                    .iter_mut()
                    .find(|x| &x.name == name)
                    .ok_or_else(|| {
                        Error::Invalid(format!("column \"{name}\" named in key does not exist"))
                    })?;
                col.nullable = false;
            }
            (
                ConstraintKind::PrimaryKey { columns: cols },
                "pkey",
                String::new(),
            )
        }
        ConstrType::ConstrUnique => {
            if !c.including.is_empty()
                || !c.options.is_empty()
                || !c.indexname.is_empty()
                || c.nulls_not_distinct
            {
                return Err(Error::Unsupported("UNIQUE options".into()));
            }
            let cols = keys(&c.keys)?;
            for name in &cols {
                if !table.columns.iter().any(|x| &x.name == name) {
                    return Err(Error::Invalid(format!(
                        "column \"{name}\" named in key does not exist"
                    )));
                }
            }
            let joined = cols.join("_");
            (ConstraintKind::Unique { columns: cols }, "key", joined)
        }
        ConstrType::ConstrForeign => {
            if !c.is_enforced {
                return Err(Error::Unsupported("NOT ENFORCED constraints".into()));
            }
            let pk = c
                .pktable
                .as_ref()
                .ok_or_else(|| Error::Syntax("REFERENCES without a table".into()))?;
            if !matches!(c.fk_matchtype.as_str(), "" | "s") {
                return Err(Error::Unsupported("FOREIGN KEY ... MATCH FULL".into()));
            }
            if !c.fk_del_set_cols.is_empty() {
                return Err(Error::Unsupported("ON DELETE SET NULL (columns)".into()));
            }
            let cols = keys(&c.fk_attrs)?;
            for name in &cols {
                if !table.columns.iter().any(|x| &x.name == name) {
                    return Err(Error::Invalid(format!(
                        "column \"{name}\" referenced in foreign key constraint does not exist"
                    )));
                }
            }
            let (ref_schema, ref_table) = range_name(pk);
            let ref_columns = c
                .pk_attrs
                .iter()
                .map(string_value)
                .collect::<Result<Vec<_>, _>>()?;
            let joined = cols.join("_");
            (
                ConstraintKind::ForeignKey {
                    columns: cols,
                    ref_schema,
                    ref_table,
                    ref_columns,
                    on_delete: fk_action(&c.fk_del_action)?,
                    on_update: fk_action(&c.fk_upd_action)?,
                },
                "fkey",
                joined,
            )
        }
        ConstrType::ConstrCheck => {
            if !c.is_enforced {
                return Err(Error::Unsupported("NOT ENFORCED constraints".into()));
            }
            if c.is_no_inherit {
                return Err(Error::Unsupported("CHECK ... NO INHERIT".into()));
            }
            let expr = c
                .raw_expr
                .as_deref()
                .ok_or_else(|| Error::Syntax("CHECK without an expression".into()))?;
            let mut refs = Vec::new();
            collect_columns(expr, &mut refs);
            refs.dedup();
            let mut distinct: Vec<String> = Vec::new();
            for r in refs {
                if !distinct.contains(&r) {
                    distinct.push(r);
                }
            }
            let col = if distinct.len() == 1 {
                distinct.remove(0)
            } else {
                String::new()
            };
            (
                ConstraintKind::Check {
                    expr: expr_sql(expr)?,
                },
                "check",
                col,
            )
        }
        ConstrType::ConstrExclusion => {
            return Err(Error::Unsupported("EXCLUDE constraints".into()));
        }
        ConstrType::ConstrAttrNotDeferrable | ConstrType::ConstrAttrImmediate => return Ok(()),
        ConstrType::ConstrAttrDeferrable | ConstrType::ConstrAttrDeferred => {
            return Err(Error::Unsupported("DEFERRABLE constraints".into()));
        }
        ConstrType::ConstrAttrEnforced => return Ok(()),
        ConstrType::ConstrAttrNotEnforced => {
            return Err(Error::Unsupported("NOT ENFORCED constraints".into()));
        }
        ConstrType::ConstrIdentity => {
            return Err(Error::Unsupported("GENERATED ... AS IDENTITY".into()));
        }
        ConstrType::ConstrGenerated => {
            return Err(Error::Unsupported("GENERATED columns".into()));
        }
        ConstrType::ConstrNull
        | ConstrType::ConstrNotnull
        | ConstrType::ConstrDefault
        | ConstrType::Undefined => {
            return Err(Error::Unsupported("table constraint".into()));
        }
    };
    if c.skip_validation {
        return Err(Error::Unsupported("constraints declared NOT VALID".into()));
    }
    let index_backed = is_index_backed_constraint(&kind);
    let name = if c.conname.is_empty() {
        let taken = |n: &str| {
            table.constraints.iter().any(|x| x.name == n) || (index_backed && rel_taken(n, table))
        };
        choose_name(&table.name, &cols, label, taken)
    } else {
        c.conname.clone()
    };
    if table.constraints.iter().any(|x| x.name == name) {
        return Err(Error::Invalid(format!(
            "constraint \"{name}\" for relation \"{}\" already exists",
            table.name
        )));
    }
    if index_backed && rel_taken(&name, table) {
        return Err(Error::Invalid(format!(
            "relation \"{}.{name}\" already exists",
            table.schema
        )));
    }
    if matches!(kind, ConstraintKind::PrimaryKey { .. })
        && table
            .constraints
            .iter()
            .any(|x| matches!(x.kind, ConstraintKind::PrimaryKey { .. }))
    {
        return Err(Error::Invalid(format!(
            "multiple primary keys for table \"{}\" are not allowed",
            table.name
        )));
    }
    table.constraints.push(ConstraintDef {
        name,
        kind,
        validated: true,
    });
    Ok(())
}

fn fk_action(code: &str) -> Result<String, Error> {
    Ok(match code {
        "" | "a" => "NO ACTION",
        "r" => "RESTRICT",
        "c" => "CASCADE",
        "n" => "SET NULL",
        "d" => "SET DEFAULT",
        other => return Err(Error::Unsupported(format!("foreign key action {other}"))),
    }
    .to_string())
}

fn truncate_bytes(s: &str, max: usize) -> &str {
    if s.len() <= max {
        return s;
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

pub fn make_object_name(name1: &str, name2: &str, label: &str) -> String {
    let overhead = label.len() + 1 + if name2.is_empty() { 0 } else { 1 };
    let avail = MAX_IDENTIFIER - overhead;
    let mut len1 = name1.len();
    let mut len2 = name2.len();
    while len1 + len2 > avail {
        if len1 > len2 {
            len1 -= 1;
        } else {
            len2 -= 1;
        }
    }
    let n1 = truncate_bytes(name1, len1);
    let n2 = truncate_bytes(name2, len2);
    if n2.is_empty() {
        format!("{n1}_{label}")
    } else {
        format!("{n1}_{n2}_{label}")
    }
}

pub(crate) fn choose_name(
    name1: &str,
    name2: &str,
    label: &str,
    taken: impl Fn(&str) -> bool,
) -> String {
    let mut pass = 0;
    let mut modlabel = label.to_string();
    loop {
        let candidate = make_object_name(name1, name2, &modlabel);
        if !taken(&candidate) {
            return candidate;
        }
        pass += 1;
        modlabel = format!("{label}{pass}");
    }
}

fn collect_columns(node: &protobuf::Node, out: &mut Vec<String>) {
    crate::ast::collect_column_refs(node, out);
}

fn index_item(elem: &protobuf::IndexElem) -> Result<(String, String), Error> {
    if !elem.collation.is_empty() || !elem.opclassopts.is_empty() {
        return Err(Error::Unsupported(
            "index COLLATE or operator class options".into(),
        ));
    }
    let (mut item, column) = if !elem.name.is_empty() {
        (quote_ident(&elem.name), elem.name.clone())
    } else if let Some(expr) = elem.expr.as_deref() {
        let col = index_expr_colname(expr).unwrap_or_else(|| "expr".to_string());
        (format!("({})", expr_sql(expr)?), col)
    } else {
        return Err(Error::Syntax("empty index element".into()));
    };
    if !elem.opclass.is_empty() {
        let names = elem
            .opclass
            .iter()
            .map(string_value)
            .collect::<Result<Vec<_>, _>>()?;
        item.push(' ');
        item.push_str(
            &names
                .iter()
                .map(|n| quote_ident(n))
                .collect::<Vec<_>>()
                .join("."),
        );
    }
    match SortByDir::try_from(elem.ordering).unwrap_or(SortByDir::SortbyDefault) {
        SortByDir::SortbyDesc => item.push_str(" DESC"),
        SortByDir::SortbyUsing => return Err(Error::Unsupported("ORDER BY USING".into())),
        _ => {}
    }
    match SortByNulls::try_from(elem.nulls_ordering).unwrap_or(SortByNulls::SortbyNullsDefault) {
        SortByNulls::SortbyNullsFirst => item.push_str(" NULLS FIRST"),
        SortByNulls::SortbyNullsLast => item.push_str(" NULLS LAST"),
        _ => {}
    }
    Ok((item, column))
}

pub fn expr_sql(node: &protobuf::Node) -> Result<String, Error> {
    let select = protobuf::SelectStmt {
        target_list: vec![protobuf::Node {
            node: Some(NodeEnum::ResTarget(Box::new(protobuf::ResTarget {
                name: String::new(),
                indirection: vec![],
                val: Some(Box::new(node.clone())),
                location: 0,
            }))),
        }],
        limit_option: protobuf::LimitOption::Default as i32,
        op: protobuf::SetOperation::SetopNone as i32,
        ..Default::default()
    };
    let text = NodeEnum::SelectStmt(Box::new(select))
        .deparse(Default::default())
        .map_err(|e| Error::Unsupported(format!("expression ({e})")))?;
    text.strip_prefix("SELECT ")
        .map(str::to_string)
        .ok_or_else(|| Error::Unsupported("expression".into()))
}

pub fn default_expr_sql(node: &protobuf::Node) -> Result<String, Error> {
    static TEMPLATE: std::sync::OnceLock<protobuf::CreateStmt> = std::sync::OnceLock::new();
    let mut create = TEMPLATE
        .get_or_init(|| {
            let parsed =
                pg_query::parse("CREATE TABLE t (c int DEFAULT 0)", 0).expect("valid template");
            match parsed.protobuf.stmts[0]
                .stmt
                .as_ref()
                .and_then(|n| n.node.as_ref())
            {
                Some(NodeEnum::CreateStmt(stmt)) => stmt.clone(),
                _ => unreachable!("template is a CreateStmt"),
            }
        })
        .clone();
    if let Some(NodeEnum::ColumnDef(col)) = create.table_elts[0].node.as_mut()
        && let Some(NodeEnum::Constraint(c)) = col.constraints[0].node.as_mut()
    {
        c.raw_expr = Some(Box::new(node.clone()));
    }
    let text = NodeEnum::CreateStmt(create)
        .deparse(Default::default())
        .map_err(|e| Error::Unsupported(format!("expression ({e})")))?;
    text.strip_prefix("CREATE TABLE t (c int DEFAULT ")
        .and_then(|s| s.strip_suffix(')'))
        .map(str::to_string)
        .ok_or_else(|| Error::Unsupported("expression".into()))
}

fn string_value(node: &protobuf::Node) -> Result<String, Error> {
    match node.node.as_ref() {
        Some(NodeEnum::String(s)) => Ok(s.sval.clone()),
        _ => Err(Error::Syntax("expected a name".into())),
    }
}

fn qualified_name(names: &[protobuf::Node]) -> Result<(String, String), Error> {
    let names = names
        .iter()
        .map(string_value)
        .collect::<Result<Vec<_>, _>>()?;
    match names.as_slice() {
        [name] => Ok(("public".into(), name.clone())),
        [schema, name] => Ok((schema.clone(), name.clone())),
        _ => Err(Error::Unsupported("cross-database references".into())),
    }
}

fn range_name(r: &protobuf::RangeVar) -> (String, String) {
    let schema = if r.schemaname.is_empty() {
        "public".to_string()
    } else {
        r.schemaname.clone()
    };
    (schema, r.relname.clone())
}

fn type_sql(t: &protobuf::TypeName) -> Result<(String, bool), Error> {
    if t.setof || t.pct_type {
        return Err(Error::Unsupported("SETOF or %TYPE column types".into()));
    }
    let mut names = t
        .names
        .iter()
        .map(string_value)
        .collect::<Result<Vec<_>, _>>()?;
    if names.len() == 2 && (names[0] == "pg_catalog" || names[0] == "public") {
        names.remove(0);
    }
    let raw_mods = t
        .typmods
        .iter()
        .map(|m| match m.node.as_ref() {
            Some(NodeEnum::AConst(c)) => match c.val.as_ref() {
                Some(a_const::Val::Ival(i)) => Ok(i.ival),
                _ => Err(Error::Unsupported("non-integer type modifier".into())),
            },
            Some(NodeEnum::ColumnRef(_)) => Err(Error::Unsupported("type modifier".into())),
            _ => Err(Error::Unsupported("type modifier".into())),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let modifier = if raw_mods.is_empty() {
        String::new()
    } else {
        format!(
            "({})",
            raw_mods
                .iter()
                .map(i32::to_string)
                .collect::<Vec<_>>()
                .join(",")
        )
    };
    let mut serial = false;
    let base = if names.len() == 1 {
        let n = names[0].as_str();
        let canonical = match n {
            "int2" | "smallint" => Some("smallint"),
            "int4" | "int" | "integer" => Some("integer"),
            "int8" | "bigint" => Some("bigint"),
            "float4" | "real" => Some("real"),
            "float8" => Some("double precision"),
            "bool" | "boolean" => Some("boolean"),
            "numeric" | "decimal" => Some("numeric"),
            "text" => Some("text"),
            "uuid" => Some("uuid"),
            "date" => Some("date"),
            "json" => Some("json"),
            "jsonb" => Some("jsonb"),
            "bytea" => Some("bytea"),
            "inet" => Some("inet"),
            "cidr" => Some("cidr"),
            "interval" => Some("interval"),
            "money" => Some("money"),
            _ => None,
        };
        let with_mod = |base: &str| format!("{base}{modifier}");
        match (n, canonical) {
            ("serial" | "serial4", _) => {
                serial = true;
                "serial".to_string()
            }
            ("bigserial" | "serial8", _) => {
                serial = true;
                "bigserial".to_string()
            }
            ("smallserial" | "serial2", _) => {
                serial = true;
                "smallserial".to_string()
            }
            ("varchar", _) => with_mod("character varying"),
            ("bpchar", _) => {
                if raw_mods.is_empty() {
                    "bpchar".to_string()
                } else {
                    with_mod("character")
                }
            }
            ("bit", _) => with_mod("bit"),
            ("varbit", _) => with_mod("bit varying"),
            ("timestamptz", _) => format!("timestamp{modifier} with time zone"),
            ("timestamp", _) => format!("timestamp{modifier} without time zone"),
            ("timetz", _) => format!("time{modifier} with time zone"),
            ("time", _) => format!("time{modifier} without time zone"),
            ("interval", _) => interval_sql(&raw_mods)?,
            (_, Some(base)) => with_mod(base),
            _ => with_mod(&quote_ident(n)),
        }
    } else {
        let qualified = names
            .iter()
            .map(|n| quote_ident(n))
            .collect::<Vec<_>>()
            .join(".");
        format!("{qualified}{modifier}")
    };
    let dims = "[]".repeat(t.array_bounds.len());
    if serial && !dims.is_empty() {
        return Err(Error::Unsupported("arrays of serial".into()));
    }
    Ok((format!("{base}{dims}"), serial))
}

fn check_variable_set(stmt: &protobuf::VariableSetStmt) -> Result<(), Error> {
    if !stmt.name.eq_ignore_ascii_case("search_path") {
        return Ok(());
    }
    match VariableSetKind::try_from(stmt.kind).unwrap_or(VariableSetKind::Undefined) {
        VariableSetKind::VarSetDefault
        | VariableSetKind::VarReset
        | VariableSetKind::VarResetAll => Ok(()),
        VariableSetKind::VarSetValue => {
            let mut saw_public = false;
            for arg in &stmt.args {
                let value = match arg.node.as_ref() {
                    Some(NodeEnum::AConst(c)) => match c.val.as_ref() {
                        Some(a_const::Val::Sval(s)) => s.sval.as_str(),
                        _ => return Err(Error::Unsupported("SET search_path".into())),
                    },
                    Some(NodeEnum::String(s)) => s.sval.as_str(),
                    _ => return Err(Error::Unsupported("SET search_path".into())),
                };
                match value {
                    "public" => saw_public = true,
                    "pg_catalog" | "$user" => {}
                    _ => return Err(Error::Unsupported("SET search_path".into())),
                }
            }
            if saw_public {
                Ok(())
            } else {
                Err(Error::Unsupported("SET search_path".into()))
            }
        }
        _ => Err(Error::Unsupported("SET search_path".into())),
    }
}

fn index_expr_colname(node: &protobuf::Node) -> Option<String> {
    let (name, strength) = figure_colname_internal(node);
    if strength > 0 { name } else { None }
}

fn figure_colname_internal(node: &protobuf::Node) -> (Option<String>, u8) {
    let Some(inner) = node.node.as_ref() else {
        return (None, 0);
    };
    match inner {
        NodeEnum::ColumnRef(cr) => cr
            .fields
            .last()
            .and_then(|n| string_value(n).ok())
            .map_or((None, 0), |s| (Some(s), 2)),
        NodeEnum::AIndirection(ind) => {
            if let Some(last) = ind.indirection.last()
                && let Ok(s) = string_value(last)
            {
                (Some(s), 2)
            } else {
                ind.arg
                    .as_deref()
                    .map_or((None, 0), figure_colname_internal)
            }
        }
        NodeEnum::FuncCall(fc) => fc
            .funcname
            .last()
            .and_then(|n| string_value(n).ok())
            .map_or((None, 0), |s| (Some(s), 2)),
        NodeEnum::AExpr(ae) => {
            if protobuf::AExprKind::try_from(ae.kind) == Ok(protobuf::AExprKind::AexprNullif) {
                (Some("nullif".into()), 2)
            } else {
                (None, 0)
            }
        }
        NodeEnum::NullIfExpr(_) => (Some("nullif".into()), 2),
        NodeEnum::TypeCast(tc) => {
            let (name, strength) = tc.arg.as_deref().map_or((None, 0), figure_colname_internal);
            if strength <= 1
                && let Some(tn) = &tc.type_name
                && let Some(last) = tn.names.last().and_then(|n| string_value(n).ok())
            {
                (Some(last), 1)
            } else {
                (name, strength)
            }
        }
        NodeEnum::CollateClause(cc) => cc.arg.as_deref().map_or((None, 0), figure_colname_internal),
        NodeEnum::GroupingFunc(_) => (Some("grouping".into()), 2),
        NodeEnum::SubLink(sl) => match protobuf::SubLinkType::try_from(sl.sub_link_type) {
            Ok(protobuf::SubLinkType::ExistsSublink) => (Some("exists".into()), 2),
            Ok(protobuf::SubLinkType::ArraySublink) => (Some("array".into()), 2),
            Ok(protobuf::SubLinkType::ExprSublink) => {
                if let Some(NodeEnum::SelectStmt(s)) =
                    sl.subselect.as_deref().and_then(|n| n.node.as_ref())
                    && s.target_list.len() == 1
                    && let Some(NodeEnum::ResTarget(rt)) = s.target_list[0].node.as_ref()
                {
                    if !rt.name.is_empty() {
                        (Some(rt.name.clone()), 2)
                    } else {
                        rt.val.as_deref().map_or((None, 0), figure_colname_internal)
                    }
                } else {
                    (None, 0)
                }
            }
            _ => (None, 0),
        },
        NodeEnum::CaseExpr(ce) => {
            let (name, strength) = ce
                .defresult
                .as_deref()
                .map_or((None, 0), figure_colname_internal);
            if strength >= 1 {
                (name, strength)
            } else {
                (Some("case".into()), 1)
            }
        }
        NodeEnum::AArrayExpr(_) | NodeEnum::ArrayExpr(_) => (Some("array".into()), 2),
        NodeEnum::RowExpr(_) => (Some("row".into()), 2),
        NodeEnum::CoalesceExpr(_) => (Some("coalesce".into()), 2),
        NodeEnum::MinMaxExpr(mm) => match protobuf::MinMaxOp::try_from(mm.op) {
            Ok(protobuf::MinMaxOp::IsGreatest) => (Some("greatest".into()), 2),
            Ok(protobuf::MinMaxOp::IsLeast) => (Some("least".into()), 2),
            _ => (None, 0),
        },
        NodeEnum::SqlvalueFunction(svf) => {
            let name = match protobuf::SqlValueFunctionOp::try_from(svf.op) {
                Ok(protobuf::SqlValueFunctionOp::SvfopCurrentDate) => Some("current_date"),
                Ok(
                    protobuf::SqlValueFunctionOp::SvfopCurrentTime
                    | protobuf::SqlValueFunctionOp::SvfopCurrentTimeN,
                ) => Some("current_time"),
                Ok(
                    protobuf::SqlValueFunctionOp::SvfopCurrentTimestamp
                    | protobuf::SqlValueFunctionOp::SvfopCurrentTimestampN,
                ) => Some("current_timestamp"),
                Ok(
                    protobuf::SqlValueFunctionOp::SvfopLocaltime
                    | protobuf::SqlValueFunctionOp::SvfopLocaltimeN,
                ) => Some("localtime"),
                Ok(
                    protobuf::SqlValueFunctionOp::SvfopLocaltimestamp
                    | protobuf::SqlValueFunctionOp::SvfopLocaltimestampN,
                ) => Some("localtimestamp"),
                Ok(protobuf::SqlValueFunctionOp::SvfopCurrentRole) => Some("current_role"),
                Ok(
                    protobuf::SqlValueFunctionOp::SvfopCurrentUser
                    | protobuf::SqlValueFunctionOp::SvfopUser,
                ) => Some("current_user"),
                Ok(protobuf::SqlValueFunctionOp::SvfopSessionUser) => Some("session_user"),
                Ok(protobuf::SqlValueFunctionOp::SvfopCurrentCatalog) => Some("current_catalog"),
                Ok(protobuf::SqlValueFunctionOp::SvfopCurrentSchema) => Some("current_schema"),
                _ => None,
            };
            name.map_or((None, 0), |s| (Some(s.into()), 2))
        }
        NodeEnum::XmlExpr(xe) => {
            let name = match protobuf::XmlExprOp::try_from(xe.op) {
                Ok(protobuf::XmlExprOp::IsXmlconcat) => Some("xmlconcat"),
                Ok(protobuf::XmlExprOp::IsXmlelement) => Some("xmlelement"),
                Ok(protobuf::XmlExprOp::IsXmlforest) => Some("xmlforest"),
                Ok(protobuf::XmlExprOp::IsXmlparse) => Some("xmlparse"),
                Ok(protobuf::XmlExprOp::IsXmlpi) => Some("xmlpi"),
                Ok(protobuf::XmlExprOp::IsXmlroot) => Some("xmlroot"),
                Ok(protobuf::XmlExprOp::IsXmlserialize) => Some("xmlserialize"),
                _ => None,
            };
            name.map_or((None, 0), |s| (Some(s.into()), 2))
        }
        NodeEnum::XmlSerialize(_) => (Some("xmlserialize".into()), 2),
        NodeEnum::JsonObjectConstructor(_) => (Some("json_object".into()), 2),
        NodeEnum::JsonArrayConstructor(_) | NodeEnum::JsonArrayQueryConstructor(_) => {
            (Some("json_array".into()), 2)
        }
        NodeEnum::JsonObjectAgg(_) => (Some("json_objectagg".into()), 2),
        NodeEnum::JsonArrayAgg(_) => (Some("json_arrayagg".into()), 2),
        NodeEnum::JsonParseExpr(_) => (Some("json".into()), 2),
        NodeEnum::JsonScalarExpr(_) => (Some("json_scalar".into()), 2),
        NodeEnum::JsonSerializeExpr(_) => (Some("json_serialize".into()), 2),
        NodeEnum::JsonFuncExpr(jf) => {
            let name = match protobuf::JsonExprOp::try_from(jf.op) {
                Ok(protobuf::JsonExprOp::JsonExistsOp) => Some("json_exists"),
                Ok(protobuf::JsonExprOp::JsonQueryOp) => Some("json_query"),
                Ok(protobuf::JsonExprOp::JsonValueOp) => Some("json_value"),
                _ => None,
            };
            name.map_or((None, 0), |s| (Some(s.into()), 2))
        }
        NodeEnum::JsonConstructorExpr(jc) => {
            let name = match protobuf::JsonConstructorType::try_from(jc.r#type) {
                Ok(protobuf::JsonConstructorType::JsctorJsonObject) => Some("json_object"),
                Ok(protobuf::JsonConstructorType::JsctorJsonArray) => Some("json_array"),
                Ok(protobuf::JsonConstructorType::JsctorJsonObjectagg) => Some("json_objectagg"),
                Ok(protobuf::JsonConstructorType::JsctorJsonArrayagg) => Some("json_arrayagg"),
                Ok(protobuf::JsonConstructorType::JsctorJsonParse) => Some("json"),
                Ok(protobuf::JsonConstructorType::JsctorJsonScalar) => Some("json_scalar"),
                Ok(protobuf::JsonConstructorType::JsctorJsonSerialize) => Some("json_serialize"),
                _ => None,
            };
            name.map_or((None, 0), |s| (Some(s.into()), 2))
        }
        _ => (None, 0),
    }
}

fn interval_sql(mods: &[i32]) -> Result<String, Error> {
    const FULL_RANGE: i32 = 0x7FFF;
    const MONTH: i32 = 1 << 1;
    const YEAR: i32 = 1 << 2;
    const DAY: i32 = 1 << 3;
    const HOUR: i32 = 1 << 10;
    const MINUTE: i32 = 1 << 11;
    const SECOND: i32 = 1 << 12;

    let fields = |mask: i32| -> Result<&'static str, Error> {
        Ok(match mask {
            FULL_RANGE => "",
            YEAR => " year",
            MONTH => " month",
            DAY => " day",
            HOUR => " hour",
            MINUTE => " minute",
            SECOND => " second",
            m if m == YEAR | MONTH => " year to month",
            m if m == DAY | HOUR => " day to hour",
            m if m == DAY | HOUR | MINUTE => " day to minute",
            m if m == DAY | HOUR | MINUTE | SECOND => " day to second",
            m if m == HOUR | MINUTE => " hour to minute",
            m if m == HOUR | MINUTE | SECOND => " hour to second",
            m if m == MINUTE | SECOND => " minute to second",
            _ => return Err(Error::Unsupported("interval type modifier".into())),
        })
    };
    match mods {
        [] => Ok("interval".to_string()),
        [mask] => Ok(format!("interval{}", fields(*mask)?)),
        [mask, prec] => Ok(format!("interval{}({prec})", fields(*mask)?)),
        _ => Err(Error::Unsupported("interval type modifier".into())),
    }
}

pub fn quote_ident(name: &str) -> String {
    let plain = !name.is_empty()
        && name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_lowercase() || c == '_')
        && name
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_' || c == '$');
    let keyword_ok = plain
        && pg_query::scan(name)
            .map(|r| {
                r.tokens.len() == 1
                    && matches!(
                        KeywordKind::try_from(r.tokens[0].keyword_kind),
                        Ok(KeywordKind::NoKeyword) | Ok(KeywordKind::UnreservedKeyword)
                    )
            })
            .unwrap_or(false);
    if keyword_ok {
        name.to_string()
    } else {
        format!("\"{}\"", name.replace('"', "\"\""))
    }
}

fn alter_relation_name(objtype: i32) -> &'static str {
    match protobuf::ObjectType::try_from(objtype) {
        Ok(protobuf::ObjectType::ObjectIndex) => "ALTER INDEX",
        Ok(protobuf::ObjectType::ObjectSequence) => "ALTER SEQUENCE",
        Ok(protobuf::ObjectType::ObjectView) => "ALTER VIEW",
        Ok(protobuf::ObjectType::ObjectMatview) => "ALTER MATERIALIZED VIEW",
        Ok(protobuf::ObjectType::ObjectForeignTable) => "ALTER FOREIGN TABLE",
        _ => "ALTER of a non-table relation",
    }
}

fn alter_table_cmd_name(subtype: AlterTableType) -> &'static str {
    match subtype {
        AlterTableType::AtAddColumn => "ALTER TABLE ... ADD COLUMN",
        AlterTableType::AtAddColumnToView => "ALTER VIEW ... ADD COLUMN",
        AlterTableType::AtColumnDefault | AlterTableType::AtCookedColumnDefault => {
            "ALTER TABLE ... ALTER COLUMN ... SET/DROP DEFAULT"
        }
        AlterTableType::AtDropNotNull => "ALTER TABLE ... ALTER COLUMN ... DROP NOT NULL",
        AlterTableType::AtSetNotNull => "ALTER TABLE ... ALTER COLUMN ... SET NOT NULL",
        AlterTableType::AtSetExpression => "ALTER TABLE ... ALTER COLUMN ... SET EXPRESSION",
        AlterTableType::AtDropExpression => "ALTER TABLE ... ALTER COLUMN ... DROP EXPRESSION",
        AlterTableType::AtSetStatistics | AlterTableType::AtReAddStatistics => {
            "ALTER TABLE ... ALTER COLUMN ... SET STATISTICS"
        }
        AlterTableType::AtSetOptions
        | AlterTableType::AtResetOptions
        | AlterTableType::AtAlterColumnGenericOptions => {
            "ALTER TABLE ... ALTER COLUMN ... SET/RESET"
        }
        AlterTableType::AtSetStorage => "ALTER TABLE ... ALTER COLUMN ... SET STORAGE",
        AlterTableType::AtSetCompression => "ALTER TABLE ... ALTER COLUMN ... SET COMPRESSION",
        AlterTableType::AtDropColumn => "ALTER TABLE ... DROP COLUMN",
        AlterTableType::AtAddIndex
        | AlterTableType::AtReAddIndex
        | AlterTableType::AtAddIndexConstraint => "ALTER TABLE ... ADD CONSTRAINT ... USING INDEX",
        AlterTableType::AtAddConstraint
        | AlterTableType::AtReAddConstraint
        | AlterTableType::AtReAddDomainConstraint => "ALTER TABLE ... ADD CONSTRAINT",
        AlterTableType::AtAlterConstraint => "ALTER TABLE ... ALTER CONSTRAINT",
        AlterTableType::AtValidateConstraint => "ALTER TABLE ... VALIDATE CONSTRAINT",
        AlterTableType::AtDropConstraint => "ALTER TABLE ... DROP CONSTRAINT",
        AlterTableType::AtReAddComment => "COMMENT ON",
        AlterTableType::AtAlterColumnType => "ALTER TABLE ... ALTER COLUMN ... TYPE",
        AlterTableType::AtChangeOwner => "ALTER TABLE ... OWNER TO",
        AlterTableType::AtClusterOn => "ALTER TABLE ... CLUSTER ON",
        AlterTableType::AtDropCluster => "ALTER TABLE ... SET WITHOUT CLUSTER",
        AlterTableType::AtSetLogged => "ALTER TABLE ... SET LOGGED",
        AlterTableType::AtSetUnLogged => "ALTER TABLE ... SET UNLOGGED",
        AlterTableType::AtDropOids => "ALTER TABLE ... SET WITHOUT OIDS",
        AlterTableType::AtSetAccessMethod => "ALTER TABLE ... SET ACCESS METHOD",
        AlterTableType::AtSetTableSpace => "ALTER TABLE ... SET TABLESPACE",
        AlterTableType::AtSetRelOptions
        | AlterTableType::AtResetRelOptions
        | AlterTableType::AtReplaceRelOptions
        | AlterTableType::AtGenericOptions => "ALTER TABLE ... SET/RESET (...)",
        AlterTableType::AtEnableTrig
        | AlterTableType::AtEnableAlwaysTrig
        | AlterTableType::AtEnableReplicaTrig
        | AlterTableType::AtEnableTrigAll
        | AlterTableType::AtEnableTrigUser => "ALTER TABLE ... ENABLE TRIGGER",
        AlterTableType::AtDisableTrig
        | AlterTableType::AtDisableTrigAll
        | AlterTableType::AtDisableTrigUser => "ALTER TABLE ... DISABLE TRIGGER",
        AlterTableType::AtEnableRule
        | AlterTableType::AtEnableAlwaysRule
        | AlterTableType::AtEnableReplicaRule => "ALTER TABLE ... ENABLE RULE",
        AlterTableType::AtDisableRule => "ALTER TABLE ... DISABLE RULE",
        AlterTableType::AtAddInherit => "ALTER TABLE ... INHERIT",
        AlterTableType::AtDropInherit => "ALTER TABLE ... NO INHERIT",
        AlterTableType::AtAddOf => "ALTER TABLE ... OF",
        AlterTableType::AtDropOf => "ALTER TABLE ... NOT OF",
        AlterTableType::AtReplicaIdentity => "ALTER TABLE ... REPLICA IDENTITY",
        AlterTableType::AtEnableRowSecurity => "ALTER TABLE ... ENABLE ROW LEVEL SECURITY",
        AlterTableType::AtDisableRowSecurity => "ALTER TABLE ... DISABLE ROW LEVEL SECURITY",
        AlterTableType::AtForceRowSecurity => "ALTER TABLE ... FORCE ROW LEVEL SECURITY",
        AlterTableType::AtNoForceRowSecurity => "ALTER TABLE ... NO FORCE ROW LEVEL SECURITY",
        AlterTableType::AtAttachPartition => "ALTER TABLE ... ATTACH PARTITION",
        AlterTableType::AtDetachPartition | AlterTableType::AtDetachPartitionFinalize => {
            "ALTER TABLE ... DETACH PARTITION"
        }
        AlterTableType::AtAddIdentity => {
            "ALTER TABLE ... ALTER COLUMN ... ADD GENERATED ... AS IDENTITY"
        }
        AlterTableType::AtSetIdentity => "ALTER TABLE ... ALTER COLUMN ... SET ...",
        AlterTableType::AtDropIdentity => "ALTER TABLE ... ALTER COLUMN ... DROP IDENTITY",
        AlterTableType::Undefined => "ALTER TABLE",
    }
}

fn statement_name(node: &NodeEnum) -> String {
    let label = match node {
        NodeEnum::CreateTrigStmt(_) => "CREATE TRIGGER",
        NodeEnum::CreateEventTrigStmt(_) => "CREATE EVENT TRIGGER",
        NodeEnum::AlterEventTrigStmt(_) => "ALTER EVENT TRIGGER",
        NodeEnum::CreateFunctionStmt(_) => "CREATE FUNCTION",
        NodeEnum::AlterFunctionStmt(_) => "ALTER FUNCTION",
        NodeEnum::CreatePolicyStmt(_) => "CREATE POLICY",
        NodeEnum::AlterPolicyStmt(_) => "ALTER POLICY",
        NodeEnum::ViewStmt(_) => "CREATE VIEW",
        NodeEnum::CreateSeqStmt(_) => "CREATE SEQUENCE",
        NodeEnum::AlterSeqStmt(_) => "ALTER SEQUENCE",
        NodeEnum::CreateExtensionStmt(_) => "CREATE EXTENSION",
        NodeEnum::AlterExtensionStmt(_) | NodeEnum::AlterExtensionContentsStmt(_) => {
            "ALTER EXTENSION"
        }
        NodeEnum::CreateDomainStmt(_) => "CREATE DOMAIN",
        NodeEnum::AlterDomainStmt(_) => "ALTER DOMAIN",
        NodeEnum::CompositeTypeStmt(_) => "CREATE TYPE ... AS (composite)",
        NodeEnum::CreateRangeStmt(_) => "CREATE TYPE ... AS RANGE",
        NodeEnum::AlterEnumStmt(_) | NodeEnum::AlterTypeStmt(_) => "ALTER TYPE",
        NodeEnum::TableLikeClause(_) => "CREATE TABLE ... (LIKE ...)",
        NodeEnum::DropStmt(_) => "DROP",
        NodeEnum::TruncateStmt(_) => "TRUNCATE",
        NodeEnum::InsertStmt(_) => "INSERT",
        NodeEnum::UpdateStmt(_) => "UPDATE",
        NodeEnum::DeleteStmt(_) => "DELETE",
        NodeEnum::MergeStmt(_) => "MERGE",
        NodeEnum::SelectStmt(_) => "SELECT",
        NodeEnum::CommentStmt(_) => "COMMENT ON",
        NodeEnum::SecLabelStmt(_) => "SECURITY LABEL",
        NodeEnum::GrantStmt(s) => {
            if s.is_grant {
                "GRANT"
            } else {
                "REVOKE"
            }
        }
        NodeEnum::GrantRoleStmt(s) => {
            if s.is_grant {
                "GRANT"
            } else {
                "REVOKE"
            }
        }
        NodeEnum::AlterDefaultPrivilegesStmt(_) => "ALTER DEFAULT PRIVILEGES",
        NodeEnum::AlterOwnerStmt(_) => "ALTER ... OWNER TO",
        NodeEnum::AlterObjectSchemaStmt(_) => "ALTER ... SET SCHEMA",
        NodeEnum::AlterObjectDependsStmt(_) => "ALTER ... DEPENDS ON EXTENSION",
        NodeEnum::CreateTableAsStmt(s) => match protobuf::ObjectType::try_from(s.objtype) {
            Ok(protobuf::ObjectType::ObjectMatview) => "CREATE MATERIALIZED VIEW",
            _ => "CREATE TABLE AS",
        },
        NodeEnum::RefreshMatViewStmt(_) => "REFRESH MATERIALIZED VIEW",
        NodeEnum::DefineStmt(s) => match protobuf::ObjectType::try_from(s.kind) {
            Ok(protobuf::ObjectType::ObjectAggregate) => "CREATE AGGREGATE",
            Ok(protobuf::ObjectType::ObjectOperator) => "CREATE OPERATOR",
            Ok(protobuf::ObjectType::ObjectCollation) => "CREATE COLLATION",
            Ok(protobuf::ObjectType::ObjectType) => "CREATE TYPE",
            Ok(protobuf::ObjectType::ObjectTsdictionary) => "CREATE TEXT SEARCH DICTIONARY",
            Ok(protobuf::ObjectType::ObjectTsconfiguration) => "CREATE TEXT SEARCH CONFIGURATION",
            Ok(protobuf::ObjectType::ObjectTsparser) => "CREATE TEXT SEARCH PARSER",
            Ok(protobuf::ObjectType::ObjectTstemplate) => "CREATE TEXT SEARCH TEMPLATE",
            _ => "CREATE",
        },
        NodeEnum::RuleStmt(_) => "CREATE RULE",
        NodeEnum::CreateStatsStmt(_) => "CREATE STATISTICS",
        NodeEnum::AlterStatsStmt(_) => "ALTER STATISTICS",
        NodeEnum::RenameStmt(_) => "ALTER ... RENAME",
        NodeEnum::DoStmt(_) => "DO",
        NodeEnum::CallStmt(_) => "CALL",
        NodeEnum::TransactionStmt(_) => "BEGIN/COMMIT",
        NodeEnum::CopyStmt(_) => "COPY",
        NodeEnum::VariableShowStmt(_) => "SHOW",
        NodeEnum::ConstraintsSetStmt(_) => "SET CONSTRAINTS",
        NodeEnum::CreateTableSpaceStmt(_) => "CREATE TABLESPACE",
        NodeEnum::DropTableSpaceStmt(_) => "DROP TABLESPACE",
        NodeEnum::AlterTableSpaceOptionsStmt(_) => "ALTER TABLESPACE",
        NodeEnum::AlterTableMoveAllStmt(_) => "ALTER TABLE ALL IN TABLESPACE",
        NodeEnum::CreateFdwStmt(_) => "CREATE FOREIGN DATA WRAPPER",
        NodeEnum::AlterFdwStmt(_) => "ALTER FOREIGN DATA WRAPPER",
        NodeEnum::CreateForeignServerStmt(_) => "CREATE SERVER",
        NodeEnum::AlterForeignServerStmt(_) => "ALTER SERVER",
        NodeEnum::CreateForeignTableStmt(_) => "CREATE FOREIGN TABLE",
        NodeEnum::CreateUserMappingStmt(_) => "CREATE USER MAPPING",
        NodeEnum::AlterUserMappingStmt(_) => "ALTER USER MAPPING",
        NodeEnum::DropUserMappingStmt(_) => "DROP USER MAPPING",
        NodeEnum::ImportForeignSchemaStmt(_) => "IMPORT FOREIGN SCHEMA",
        NodeEnum::CreateAmStmt(_) => "CREATE ACCESS METHOD",
        NodeEnum::CreatePlangStmt(_) => "CREATE LANGUAGE",
        NodeEnum::CreateRoleStmt(_) => "CREATE ROLE",
        NodeEnum::AlterRoleStmt(_) | NodeEnum::AlterRoleSetStmt(_) => "ALTER ROLE",
        NodeEnum::DropRoleStmt(_) => "DROP ROLE",
        NodeEnum::CreateOpClassStmt(_) => "CREATE OPERATOR CLASS",
        NodeEnum::CreateOpFamilyStmt(_) => "CREATE OPERATOR FAMILY",
        NodeEnum::AlterOpFamilyStmt(_) => "ALTER OPERATOR FAMILY",
        NodeEnum::AlterOperatorStmt(_) => "ALTER OPERATOR",
        NodeEnum::AlterCollationStmt(_) => "ALTER COLLATION",
        NodeEnum::AlterTsdictionaryStmt(_) => "ALTER TEXT SEARCH DICTIONARY",
        NodeEnum::AlterTsconfigurationStmt(_) => "ALTER TEXT SEARCH CONFIGURATION",
        NodeEnum::DeclareCursorStmt(_) => "DECLARE CURSOR",
        NodeEnum::ClosePortalStmt(_) => "CLOSE",
        NodeEnum::FetchStmt(_) => "FETCH",
        NodeEnum::NotifyStmt(_) => "NOTIFY",
        NodeEnum::ListenStmt(_) => "LISTEN",
        NodeEnum::UnlistenStmt(_) => "UNLISTEN",
        NodeEnum::LoadStmt(_) => "LOAD",
        NodeEnum::CreatedbStmt(_) => "CREATE DATABASE",
        NodeEnum::AlterDatabaseStmt(_)
        | NodeEnum::AlterDatabaseRefreshCollStmt(_)
        | NodeEnum::AlterDatabaseSetStmt(_) => "ALTER DATABASE",
        NodeEnum::DropdbStmt(_) => "DROP DATABASE",
        NodeEnum::AlterSystemStmt(_) => "ALTER SYSTEM",
        NodeEnum::ClusterStmt(_) => "CLUSTER",
        NodeEnum::VacuumStmt(_) => "VACUUM",
        NodeEnum::ExplainStmt(_) => "EXPLAIN",
        NodeEnum::CheckPointStmt(_) => "CHECKPOINT",
        NodeEnum::DiscardStmt(_) => "DISCARD",
        NodeEnum::LockStmt(_) => "LOCK TABLE",
        NodeEnum::ReindexStmt(_) => "REINDEX",
        NodeEnum::CreateConversionStmt(_) => "CREATE CONVERSION",
        NodeEnum::CreateCastStmt(_) => "CREATE CAST",
        NodeEnum::CreateTransformStmt(_) => "CREATE TRANSFORM",
        NodeEnum::PrepareStmt(_) => "PREPARE",
        NodeEnum::ExecuteStmt(_) => "EXECUTE",
        NodeEnum::DeallocateStmt(_) => "DEALLOCATE",
        NodeEnum::DropOwnedStmt(_) => "DROP OWNED",
        NodeEnum::ReassignOwnedStmt(_) => "REASSIGN OWNED",
        NodeEnum::CreatePublicationStmt(_) => "CREATE PUBLICATION",
        NodeEnum::AlterPublicationStmt(_) => "ALTER PUBLICATION",
        NodeEnum::CreateSubscriptionStmt(_) => "CREATE SUBSCRIPTION",
        NodeEnum::AlterSubscriptionStmt(_) => "ALTER SUBSCRIPTION",
        NodeEnum::DropSubscriptionStmt(_) => "DROP SUBSCRIPTION",
        NodeEnum::ReplicaIdentityStmt(_) => "ALTER TABLE ... REPLICA IDENTITY",
        _ => "SQL statement",
    };
    label.into()
}
