use crate::model::model::{
    ColumnDef, ConstraintDef, ConstraintKind, EnumColumn, EnumDef, FunctionDef, IndexDef,
    MigrationOp, Schema, SequenceDef, TableDef,
};
use crate::parser::{choose_name, make_object_name, quote_ident};

pub fn qualified(schema: &str, name: &str) -> String {
    format!("{}.{}", quote_ident(schema), quote_ident(name))
}

fn quote_literal(value: &str) -> String {
    format!("'{}'", value.replace('\'', "''"))
}

fn idents(names: &[String]) -> String {
    names
        .iter()
        .map(|n| quote_ident(n))
        .collect::<Vec<_>>()
        .join(", ")
}

fn default_sql(expr: &str) -> String {
    let probe = format!("CREATE TABLE t (c int DEFAULT {expr});");
    if pg_query::parse(&probe, 0).is_ok_and(|p| p.protobuf.stmts.len() == 1) {
        expr.to_string()
    } else {
        format!("({expr})")
    }
}

pub fn column_sql(c: &ColumnDef) -> String {
    let mut sql = format!("{} {}", quote_ident(&c.name), c.data_type);
    if let Some(d) = &c.default_expr {
        sql.push_str(" DEFAULT ");
        sql.push_str(&default_sql(d));
    }
    if let Some(g) = &c.generated {
        sql.push_str(&format!(" GENERATED ALWAYS AS ({g}) STORED"));
    }
    if !c.nullable {
        sql.push_str(" NOT NULL");
    }
    sql
}

pub fn constraint_body(kind: &ConstraintKind) -> String {
    match kind {
        ConstraintKind::PrimaryKey { columns } => format!("PRIMARY KEY ({})", idents(columns)),
        ConstraintKind::Unique { columns } => format!("UNIQUE ({})", idents(columns)),
        ConstraintKind::ForeignKey {
            columns,
            ref_schema,
            ref_table,
            ref_columns,
            on_delete,
            on_update,
        } => {
            let mut sql = format!(
                "FOREIGN KEY ({}) REFERENCES {}",
                idents(columns),
                qualified(ref_schema, ref_table)
            );
            if !ref_columns.is_empty() {
                sql.push_str(&format!(" ({})", idents(ref_columns)));
            }
            if on_delete != "NO ACTION" {
                sql.push_str(&format!(" ON DELETE {on_delete}"));
            }
            if on_update != "NO ACTION" {
                sql.push_str(&format!(" ON UPDATE {on_update}"));
            }
            sql
        }
        ConstraintKind::Check { expr } => format!("CHECK ({expr})"),
    }
}

fn constraint_sql(c: &ConstraintDef) -> String {
    format!(
        "CONSTRAINT {} {}",
        quote_ident(&c.name),
        constraint_body(&c.kind)
    )
}

pub fn create_table_sql(t: &TableDef) -> String {
    let mut parts: Vec<String> = t.columns.iter().map(column_sql).collect();
    parts.extend(t.constraints.iter().map(constraint_sql));
    if parts.is_empty() {
        format!("CREATE TABLE {} ();", qualified(&t.schema, &t.name))
    } else {
        format!(
            "CREATE TABLE {} (\n  {}\n);",
            qualified(&t.schema, &t.name),
            parts.join(",\n  ")
        )
    }
}

pub fn create_index_sql(i: &IndexDef, concurrently: bool) -> String {
    let mut sql = format!(
        "CREATE {}INDEX {}{} ON {} USING {} ({})",
        if i.unique { "UNIQUE " } else { "" },
        if concurrently { "CONCURRENTLY " } else { "" },
        quote_ident(&i.name),
        qualified(&i.schema, &i.table),
        quote_ident(&i.method),
        i.items.join(", ")
    );
    if let Some(w) = &i.where_clause {
        sql.push_str(" WHERE ");
        sql.push_str(w);
    }
    sql.push(';');
    sql
}

pub fn not_null_check_name(table: &str, column: &str) -> String {
    make_object_name(table, column, "migraft_not_null")
}

/// The name an enum is renamed to while it is created again.
pub fn retired_enum_name(name: &str) -> String {
    make_object_name(name, "", "migraft_old")
}

fn enum_values(e: &EnumDef) -> String {
    e.values
        .iter()
        .map(|v| quote_literal(v))
        .collect::<Vec<_>>()
        .join(", ")
}

fn recreate_enum_sql(e: &EnumDef, columns: &[EnumColumn], schemas: &[&Schema]) -> Vec<String> {
    let retired = choose_name(&e.name, "", "migraft_old", |candidate| {
        schemas.iter().any(|s| {
            s.enums
                .iter()
                .any(|t| t.schema == e.schema && t.name == candidate)
                || s.tables
                    .iter()
                    .any(|t| t.schema == e.schema && t.name == candidate)
                || s.views
                    .iter()
                    .any(|t| t.schema == e.schema && t.name == candidate)
        })
    });
    let mut sql = vec![
        format!(
            "ALTER TYPE {} RENAME TO {};",
            qualified(&e.schema, &e.name),
            quote_ident(&retired)
        ),
        format!(
            "CREATE TYPE {} AS ENUM ({});",
            qualified(&e.schema, &e.name),
            enum_values(e)
        ),
    ];
    for c in columns {
        let alter = |rest: String| {
            format!(
                "ALTER TABLE {} ALTER COLUMN {} {rest};",
                qualified(&c.schema, &c.table),
                quote_ident(&c.column)
            )
        };
        if c.drop_default {
            sql.push(alter("DROP DEFAULT".into()));
        }
        let using = if c.data_type == "text" || c.data_type == "text[]" {
            format!("{}::{}", quote_ident(&c.column), c.data_type)
        } else if c.data_type.ends_with("[]") {
            format!("{}::text[]::{}", quote_ident(&c.column), c.data_type)
        } else {
            format!("{}::text::{}", quote_ident(&c.column), c.data_type)
        };
        sql.push(alter(format!("TYPE {} USING {using}", c.data_type)));
        if let Some(d) = &c.default_expr {
            sql.push(alter(format!("SET DEFAULT {}", default_sql(d))));
        }
    }
    sql.push(format!("DROP TYPE {};", qualified(&e.schema, &retired)));
    sql
}

/// A function is created with body checks off, so an SQL body may name tables that are created later.
fn function_sql(f: &FunctionDef) -> Vec<String> {
    vec![
        "SET check_function_bodies = off;".to_string(),
        format!("{};", f.definition),
        "RESET check_function_bodies;".to_string(),
    ]
}

fn sequence_sql(verb: &str, q: &SequenceDef) -> String {
    format!(
        "{verb} SEQUENCE {} {};",
        qualified(&q.schema, &q.name),
        q.options
    )
}

pub fn render_op(op: &MigrationOp) -> Vec<String> {
    render_op_in(op, &[])
}

pub(crate) fn render_op_in(op: &MigrationOp, schemas: &[&Schema]) -> Vec<String> {
    let alter = |schema: &str, table: &str, rest: String| {
        format!("ALTER TABLE {} {rest};", qualified(schema, table))
    };
    match op {
        MigrationOp::CreateSchema { name } => vec![format!("CREATE SCHEMA {};", quote_ident(name))],
        MigrationOp::DropSchema { name } => vec![format!("DROP SCHEMA {};", quote_ident(name))],
        MigrationOp::CreateEnum { r#enum } => vec![format!(
            "CREATE TYPE {} AS ENUM ({});",
            qualified(&r#enum.schema, &r#enum.name),
            enum_values(r#enum)
        )],
        MigrationOp::RecreateEnum { r#enum, columns } => {
            recreate_enum_sql(r#enum, columns, schemas)
        }
        MigrationOp::AddEnumValue {
            schema,
            name,
            value,
        } => vec![format!(
            "ALTER TYPE {} ADD VALUE {};",
            qualified(schema, name),
            quote_literal(value)
        )],
        MigrationOp::DropEnum { schema, name } => {
            vec![format!("DROP TYPE {};", qualified(schema, name))]
        }
        MigrationOp::CreateTable { table } => vec![create_table_sql(table)],
        MigrationOp::DropTable { schema, name } => {
            vec![format!("DROP TABLE {};", qualified(schema, name))]
        }
        MigrationOp::AddColumn {
            schema,
            table,
            column,
        } => vec![alter(
            schema,
            table,
            format!("ADD COLUMN {}", column_sql(column)),
        )],
        MigrationOp::DropColumn {
            schema,
            table,
            column,
        } => vec![alter(
            schema,
            table,
            format!("DROP COLUMN {}", quote_ident(column)),
        )],
        MigrationOp::AlterColumnType {
            schema,
            table,
            column,
            via_text,
        } => {
            let c = quote_ident(&column.name);
            let t = &column.data_type;
            let using = if *via_text {
                if t.ends_with("[]") {
                    format!("{c}::text[]::{t}")
                } else {
                    format!("{c}::text::{t}")
                }
            } else {
                format!("{c}::{t}")
            };
            vec![alter(
                schema,
                table,
                format!("ALTER COLUMN {c} TYPE {t} USING {using}"),
            )]
        }
        MigrationOp::SetColumnDefault {
            schema,
            table,
            column,
            expr,
        } => vec![alter(
            schema,
            table,
            format!(
                "ALTER COLUMN {} SET DEFAULT {}",
                quote_ident(column),
                default_sql(expr)
            ),
        )],
        MigrationOp::DropColumnDefault {
            schema,
            table,
            column,
        } => vec![alter(
            schema,
            table,
            format!("ALTER COLUMN {} DROP DEFAULT", quote_ident(column)),
        )],
        MigrationOp::SetColumnNotNull {
            schema,
            table,
            column,
            online,
        } => {
            let set = alter(
                schema,
                table,
                format!("ALTER COLUMN {} SET NOT NULL", quote_ident(column)),
            );
            if *online {
                let check = quote_ident(&choose_name(
                    table,
                    column,
                    "migraft_not_null",
                    |candidate| {
                        schemas.iter().any(|s| {
                            s.tables
                                .iter()
                                .find(|t| &t.schema == schema && &t.name == table)
                                .is_some_and(|t| t.constraints.iter().any(|c| c.name == candidate))
                        })
                    },
                ));
                vec![
                    alter(
                        schema,
                        table,
                        format!(
                            "ADD CONSTRAINT {check} CHECK ({} IS NOT NULL) NOT VALID",
                            quote_ident(column)
                        ),
                    ),
                    alter(schema, table, format!("VALIDATE CONSTRAINT {check}")),
                    set,
                    alter(schema, table, format!("DROP CONSTRAINT {check}")),
                ]
            } else {
                vec![set]
            }
        }
        MigrationOp::SetColumnExpression {
            schema,
            table,
            column,
            expr,
        } => vec![alter(
            schema,
            table,
            format!(
                "ALTER COLUMN {} SET EXPRESSION AS ({expr})",
                quote_ident(column)
            ),
        )],
        MigrationOp::DropColumnExpression {
            schema,
            table,
            column,
        } => vec![alter(
            schema,
            table,
            format!("ALTER COLUMN {} DROP EXPRESSION", quote_ident(column)),
        )],
        MigrationOp::DropColumnNotNull {
            schema,
            table,
            column,
        } => vec![alter(
            schema,
            table,
            format!("ALTER COLUMN {} DROP NOT NULL", quote_ident(column)),
        )],
        MigrationOp::AddConstraint {
            schema,
            table,
            constraint,
            not_valid,
        } => vec![alter(
            schema,
            table,
            format!(
                "ADD {}{}",
                constraint_sql(constraint),
                if *not_valid { " NOT VALID" } else { "" }
            ),
        )],
        MigrationOp::ValidateConstraint {
            schema,
            table,
            name,
        } => vec![alter(
            schema,
            table,
            format!("VALIDATE CONSTRAINT {}", quote_ident(name)),
        )],
        MigrationOp::DropConstraint {
            schema,
            table,
            name,
        } => vec![alter(
            schema,
            table,
            format!("DROP CONSTRAINT {}", quote_ident(name)),
        )],
        MigrationOp::CreateIndex {
            index,
            concurrently,
        } => vec![create_index_sql(index, *concurrently)],
        MigrationOp::DropIndex {
            schema,
            name,
            concurrently,
        } => vec![format!(
            "DROP INDEX {}{};",
            if *concurrently { "CONCURRENTLY " } else { "" },
            qualified(schema, name)
        )],
        MigrationOp::CreateSequence { sequence } => vec![sequence_sql("CREATE", sequence)],
        MigrationOp::AlterSequence { sequence } => vec![sequence_sql("ALTER", sequence)],
        MigrationOp::DropSequence { schema, name } => {
            vec![format!("DROP SEQUENCE {};", qualified(schema, name))]
        }
        MigrationOp::CreateFunction { function } | MigrationOp::ReplaceFunction { function } => {
            function_sql(function)
        }
        MigrationOp::DropFunction {
            schema,
            name,
            args,
            defaults,
            ..
        } => {
            let mut sql: Vec<String> = defaults
                .iter()
                .map(|d| {
                    alter(
                        &d.schema,
                        &d.table,
                        format!("ALTER COLUMN {} DROP DEFAULT", quote_ident(&d.column)),
                    )
                })
                .collect();
            sql.push(format!(
                "DROP FUNCTION {}({args});",
                qualified(schema, name)
            ));
            sql
        }
        MigrationOp::CreateView { view } => vec![format!("{};", view.definition)],
        MigrationOp::DropViews { views } => vec![format!(
            "DROP VIEW {};",
            views
                .iter()
                .map(|v| qualified(&v.schema, &v.name))
                .collect::<Vec<_>>()
                .join(", ")
        )],
        MigrationOp::CreateTrigger { trigger } => vec![format!("{};", trigger.definition)],
        MigrationOp::DropTrigger {
            schema,
            table,
            name,
        } => vec![format!(
            "DROP TRIGGER {} ON {};",
            quote_ident(name),
            qualified(schema, table)
        )],
    }
}
