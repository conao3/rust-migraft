use migraft::Error;
use migraft::model::model::{ConstraintDef, ConstraintKind, MigrationOp, Schema, TableDef};
use migraft::parser::{make_object_name, parse_schema, quote_ident};
use migraft::render::render_op;

fn schema(sql: &str) -> Schema {
    parse_schema(sql).unwrap_or_else(|e| panic!("{e}"))
}

fn table<'a>(s: &'a Schema, schema: &str, name: &str) -> &'a TableDef {
    s.tables
        .iter()
        .find(|t| t.schema == schema && t.name == name)
        .unwrap()
}

fn constraint<'a>(t: &'a TableDef, name: &str) -> &'a ConstraintDef {
    t.constraints
        .iter()
        .find(|c| c.name == name)
        .unwrap_or_else(|| {
            panic!(
                "{name} not in {:?}",
                t.constraints.iter().map(|c| &c.name).collect::<Vec<_>>()
            )
        })
}

#[test]
fn types_are_canonical() {
    let s = schema(
        "CREATE TABLE t (a int, b int8, c varchar(10), d bool, e timestamptz, f float8, \
         g numeric(10, 2), h int[], i double precision, j char(3), k serial, l timestamp, \
         m interval, n interval(3), o interval YEAR, p interval YEAR TO MONTH, \
         q interval DAY TO SECOND, r interval DAY TO SECOND(3), s interval MINUTE TO SECOND(2))",
    );
    let types: Vec<(&str, &str)> = table(&s, "public", "t")
        .columns
        .iter()
        .map(|c| (c.name.as_str(), c.data_type.as_str()))
        .collect();
    assert_eq!(
        types,
        vec![
            ("a", "integer"),
            ("b", "bigint"),
            ("c", "character varying(10)"),
            ("d", "boolean"),
            ("e", "timestamp with time zone"),
            ("f", "double precision"),
            ("g", "numeric(10,2)"),
            ("h", "integer[]"),
            ("i", "double precision"),
            ("j", "character(3)"),
            ("k", "serial"),
            ("l", "timestamp without time zone"),
            ("m", "interval"),
            ("n", "interval(3)"),
            ("o", "interval year"),
            ("p", "interval year to month"),
            ("q", "interval day to second"),
            ("r", "interval day to second(3)"),
            ("s", "interval minute to second(2)"),
        ]
    );
}

#[test]
fn default_schema_and_default_names() {
    let s = schema(
        "CREATE SCHEMA app; CREATE TABLE app.p (id int PRIMARY KEY, code text UNIQUE);\
         CREATE TABLE c (id int, p_id int REFERENCES app.p, qty int CHECK (qty > 0), \
         CHECK (qty < 10 AND id > 0), UNIQUE (id, qty));\
         CREATE INDEX ON c (qty);",
    );
    assert_eq!(s.schemas, vec!["app".to_string()]);
    let p = table(&s, "app", "p");
    assert!(matches!(
        constraint(p, "p_pkey").kind,
        ConstraintKind::PrimaryKey { .. }
    ));
    assert!(matches!(
        constraint(p, "p_code_key").kind,
        ConstraintKind::Unique { .. }
    ));
    assert!(!p.columns.iter().find(|c| c.name == "id").unwrap().nullable);
    let c = table(&s, "public", "c");
    match &constraint(c, "c_p_id_fkey").kind {
        ConstraintKind::ForeignKey {
            ref_schema,
            ref_table,
            on_delete,
            ..
        } => {
            assert_eq!((ref_schema.as_str(), ref_table.as_str()), ("app", "p"));
            assert_eq!(on_delete, "NO ACTION");
        }
        other => panic!("{other:?}"),
    }
    constraint(c, "c_qty_check");
    constraint(c, "c_check");
    constraint(c, "c_id_qty_key");
    assert_eq!(s.indexes[0].name, "c_qty_idx");
    assert_eq!(s.indexes[0].schema, "public");
}

#[test]
fn alter_table_add_constraint_is_folded_in() {
    let s = schema(
        "CREATE TABLE a (id int); CREATE TABLE b (a_id int);\
         ALTER TABLE ONLY a ADD CONSTRAINT a_pk PRIMARY KEY (id);\
         ALTER TABLE b ADD CONSTRAINT b_a FOREIGN KEY (a_id) REFERENCES a (id) ON DELETE CASCADE;",
    );
    constraint(table(&s, "public", "a"), "a_pk");
    match &constraint(table(&s, "public", "b"), "b_a").kind {
        ConstraintKind::ForeignKey { on_delete, .. } => assert_eq!(on_delete, "CASCADE"),
        other => panic!("{other:?}"),
    }
}

#[test]
fn long_names_are_truncated_like_postgres() {
    let long = "a".repeat(40);
    assert_eq!(make_object_name(&long, &long, "fkey").len(), 63);
    assert_eq!(make_object_name("t", "c", "fkey"), "t_c_fkey");
}

#[test]
fn unsupported_statements_are_named() {
    for (sql, name) in [
        ("CREATE POLICY p ON x USING (true);", "CREATE POLICY"),
        (
            "CREATE TABLE t (a int) WITH (fillfactor = 50);",
            "CREATE TABLE ... WITH",
        ),
        (
            "CREATE TABLE t (a int) TABLESPACE ts;",
            "CREATE TABLE ... TABLESPACE",
        ),
        (
            "CREATE TABLE t (a int) USING heap;",
            "CREATE TABLE ... USING",
        ),
        (
            "CREATE TABLE t (a int) ON COMMIT DELETE ROWS;",
            "CREATE TABLE ... ON COMMIT",
        ),
        (
            "CREATE TABLE t (a text COMPRESSION pglz);",
            "column COMPRESSION",
        ),
        (
            "CREATE TABLE t (a text STORAGE EXTERNAL);",
            "column STORAGE",
        ),
        (
            "CREATE TABLE t (a int, CHECK (a > 0) NOT ENFORCED);",
            "NOT ENFORCED",
        ),
        (
            "CREATE TABLE p (id int PRIMARY KEY); CREATE TABLE t (a int, FOREIGN KEY (a) REFERENCES p(id) NOT ENFORCED);",
            "NOT ENFORCED",
        ),
        (
            "CREATE TABLE t (a int, b daterange, PRIMARY KEY (a, b WITHOUT OVERLAPS));",
            "WITHOUT OVERLAPS",
        ),
        (
            "CREATE TABLE p (id int, r daterange); CREATE TABLE t (a int, b daterange, FOREIGN KEY (a, PERIOD b) REFERENCES p (id, PERIOD r));",
            "PERIOD",
        ),
        (
            "CREATE TABLE t (a int PRIMARY KEY USING INDEX TABLESPACE ts);",
            "USING INDEX TABLESPACE",
        ),
        (
            "CREATE MATERIALIZED VIEW m AS SELECT 1;",
            "CREATE MATERIALIZED VIEW",
        ),
        (
            "CREATE PROCEDURE p() LANGUAGE sql AS 'select 1';",
            "CREATE PROCEDURE",
        ),
        (
            "CREATE TABLE x (a int); CREATE FUNCTION f() RETURNS trigger LANGUAGE plpgsql AS 'begin return null; end'; \
             CREATE CONSTRAINT TRIGGER t AFTER INSERT ON x FOR EACH ROW EXECUTE FUNCTION f();",
            "CREATE CONSTRAINT TRIGGER",
        ),
        (
            "CREATE TABLE x (a int); CREATE VIEW v AS SELECT a FROM x; \
             CREATE FUNCTION f() RETURNS trigger LANGUAGE plpgsql AS 'begin return null; end'; \
             CREATE TRIGGER t INSTEAD OF INSERT ON v FOR EACH ROW EXECUTE FUNCTION f();",
            "triggers on views",
        ),
        (
            "CREATE TABLE x (a int); CREATE SEQUENCE q OWNED BY x.a;",
            "OWNED BY",
        ),
        (
            "CREATE TEMPORARY VIEW v AS SELECT 1;",
            "CREATE TEMPORARY VIEW",
        ),
        (
            "CREATE TABLE x (a int); CREATE VIEW v AS SELECT a FROM x; \
             CREATE FUNCTION f() RETURNS bigint LANGUAGE sql BEGIN ATOMIC SELECT count(*) FROM v; END;",
            "reads a view",
        ),
        (
            "CREATE TABLE x (a int, EXCLUDE USING gist (a WITH =));",
            "EXCLUDE",
        ),
        (
            "CREATE TABLE x (a int) PARTITION BY RANGE (a);",
            "partitioned",
        ),
    ] {
        match parse_schema(sql) {
            Err(e @ Error::Unsupported(_)) => {
                assert!(e.to_string().contains(name), "{e}");
                assert_eq!(e.exit_code(), 254);
            }
            other => panic!("{sql}: {other:?}"),
        }
    }
    assert!(matches!(
        parse_schema("CREATE TABLE ("),
        Err(Error::Syntax(_))
    ));
}

#[test]
fn duplicates_are_rejected() {
    assert!(parse_schema("CREATE TABLE t (a int); CREATE TABLE t (b int);").is_err());
    assert!(parse_schema("CREATE TABLE t (a int, a int);").is_err());
}

#[test]
fn identifiers_are_quoted_when_needed() {
    assert_eq!(quote_ident("users"), "users");
    assert_eq!(quote_ident("User"), "\"User\"");
    assert_eq!(quote_ident("order"), "\"order\"");
    assert_eq!(quote_ident("a\"b"), "\"a\"\"b\"");
    assert_eq!(quote_ident("1a"), "\"1a\"");
}

#[test]
fn indexes_keep_expressions_and_options() {
    let s = schema(
        "CREATE TABLE t (a text, b int);\
         CREATE UNIQUE INDEX CONCURRENTLY t_x ON t USING btree (lower(a), b DESC NULLS LAST) WHERE b > 0;",
    );
    let i = &s.indexes[0];
    assert!(i.unique);
    assert_eq!(
        i.items,
        vec!["(lower(a))".to_string(), "b DESC NULLS LAST".to_string()]
    );
    assert_eq!(i.where_clause.as_deref(), Some("b > 0"));
}

#[test]
fn online_not_null_leaves_no_constraint_behind() {
    let sql = render_op(&MigrationOp::SetColumnNotNull {
        schema: "public".into(),
        table: "users".into(),
        column: "email".into(),
        online: true,
    });
    assert_eq!(
        sql,
        vec![
            "ALTER TABLE public.users ADD CONSTRAINT users_email_migraft_not_null CHECK (email IS NOT NULL) NOT VALID;",
            "ALTER TABLE public.users VALIDATE CONSTRAINT users_email_migraft_not_null;",
            "ALTER TABLE public.users ALTER COLUMN email SET NOT NULL;",
            "ALTER TABLE public.users DROP CONSTRAINT users_email_migraft_not_null;",
        ]
    );
    let plain = render_op(&MigrationOp::SetColumnNotNull {
        schema: "public".into(),
        table: "users".into(),
        column: "email".into(),
        online: false,
    });
    assert_eq!(
        plain,
        vec!["ALTER TABLE public.users ALTER COLUMN email SET NOT NULL;"]
    );
}

#[test]
fn rendering_quotes_identifiers_and_literals() {
    let sql = render_op(&MigrationOp::AddEnumValue {
        schema: "My Schema".into(),
        name: "mood".into(),
        value: "it's".into(),
    });
    assert_eq!(
        sql,
        vec!["ALTER TYPE \"My Schema\".mood ADD VALUE 'it''s';"]
    );
    let drop = render_op(&MigrationOp::DropIndex {
        schema: "public".into(),
        name: "Idx".into(),
        concurrently: true,
    });
    assert_eq!(drop, vec!["DROP INDEX CONCURRENTLY public.\"Idx\";"]);
}

#[test]
fn diff_of_identical_schemas_is_empty() {
    let sql = "CREATE TYPE m AS ENUM ('a'); CREATE TABLE t (id int PRIMARY KEY, m m);";
    for online in [false, true] {
        assert!(
            migraft::compute_diff(sql, sql, online)
                .unwrap()
                .steps
                .is_empty()
        );
    }
}

#[test]
fn search_path_is_honored_or_rejected() {
    for rejected in [
        "CREATE SCHEMA app; SET search_path TO app; CREATE TABLE t (a int);",
        "CREATE SCHEMA app; SET search_path = app, public; CREATE TABLE t (a int);",
        "CREATE SCHEMA app; SET search_path = public, app; CREATE TABLE t (a int);",
        "SET search_path = ''; CREATE TABLE t (a int);",
        "SET search_path = pg_catalog; CREATE TABLE t (a int);",
        "SET search_path = \"$user\"; CREATE TABLE t (a int);",
    ] {
        match parse_schema(rejected) {
            Err(e @ Error::Unsupported(_)) => {
                assert_eq!(e.exit_code(), 254);
            }
            other => panic!("{rejected}: {other:?}"),
        }
    }

    for accepted in [
        "SET search_path TO public; CREATE TABLE t (a int);",
        "SET search_path = pg_catalog, public; CREATE TABLE t (a int);",
        "SET search_path = \"$user\", public; CREATE TABLE t (a int);",
        "SET search_path TO DEFAULT; CREATE TABLE t (a int);",
        "RESET search_path; CREATE TABLE t (a int);",
        "SET client_encoding = 'UTF8'; CREATE TABLE t (a int);",
    ] {
        let s = schema(accepted);
        table(&s, "public", "t");
    }
}

#[test]
fn unnamed_expression_index_default_names() {
    let s = schema(
        "CREATE TABLE u (email text, a int, b int);\
         CREATE INDEX ON u (lower(email));\
         CREATE INDEX ON u ((email::text));\
         CREATE INDEX ON u ((a + b));",
    );
    let names: Vec<&str> = s.indexes.iter().map(|i| i.name.as_str()).collect();
    assert!(names.contains(&"u_lower_idx"), "{names:?}");
    assert!(names.contains(&"u_email_idx"), "{names:?}");
    assert!(names.contains(&"u_expr_idx"), "{names:?}");
}

#[test]
fn ordinary_constraints_parse() {
    let s = schema(
        "CREATE TABLE p (id int PRIMARY KEY, code text UNIQUE);\
         CREATE TABLE c (\
           id int,\
           p_id int,\
           qty int,\
           PRIMARY KEY (id),\
           UNIQUE (p_id, qty),\
           CHECK (qty > 0),\
           FOREIGN KEY (p_id) REFERENCES p (id)\
         );",
    );
    let p = table(&s, "public", "p");
    constraint(p, "p_pkey");
    constraint(p, "p_code_key");
    let c = table(&s, "public", "c");
    constraint(c, "c_pkey");
    constraint(c, "c_p_id_qty_key");
    constraint(c, "c_qty_check");
    constraint(c, "c_p_id_fkey");
}

#[test]
fn enum_columns_record_their_enum() {
    let s = schema(
        "CREATE SCHEMA app; CREATE TYPE mood AS ENUM ('a'); CREATE TYPE app.level AS ENUM ('x');\
         CREATE TABLE t (a mood, b mood[], c app.level, d public.mood, e text);\
         ALTER TABLE t ADD COLUMN f app.level;",
    );
    let refs: Vec<(&str, Vec<String>)> = table(&s, "public", "t")
        .columns
        .iter()
        .map(|c| (c.name.as_str(), c.type_ref.clone()))
        .collect();
    let key = |s: &str, n: &str| vec![s.to_string(), n.to_string()];
    assert_eq!(
        refs,
        vec![
            ("a", key("public", "mood")),
            ("b", key("public", "mood")),
            ("c", key("app", "level")),
            ("d", key("public", "mood")),
            ("e", vec![]),
            ("f", key("app", "level")),
        ]
    );
}

#[test]
fn removed_enum_label_recreates_the_enum_through_text() {
    let from = "CREATE TYPE mood AS ENUM ('a', 'b', 'c');\
                CREATE TABLE t (id int PRIMARY KEY, m mood NOT NULL DEFAULT 'a', n mood DEFAULT 'b', o mood);";
    let to = "CREATE TYPE mood AS ENUM ('c', 'a');\
              CREATE TABLE t (id int PRIMARY KEY, m mood NOT NULL DEFAULT 'a', n mood DEFAULT 'c', o text);";
    let plan = migraft::compute_diff(from, to, false).unwrap();
    let step = &plan.steps[0];
    assert!(matches!(step.op, MigrationOp::RecreateEnum { .. }));
    assert!(plan.destructive);
    assert_eq!(
        step.statements,
        vec![
            "ALTER TYPE public.mood RENAME TO mood_migraft_old;",
            "CREATE TYPE public.mood AS ENUM ('c', 'a');",
            "ALTER TABLE public.t ALTER COLUMN m DROP DEFAULT;",
            "ALTER TABLE public.t ALTER COLUMN m TYPE mood USING m::text::mood;",
            "ALTER TABLE public.t ALTER COLUMN m SET DEFAULT 'a';",
            "ALTER TABLE public.t ALTER COLUMN n DROP DEFAULT;",
            "ALTER TABLE public.t ALTER COLUMN n TYPE mood USING n::text::mood;",
            "ALTER TABLE public.t ALTER COLUMN o TYPE text USING o::text;",
            "DROP TYPE public.mood_migraft_old;",
        ]
    );
    let codes: Vec<_> = step
        .hazards
        .iter()
        .map(|h| migraft::plan::hazard_code_name(h.code))
        .collect();
    assert_eq!(codes, vec!["EnumRecreationRequired", "ColumnTypeRewrite"]);
    assert!(plan.steps[1..].iter().any(|s| s.statements
        == vec!["ALTER TABLE public.t ALTER COLUMN n SET DEFAULT 'c';".to_string()]));
}

#[test]
fn sequences_have_every_option_resolved() {
    let s = schema(
        "CREATE SEQUENCE a; CREATE SEQUENCE s.b AS integer INCREMENT -2 MAXVALUE 10 CACHE 3 CYCLE; \
         CREATE SEQUENCE c START 100 OWNED BY NONE;",
    );
    let options: Vec<(&str, &str)> = s
        .sequences
        .iter()
        .map(|q| (q.name.as_str(), q.options.as_str()))
        .collect();
    assert_eq!(
        options,
        [
            (
                "a",
                "AS bigint INCREMENT BY 1 MINVALUE 1 MAXVALUE 9223372036854775807 START WITH 1 CACHE 1 NO CYCLE"
            ),
            (
                "c",
                "AS bigint INCREMENT BY 1 MINVALUE 1 MAXVALUE 9223372036854775807 START WITH 100 CACHE 1 NO CYCLE"
            ),
            (
                "b",
                "AS integer INCREMENT BY -2 MINVALUE -2147483648 MAXVALUE 10 START WITH 10 CACHE 3 CYCLE"
            ),
        ]
    );
    assert!(parse_schema("CREATE SEQUENCE q INCREMENT 0;").is_err());
    assert!(parse_schema("CREATE SEQUENCE q START 0;").is_err());
}

#[test]
fn functions_record_identity_arguments_and_their_phase() {
    let s = schema(
        "CREATE TABLE t (id int); \
         CREATE FUNCTION f(a int, OUT b text, VARIADIC c text[]) LANGUAGE sql AS $$ select 'x' $$; \
         CREATE FUNCTION g(x t) RETURNS int LANGUAGE sql AS $$ select 1 $$; \
         CREATE FUNCTION h(x int) RETURNS int RETURN x * 2; \
         CREATE FUNCTION k() RETURNS bigint LANGUAGE sql BEGIN ATOMIC SELECT count(*) FROM t; END; \
         CREATE FUNCTION s.p() RETURNS bigint LANGUAGE sql AS 'select count(*) from t';",
    );
    let fs: Vec<(&str, &str, bool)> = s
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f.args.as_str(), f.after_tables))
        .collect();
    assert_eq!(
        fs,
        [
            ("f", "integer, text[]", false),
            ("g", "t", true),
            ("h", "integer", false),
            ("k", "", true),
            ("p", "", false),
        ]
    );
    let f = &s.functions[0];
    assert!(
        f.definition
            .starts_with("CREATE OR REPLACE FUNCTION public.f("),
        "{}",
        f.definition
    );
    assert!(!f.signature.contains("LANGUAGE"), "{}", f.signature);
}

#[test]
fn function_body_changes_replace_and_signature_changes_recreate() {
    let from = schema("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql AS 'select x';");
    let body = schema("CREATE FUNCTION f(x int) RETURNS int LANGUAGE sql AS 'select x + 1';");
    let result = schema("CREATE FUNCTION f(x int) RETURNS bigint LANGUAGE sql AS 'select x';");
    let ops = migraft::plan::plan_between(&from, &body, false).unwrap();
    assert!(matches!(
        ops.steps.as_slice(),
        [s] if matches!(s.op, MigrationOp::ReplaceFunction { .. })
    ));
    let ops = migraft::plan::plan_between(&from, &result, false).unwrap();
    let kinds: Vec<_> = ops
        .steps
        .iter()
        .map(|s| match &s.op {
            MigrationOp::DropFunction { late, .. } => format!("drop late={late}"),
            MigrationOp::CreateFunction { .. } => "create".to_string(),
            other => format!("{other:?}"),
        })
        .collect();
    assert_eq!(kinds, ["drop late=false", "create"]);
    assert_eq!(
        render_op(&ops.steps[0].op),
        ["DROP FUNCTION public.f(integer);"]
    );
}

#[test]
fn views_are_ranked_and_rebuilt_together() {
    let from = schema(
        "CREATE TABLE t (id int, n int); CREATE VIEW b AS SELECT id FROM a; CREATE VIEW a AS SELECT id, n FROM t;",
    );
    let ranks: Vec<(&str, &str)> = from
        .views
        .iter()
        .map(|v| (v.rank.as_str(), v.name.as_str()))
        .collect();
    assert_eq!(ranks, [("0000", "a"), ("0001", "b")]);
    let to = schema(
        "CREATE TABLE t (id int, n int); CREATE VIEW a AS SELECT id, n FROM t WHERE n > 0; \
         CREATE VIEW b AS SELECT id FROM a;",
    );
    let plan = migraft::plan::plan_between(&from, &to, false).unwrap();
    let sql: Vec<String> = plan
        .steps
        .iter()
        .flat_map(|s| s.statements.clone())
        .collect();
    assert_eq!(
        sql,
        [
            "DROP VIEW public.a, public.b;",
            "CREATE VIEW public.a AS SELECT id, n FROM t WHERE n > 0;",
            "CREATE VIEW public.b AS SELECT id FROM a;",
        ]
    );
    assert!(parse_schema("CREATE VIEW v AS SELECT 1; CREATE VIEW v AS SELECT 2;").is_err());
    assert!(
        parse_schema("CREATE VIEW v AS SELECT 1; CREATE OR REPLACE VIEW v AS SELECT 2;").is_ok()
    );
}

#[test]
fn triggers_follow_their_table_and_function() {
    let from = schema(
        "CREATE TABLE t (id int, n int); \
         CREATE FUNCTION tg() RETURNS trigger LANGUAGE plpgsql AS 'begin return new; end'; \
         CREATE TRIGGER trg BEFORE UPDATE OF n ON t FOR EACH ROW EXECUTE FUNCTION tg();",
    );
    let tr = &from.triggers[0];
    assert_eq!(tr.function, ["public", "tg", ""]);
    assert_eq!(
        tr.definition,
        "CREATE TRIGGER trg BEFORE UPDATE OF n ON public.t FOR EACH ROW EXECUTE FUNCTION public.tg()"
    );
    let to = schema(
        "CREATE TABLE t (id int, n bigint); \
         CREATE FUNCTION tg() RETURNS trigger LANGUAGE plpgsql AS 'begin return new; end'; \
         CREATE TRIGGER trg BEFORE UPDATE OF n ON t FOR EACH ROW EXECUTE FUNCTION tg();",
    );
    let plan = migraft::plan::plan_between(&from, &to, false).unwrap();
    let first = &plan.steps[0].statements[0];
    let last = &plan.steps.last().unwrap().statements[0];
    assert_eq!(first, "DROP TRIGGER trg ON public.t;");
    assert!(last.starts_with("CREATE TRIGGER trg"), "{last}");
    assert!(
        parse_schema("CREATE TABLE t (id int); CREATE TRIGGER x BEFORE INSERT ON t FOR EACH ROW EXECUTE FUNCTION nope();")
            .is_err()
    );
}

#[test]
fn sequences_are_created_before_tables_and_dropped_after() {
    let from = schema("CREATE TABLE t (id int);");
    let to = schema(
        "CREATE SEQUENCE q; CREATE TABLE t (id int DEFAULT nextval('q')); CREATE TABLE u (id int DEFAULT nextval('q'));",
    );
    let plan = migraft::plan::plan_between(&from, &to, false).unwrap();
    assert!(matches!(
        plan.steps[0].op,
        MigrationOp::CreateSequence { .. }
    ));
    let back = migraft::plan::plan_between(&to, &from, false).unwrap();
    assert!(matches!(
        back.steps.last().unwrap().op,
        MigrationOp::DropSequence { .. }
    ));
    assert!(back.destructive);
}

#[test]
fn generated_columns_are_parsed_and_rendered() {
    let s = schema("CREATE TABLE t (a int, b int GENERATED ALWAYS AS (a * 2) STORED NOT NULL);");
    let b = &table(&s, "public", "t").columns[1];
    assert_eq!(b.generated.as_deref(), Some("a * 2"));
    assert!(!b.nullable);
    assert_eq!(
        migraft::render::column_sql(b),
        "b integer GENERATED ALWAYS AS (a * 2) STORED NOT NULL"
    );
    match parse_schema("CREATE TABLE t (a int, b int GENERATED ALWAYS AS (a * 2) VIRTUAL);") {
        Err(e @ Error::Unsupported(_)) => assert!(e.to_string().contains("VIRTUAL"), "{e}"),
        other => panic!("{other:?}"),
    }
    assert!(
        parse_schema("CREATE TABLE t (a int, b int DEFAULT 1 GENERATED ALWAYS AS (a * 2) STORED);")
            .is_err()
    );
}

#[test]
fn generated_columns_change_in_place_or_are_replaced() {
    let plain = schema("CREATE TABLE t (a int, b int);");
    let gen1 = schema("CREATE TABLE t (a int, b int GENERATED ALWAYS AS (a * 2) STORED);");
    let gen2 = schema("CREATE TABLE t (a int, b int GENERATED ALWAYS AS (a * 3) STORED);");
    let sql = |from: &Schema, to: &Schema| -> Vec<String> {
        migraft::plan::plan_between(from, to, false)
            .unwrap()
            .steps
            .iter()
            .flat_map(|s| s.statements.clone())
            .collect()
    };
    assert_eq!(
        sql(&gen1, &gen2),
        ["ALTER TABLE public.t ALTER COLUMN b SET EXPRESSION AS (a * 3);"]
    );
    assert_eq!(
        sql(&gen1, &plain),
        ["ALTER TABLE public.t ALTER COLUMN b DROP EXPRESSION;"]
    );
    assert_eq!(
        sql(&plain, &gen1),
        [
            "ALTER TABLE public.t DROP COLUMN b;",
            "ALTER TABLE public.t ADD COLUMN b integer GENERATED ALWAYS AS (a * 2) STORED;",
        ]
    );
    let plan = migraft::plan::plan_between(&gen1, &plain, false).unwrap();
    assert!(plan.destructive);
}

#[test]
fn default_expressions_preserve_b_expr_parentheses_and_reparse_idempotently() {
    let ddl = "\
        CREATE TABLE t (\
          id int PRIMARY KEY,\
          c_not boolean DEFAULT (NOT false),\
          c_and boolean DEFAULT (1 > 0 AND 2 > 1),\
          c_or boolean DEFAULT (1 > 0 OR 2 < 1),\
          c_in boolean DEFAULT ('a' IN ('a', 'b')),\
          c_between boolean DEFAULT (1 BETWEEN 0 AND 2),\
          c_like boolean DEFAULT ('abc' LIKE 'a%'),\
          c_isnull boolean DEFAULT (NULL IS NULL),\
          c_istrue boolean DEFAULT (true IS TRUE),\
          c_plain int\
        );\
        ALTER TABLE t ALTER COLUMN c_plain SET DEFAULT (NOT true IS FALSE);";
    let first = schema(ddl);
    let rendered = migraft::output::schema_text(&migraft::plan::creation_ops(&first));
    let second = schema(&rendered);
    assert_eq!(first, second, "{rendered}");
    assert!(
        migraft::plan::plan_between(&first, &second, false)
            .unwrap()
            .steps
            .is_empty()
    );

    let fallback = render_op(&MigrationOp::SetColumnDefault {
        schema: "public".into(),
        table: "t".into(),
        column: "flag".into(),
        expr: "NOT false".into(),
    });
    assert_eq!(
        fallback,
        ["ALTER TABLE public.t ALTER COLUMN flag SET DEFAULT (NOT false);"]
    );
}

#[test]
fn full_ast_walk_tracks_return_functions_and_all_view_subquery_constructs() {
    let s = schema(
        "CREATE TABLE t (id int, x int);\
         CREATE FUNCTION ret_count() RETURNS bigint LANGUAGE sql RETURN (SELECT count(*) FROM t);\
         CREATE FUNCTION lim_rows() RETURNS SETOF int LANGUAGE sql BEGIN ATOMIC SELECT 1 LIMIT (SELECT count(*) FROM t); END;",
    );
    for name in ["ret_count", "lim_rows"] {
        let f = s.functions.iter().find(|f| f.name == name).unwrap();
        assert!(f.after_tables, "{name} must come after tables");
    }
    match parse_schema(
        "CREATE TABLE t (id int); CREATE VIEW v AS SELECT id FROM t;\
         CREATE FUNCTION bad() RETURNS bigint LANGUAGE sql RETURN (SELECT count(*) FROM v);",
    ) {
        Err(e @ Error::Unsupported(_)) => assert!(e.to_string().contains("reads a view"), "{e}"),
        other => panic!("expected view-reading RETURN function rejection, got {other:?}"),
    }

    let queries = [
        "SELECT ARRAY[(SELECT count(*) FROM zz_base)] AS v",
        "SELECT (ARRAY(SELECT id FROM zz_base))[1] AS v",
        "SELECT count(*) OVER (ORDER BY (SELECT count(*) FROM zz_base)) AS v FROM t",
        "SELECT count(*) OVER w AS v FROM t WINDOW w AS (PARTITION BY (SELECT count(*) FROM zz_base))",
        "SELECT id AS v FROM t LIMIT (SELECT count(*) FROM zz_base)",
        "SELECT count(*) AS v FROM t GROUP BY GROUPING SETS (((SELECT count(*) FROM zz_base)))",
        "SELECT DISTINCT ON ((SELECT count(*) FROM zz_base)) id AS v FROM t",
        "SELECT count(*) FILTER (WHERE EXISTS (SELECT 1 FROM zz_base)) AS v FROM t",
        "VALUES ((SELECT count(*) FROM zz_base))",
        "SELECT sub.column1 AS v FROM t, LATERAL (VALUES ((SELECT count(*) FROM zz_base))) AS sub",
        "SELECT json_object('n': (SELECT count(*) FROM zz_base)) AS v",
        "SELECT json_arrayagg((SELECT count(*) FROM zz_base)) AS v FROM t",
        "SELECT xmlelement(NAME item, (SELECT count(*) FROM zz_base)) AS v",
        "SELECT id AS v FROM t TABLESAMPLE system ((SELECT 50 FROM zz_base LIMIT 1))",
        "SELECT CASE (SELECT count(*) FROM zz_base) WHEN 0 THEN 0 ELSE 1 END AS v",
    ];
    for q in queries {
        let ddl = format!(
            "CREATE TABLE t (id int); CREATE VIEW zz_base AS SELECT id FROM t; CREATE VIEW aa AS {q};"
        );
        let parsed = schema(&ddl);
        let ranks: Vec<(&str, &str)> = parsed
            .views
            .iter()
            .map(|v| (v.rank.as_str(), v.name.as_str()))
            .collect();
        assert_eq!(ranks, [("0000", "zz_base"), ("0001", "aa")], "{q}");
    }

    // collect_columns also walks constructs skipped by NodeEnum::nodes()
    let check_s =
        schema("CREATE TABLE t (qty int, CHECK (CASE qty WHEN 0 THEN false ELSE true END));");
    constraint(table(&check_s, "public", "t"), "t_qty_check");
}

#[test]
fn cte_lexical_scopes_do_not_trigger_false_cycles_or_view_rejections() {
    // View with a same-named CTE
    let same = schema(
        "CREATE TABLE items (id int);\
         CREATE VIEW active_items AS WITH active_items AS (SELECT id FROM items) SELECT id FROM active_items;",
    );
    assert_eq!(same.views[0].rank, "0000");

    // Two views using each other's names as local CTEs
    let mutual = schema(
        "CREATE TABLE items (id int);\
         CREATE VIEW alpha AS WITH beta AS (SELECT id FROM items) SELECT id FROM beta;\
         CREATE VIEW beta AS WITH alpha AS (SELECT id FROM items) SELECT id FROM alpha;",
    );
    assert!(mutual.views.iter().all(|v| v.rank == "0000"));

    // Recursive view (desugared by PostgreSQL to WITH RECURSIVE)
    let rec = schema(
        "CREATE RECURSIVE VIEW nums (n) AS VALUES (1) UNION ALL SELECT n + 1 FROM nums WHERE n < 5;",
    );
    assert_eq!(rec.views[0].rank, "0000");

    // Non-recursive CTE reading an actual view of the same name in its own body
    let non_rec_dep = schema(
        "CREATE VIEW zz_v AS SELECT 1 AS id;\
         CREATE VIEW aa_v AS WITH zz_v AS (SELECT id FROM zz_v) SELECT id FROM zz_v;",
    );
    let ranks: Vec<(&str, &str)> = non_rec_dep
        .views
        .iter()
        .map(|v| (v.rank.as_str(), v.name.as_str()))
        .collect();
    assert_eq!(ranks, [("0000", "zz_v"), ("0001", "aa_v")]);

    // BEGIN ATOMIC function with a CTE shadowing an existing view name
    let fn_cte = schema(
        "CREATE TABLE t (id int);\
         CREATE VIEW summary AS SELECT id FROM t;\
         CREATE FUNCTION count_local() RETURNS bigint LANGUAGE sql \
           BEGIN ATOMIC WITH summary AS (SELECT id FROM t) SELECT count(*) FROM summary; END;",
    );
    assert!(fn_cte.functions[0].after_tables);
}

#[test]
fn serial_null_and_serial_type_changes_are_rejected_with_254() {
    for bad_ddl in [
        "CREATE TABLE t (id serial NULL);",
        "CREATE TABLE t (id bigserial NULL);",
        "CREATE TABLE t (id smallserial NULL);",
        "CREATE TABLE t (a int); ALTER TABLE t ADD COLUMN id serial NULL;",
    ] {
        match parse_schema(bad_ddl) {
            Err(e @ Error::Invalid(_)) => {
                assert_eq!(e.exit_code(), 254);
                assert!(e.to_string().contains("id"), "{e}");
            }
            other => panic!("{bad_ddl}: expected Invalid, got {other:?}"),
        }
    }

    for (from, to) in [
        ("CREATE TABLE t (id int);", "CREATE TABLE t (id serial);"),
        (
            "CREATE TABLE t (id serial);",
            "CREATE TABLE t (id bigserial);",
        ),
        (
            "CREATE TABLE t (id serial);",
            "CREATE TABLE t (id integer NOT NULL);",
        ),
        (
            "CREATE TABLE t (id smallserial);",
            "CREATE TABLE t (id smallint NOT NULL);",
        ),
        (
            "CREATE TABLE t (id bigint NOT NULL);",
            "CREATE TABLE t (id bigserial);",
        ),
    ] {
        match migraft::compute_diff(from, to, false) {
            Err(e @ Error::Unsupported(_)) => {
                assert_eq!(e.exit_code(), 254);
                assert!(e.to_string().contains("public.t.id"), "{e}");
            }
            other => panic!("{from} -> {to}: expected Unsupported, got {other:?}"),
        }
    }

    // Creating a table with serial and comparing unchanged serial columns continue to succeed
    let create = migraft::compute_diff("", "CREATE TABLE t (id serial PRIMARY KEY);", false)
        .expect("create table with serial");
    assert_eq!(create.steps.len(), 1);
    let unchanged = migraft::compute_diff(
        "CREATE TABLE t (id serial PRIMARY KEY);",
        "CREATE TABLE t (id serial PRIMARY KEY, name text);",
        false,
    )
    .expect("unchanged serial column");
    assert_eq!(unchanged.steps.len(), 1);
}

#[test]
fn bpchar_and_char_canonicalization_are_idempotent() {
    let ddl = "CREATE TABLE bp (a bpchar, b char, c char(3), d character, e bpchar(4));";
    let first = schema(ddl);
    let cols: Vec<(&str, &str)> = table(&first, "public", "bp")
        .columns
        .iter()
        .map(|c| (c.name.as_str(), c.data_type.as_str()))
        .collect();
    assert_eq!(
        cols,
        vec![
            ("a", "bpchar"),
            ("b", "character(1)"),
            ("c", "character(3)"),
            ("d", "character(1)"),
            ("e", "character(4)"),
        ]
    );
    let rendered = migraft::output::schema_text(&migraft::plan::creation_ops(&first));
    let second = schema(&rendered);
    assert_eq!(first, second, "{rendered}");
}

#[test]
fn namespace_collisions_and_single_table_checks_exit_254() {
    for invalid in [
        // pg_class collisions within the same schema
        "CREATE SEQUENCE dup; CREATE TABLE dup (id int);",
        "CREATE VIEW dup AS SELECT 1; CREATE TABLE dup (id int);",
        "CREATE TABLE dup (id int); CREATE INDEX dup ON dup (id);",
        "CREATE TABLE a (id int); CREATE SEQUENCE dup; CREATE INDEX dup ON a (id);",
        "CREATE TABLE a (id int, CONSTRAINT a UNIQUE (id));",
        "CREATE TABLE a (id int, CONSTRAINT u UNIQUE (id)); CREATE TABLE b (id int, CONSTRAINT u UNIQUE (id));",
        // pg_type collisions within the same schema
        "CREATE TYPE dup AS ENUM ('a'); CREATE TABLE dup (id int);",
        "CREATE TABLE dup (id int); CREATE TYPE dup AS ENUM ('a');",
        "CREATE TYPE dup AS ENUM ('a'); CREATE VIEW dup AS SELECT 1;",
        "CREATE TYPE dup AS ENUM ('a'); CREATE SEQUENCE dup;",
        // Single-table column existence and PK DROP NOT NULL checks
        "CREATE TABLE t (id int, UNIQUE (nope));",
        "CREATE TABLE t (id int, FOREIGN KEY (nope) REFERENCES other (x));",
        "CREATE TABLE t (id int); CREATE INDEX i ON t (nope);",
        "CREATE TABLE t (id int PRIMARY KEY); ALTER TABLE t ALTER COLUMN id DROP NOT NULL;",
        "CREATE VIEW v AS SELECT 1 AS id; ALTER TABLE IF EXISTS v ADD COLUMN x int;",
    ] {
        match parse_schema(invalid) {
            Err(e @ Error::Invalid(_)) => assert_eq!(e.exit_code(), 254, "{invalid}: {e}"),
            other => panic!("{invalid}: expected Invalid, got {other:?}"),
        }
    }

    // Cross-table unnamed UNIQUE / index default name collision avoidance in pg_class
    let cross = schema(
        "CREATE TABLE a_b (c int UNIQUE);\
         CREATE TABLE a (b int, c int, UNIQUE (b, c));\
         CREATE TABLE t (a int); CREATE UNIQUE INDEX t_a_key ON t (a); ALTER TABLE t ADD UNIQUE (a);",
    );
    constraint(table(&cross, "public", "a_b"), "a_b_c_key");
    constraint(table(&cross, "public", "a"), "a_b_c_key1");
    constraint(table(&cross, "public", "t"), "t_a_key1");
}

#[test]
fn expression_index_default_names_if_exists_function_public_types_and_builtin_triggers() {
    let idx_s = schema(
        "CREATE TABLE t (a text, b text, c int, d int);\
         CREATE INDEX ON t (lower(a), lower(b));\
         CREATE INDEX ON t (coalesce(c, 0));\
         CREATE INDEX ON t (nullif(c, 0));\
         CREATE INDEX ON t (greatest(c, d));\
         CREATE INDEX ON t (least(c, d));\
         CREATE INDEX ON t ((CASE WHEN c > 0 THEN 1 ELSE 0 END));\
         CREATE INDEX ON t ((CASE WHEN a IS NULL THEN b ELSE a END));\
         CREATE INDEX ON t (((c + d)::text));\
         CREATE INDEX ON t ((a::varchar(5)));\
         CREATE INDEX ON t ((ARRAY[a, b]));\
         CREATE INDEX ON t ((ROW(a, b)));",
    );
    let idx_names: Vec<&str> = idx_s.indexes.iter().map(|i| i.name.as_str()).collect();
    for expected in [
        "t_lower_lower1_idx",
        "t_coalesce_idx",
        "t_nullif_idx",
        "t_greatest_idx",
        "t_least_idx",
        "t_case_idx",
        "t_a_idx",
        "t_text_idx",
        "t_a_idx1",
        "t_array_idx",
        "t_row_idx",
    ] {
        assert!(
            idx_names.contains(&expected),
            "{expected} not in {idx_names:?}"
        );
    }

    // ALTER TABLE IF EXISTS and ADD COLUMN IF NOT EXISTS
    let if_exists = schema(
        "ALTER TABLE IF EXISTS missing ADD COLUMN x int;\
         CREATE TABLE t (id int PRIMARY KEY);\
         ALTER TABLE IF EXISTS t ADD COLUMN IF NOT EXISTS id text UNIQUE;\
         ALTER TABLE IF EXISTS t ADD COLUMN IF NOT EXISTS note text;",
    );
    let cols: Vec<(&str, &str)> = table(&if_exists, "public", "t")
        .columns
        .iter()
        .map(|c| (c.name.as_str(), c.data_type.as_str()))
        .collect();
    assert_eq!(cols, [("id", "integer"), ("note", "text")]);
    assert_eq!(table(&if_exists, "public", "t").constraints.len(), 1);

    // Function signature public. qualification normalization
    let f1 = "CREATE TYPE mood AS ENUM ('a'); CREATE FUNCTION f(x mood) RETURNS mood LANGUAGE sql AS 'select x';";
    let f2 = "CREATE TYPE mood AS ENUM ('a'); CREATE FUNCTION f(x public.mood) RETURNS public.mood LANGUAGE sql AS 'select x';";
    assert!(
        migraft::compute_diff(f1, f2, false)
            .unwrap()
            .steps
            .is_empty()
    );

    // Built-in PostgreSQL trigger functions
    let trig = schema(
        "CREATE TABLE docs (title text, body text, tsv tsvector);\
         CREATE TRIGGER docs_tsv BEFORE INSERT OR UPDATE ON docs FOR EACH ROW \
           EXECUTE FUNCTION tsvector_update_trigger(tsv, 'pg_catalog.english', title, body);\
         CREATE TRIGGER docs_col BEFORE INSERT OR UPDATE ON docs FOR EACH ROW \
           EXECUTE FUNCTION tsvector_update_trigger_column(tsv, title, body);\
         CREATE TRIGGER docs_min BEFORE UPDATE ON docs FOR EACH ROW \
           EXECUTE FUNCTION suppress_redundant_updates_trigger();\
         CREATE TRIGGER docs_cat BEFORE UPDATE ON docs FOR EACH ROW \
           EXECUTE FUNCTION pg_catalog.suppress_redundant_updates_trigger();",
    );
    assert_eq!(trig.triggers.len(), 4);
}

#[test]
fn unsupported_ddl_uses_human_readable_sql_names_and_reports_line_numbers() {
    for (sql, expected, forbidden) in [
        (
            "CREATE TABLE t (id int); ALTER TABLE t OWNER TO me;",
            "ALTER TABLE ... OWNER TO",
            "AT_ChangeOwner",
        ),
        (
            "CREATE TABLE t (id int); ALTER TABLE t ENABLE ROW LEVEL SECURITY;",
            "ENABLE ROW LEVEL SECURITY",
            "AT_EnableRowSecurity",
        ),
        (
            "CREATE TABLE t (id int); ALTER TABLE t DROP COLUMN id;",
            "DROP COLUMN",
            "AT_DropColumn",
        ),
        (
            "CREATE TABLE t (id int); ALTER TABLE t ALTER COLUMN id TYPE bigint;",
            "ALTER COLUMN ... TYPE",
            "AT_AlterColumnType",
        ),
        (
            "CREATE TABLE t (id int); CREATE TABLE u (LIKE t);",
            "LIKE",
            "TableLikeClause",
        ),
        (
            "CREATE TABLE t (id int); CREATE SEQUENCE s; ALTER SEQUENCE s OWNED BY t.id;",
            "ALTER SEQUENCE",
            "AlterSeqStmt",
        ),
        (
            "CREATE TABLE t (id int); GRANT SELECT ON t TO public;",
            "GRANT",
            "GrantStmt",
        ),
        (
            "CREATE TABLE t (id int); REVOKE SELECT ON t FROM public;",
            "REVOKE",
            "GrantStmt",
        ),
        (
            "CREATE TABLE t AS SELECT 1 AS id;",
            "CREATE TABLE AS",
            "CreateTableAsStmt",
        ),
        (
            "CREATE MATERIALIZED VIEW m AS SELECT 1 AS id;",
            "CREATE MATERIALIZED VIEW",
            "CreateTableAsStmt",
        ),
        (
            "CREATE COLLATION c (LOCALE = 'C');",
            "CREATE COLLATION",
            "DefineStmt",
        ),
        (
            "CREATE AGGREGATE agg (int) (SFUNC = int4pl, STYPE = int);",
            "CREATE AGGREGATE",
            "DefineStmt",
        ),
        (
            "CREATE TABLE t (id int); CREATE RULE r AS ON INSERT TO t DO NOTHING;",
            "CREATE RULE",
            "RuleStmt",
        ),
        (
            "CREATE TABLE t (a int, b int); CREATE STATISTICS st ON a, b FROM t;",
            "CREATE STATISTICS",
            "CreateStatsStmt",
        ),
        (
            "CREATE TABLE t (id int); TRUNCATE t;",
            "TRUNCATE",
            "TruncateStmt",
        ),
    ] {
        match parse_schema(sql) {
            Err(e @ Error::Unsupported(_)) => {
                let text = e.to_string();
                assert!(
                    text.contains(expected),
                    "{sql}: expected {expected} in {text}"
                );
                assert!(
                    !text.contains(forbidden),
                    "{sql}: leaked internal name {forbidden} in {text}"
                );
                assert_eq!(e.exit_code(), 254);
            }
            other => panic!("{sql}: expected Unsupported, got {other:?}"),
        }
    }

    // Multi-line statement error reports exact 1-based line number
    let multiline =
        "CREATE TABLE a (id int);\n-- comment line\nCREATE SEQUENCE s;\nALTER SEQUENCE s RESTART;";
    match parse_schema(multiline) {
        Err(e @ Error::Unsupported(_)) => {
            assert!(e.to_string().contains("line 4:"), "{e}");
            assert!(e.to_string().contains("ALTER SEQUENCE"), "{e}");
        }
        other => panic!("expected Unsupported on line 4, got {other:?}"),
    }
}
