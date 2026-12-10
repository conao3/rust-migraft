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
        (
            "CREATE TRIGGER t BEFORE INSERT ON x FOR EACH ROW EXECUTE FUNCTION f();",
            "CREATE TRIGGER",
        ),
        (
            "CREATE FUNCTION f() RETURNS int LANGUAGE sql AS 'select 1';",
            "CREATE FUNCTION",
        ),
        ("CREATE POLICY p ON x USING (true);", "CREATE POLICY"),
        ("CREATE VIEW v AS SELECT 1;", "CREATE VIEW"),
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
