use migraft::compute_diff;
use postgres::{Client, Config, NoTls};
use proptest::prelude::*;
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn admin() -> Option<(Config, Client)> {
    let url = std::env::var("MIGRAFT_POSTGRES").ok()?;
    let config = Config::from_str(&url).expect("MIGRAFT_POSTGRES is a libpq connection string");
    let client = config.connect(NoTls).expect("connect to PostgreSQL");
    Some((config, client))
}

struct Database {
    name: String,
    client: Client,
}

fn create_database(config: &Config, admin: &mut Client, label: &str) -> Database {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    let name = format!("migraft_{label}_{}_{n}", std::process::id());
    admin
        .batch_execute(&format!("CREATE DATABASE {name} TEMPLATE template0"))
        .expect("create database");
    let mut c = config.clone();
    c.dbname(&name);
    let client = c.connect(NoTls).expect("connect to the new database");
    Database { name, client }
}

fn drop_database(admin: &mut Client, db: Database) {
    let Database { name, client } = db;
    drop(client);
    admin
        .batch_execute(&format!("DROP DATABASE {name} WITH (FORCE)"))
        .expect("drop database");
}

const USER_SCHEMA: &str = "n.nspname NOT LIKE 'pg\\_%' AND n.nspname <> 'information_schema'";

fn rows(client: &mut Client, sql: &str) -> Vec<String> {
    client
        .query(sql, &[])
        .unwrap_or_else(|e| panic!("{sql}: {e:?}"))
        .iter()
        .map(|r| r.get::<_, String>(0))
        .collect()
}

#[derive(Debug, PartialEq)]
struct Catalog {
    schemas: Vec<String>,
    enums: Vec<String>,
    tables: Vec<String>,
    columns: Vec<String>,
    constraints: Vec<String>,
    indexes: Vec<String>,
    sequences: Vec<String>,
    functions: Vec<String>,
    views: Vec<String>,
    triggers: Vec<String>,
}

fn catalog(client: &mut Client) -> Catalog {
    Catalog {
        schemas: rows(
            client,
            &format!("SELECT n.nspname::text FROM pg_namespace n WHERE {USER_SCHEMA} ORDER BY 1"),
        ),
        enums: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || t.typname || ' = ' || string_agg(e.enumlabel, ',' ORDER BY e.enumsortorder) \
                 FROM pg_type t JOIN pg_enum e ON e.enumtypid = t.oid JOIN pg_namespace n ON n.oid = t.typnamespace \
                 WHERE {USER_SCHEMA} GROUP BY n.nspname, t.typname ORDER BY 1"
            ),
        ),
        tables: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || c.relname FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace \
                 WHERE c.relkind = 'r' AND {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        columns: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || c.relname || '.' || a.attname || ' ' || format_type(a.atttypid, a.atttypmod) \
                 || ' notnull=' || a.attnotnull || ' default=' || coalesce(pg_get_expr(d.adbin, d.adrelid), '-') \
                 || ' generated=' || a.attgenerated::text \
                 FROM pg_attribute a JOIN pg_class c ON c.oid = a.attrelid JOIN pg_namespace n ON n.oid = c.relnamespace \
                 LEFT JOIN pg_attrdef d ON d.adrelid = a.attrelid AND d.adnum = a.attnum \
                 WHERE a.attnum > 0 AND NOT a.attisdropped AND c.relkind = 'r' AND {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        constraints: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || c.relname || '.' || co.conname || ' ' || co.contype::text || ' ' \
                 || pg_get_constraintdef(co.oid) || ' validated=' || co.convalidated \
                 FROM pg_constraint co JOIN pg_class c ON c.oid = co.conrelid JOIN pg_namespace n ON n.oid = c.relnamespace \
                 WHERE {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        indexes: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || i.relname || ' ' || pg_get_indexdef(i.oid) || ' valid=' || x.indisvalid \
                 FROM pg_index x JOIN pg_class i ON i.oid = x.indexrelid JOIN pg_namespace n ON n.oid = i.relnamespace \
                 WHERE {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        sequences: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || c.relname || ' ' || format_type(s.seqtypid, NULL) || ' start=' || s.seqstart \
                 || ' increment=' || s.seqincrement || ' min=' || s.seqmin || ' max=' || s.seqmax \
                 || ' cache=' || s.seqcache || ' cycle=' || s.seqcycle \
                 FROM pg_sequence s JOIN pg_class c ON c.oid = s.seqrelid JOIN pg_namespace n ON n.oid = c.relnamespace \
                 WHERE {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        functions: rows(
            client,
            &format!(
                "SELECT pg_get_functiondef(p.oid) FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace \
                 WHERE p.prokind = 'f' AND {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        views: rows(
            client,
            &format!(
                "SELECT n.nspname || '.' || c.relname || ' ' || pg_get_viewdef(c.oid) \
                 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace \
                 WHERE c.relkind = 'v' AND {USER_SCHEMA} ORDER BY 1"
            ),
        ),
        triggers: rows(
            client,
            &format!(
                "SELECT pg_get_triggerdef(t.oid) FROM pg_trigger t JOIN pg_class c ON c.oid = t.tgrelid \
                 JOIN pg_namespace n ON n.oid = c.relnamespace WHERE NOT t.tgisinternal AND {USER_SCHEMA} ORDER BY 1"
            ),
        ),
    }
}

fn differences(migrated: &Catalog, target: &Catalog) -> String {
    let fields = [
        ("schemas", &migrated.schemas, &target.schemas),
        ("enums", &migrated.enums, &target.enums),
        ("tables", &migrated.tables, &target.tables),
        ("columns", &migrated.columns, &target.columns),
        ("constraints", &migrated.constraints, &target.constraints),
        ("indexes", &migrated.indexes, &target.indexes),
        ("sequences", &migrated.sequences, &target.sequences),
        ("functions", &migrated.functions, &target.functions),
        ("views", &migrated.views, &target.views),
        ("triggers", &migrated.triggers, &target.triggers),
    ];
    let mut out = Vec::new();
    for (name, m, t) in fields {
        for x in m.iter().filter(|x| !t.contains(x)) {
            out.push(format!("{name} only after migration: {x}"));
        }
        for x in t.iter().filter(|x| !m.contains(x)) {
            out.push(format!("{name} only in target: {x}"));
        }
    }
    out.join("\n")
}

fn apply(client: &mut Client, plan: &migraft::Plan) {
    let mut pending: Vec<String> = Vec::new();
    let flush = |client: &mut Client, pending: &mut Vec<String>| {
        if pending.is_empty() {
            return;
        }
        let mut tx = client.transaction().expect("begin");
        for sql in pending.iter() {
            tx.batch_execute(sql)
                .unwrap_or_else(|e| panic!("{sql}\n{e:?}"));
        }
        tx.commit().expect("commit");
        pending.clear();
    };
    for step in &plan.steps {
        if step.transactional {
            pending.extend(step.statements.iter().cloned());
        } else {
            flush(client, &mut pending);
            for sql in &step.statements {
                client
                    .batch_execute(sql)
                    .unwrap_or_else(|e| panic!("{sql}\n{e:?}"));
            }
        }
    }
    flush(client, &mut pending);
}

fn check_pair(from: &str, to: &str) {
    check_pair_seeded(from, to, "", None);
}

/// Like `check_pair`, but runs `seed` after the `from` DDL and checks that `query` returns the same rows
/// before and after the migration.
fn check_pair_seeded(from: &str, to: &str, seed: &str, query: Option<&str>) {
    let Some((config, mut admin)) = admin() else {
        eprintln!("MIGRAFT_POSTGRES is not set; skipping");
        return;
    };
    for online in [false, true] {
        let plan = compute_diff(from, to, online)
            .unwrap_or_else(|e| panic!("{e}\n--- from\n{from}\n--- to\n{to}"));
        let mut before = create_database(&config, &mut admin, "before");
        let mut after = create_database(&config, &mut admin, "after");
        before.client.batch_execute(from).expect("from DDL runs");
        before.client.batch_execute(seed).expect("seed runs");
        after.client.batch_execute(to).expect("to DDL runs");
        let data_before = query.map(|q| rows(&mut before.client, q));
        apply(&mut before.client, &plan);
        let data_after = query.map(|q| rows(&mut before.client, q));
        assert_eq!(
            data_before,
            data_after,
            "online={online}: rows changed\n--- plan\n{}",
            migraft::output::diff_text(&plan)
        );
        let migrated = catalog(&mut before.client);
        let target = catalog(&mut after.client);
        drop_database(&mut admin, before);
        drop_database(&mut admin, after);
        if migrated != target {
            panic!(
                "online={online}\n--- from\n{from}\n--- to\n{to}\n--- plan\n{}\n--- differences\n{}",
                migraft::output::diff_text(&plan),
                differences(&migrated, &target)
            );
        }
        let again = compute_diff(to, to, online).expect("diff of the target with itself");
        assert!(again.steps.is_empty(), "idempotence failed for\n{to}");
    }
}

const SHOP_V1: &str = r#"
CREATE TYPE mood AS ENUM ('sad', 'ok');
CREATE TABLE users (
  id serial PRIMARY KEY,
  email varchar(255) NOT NULL UNIQUE,
  age int CHECK (age > 0),
  mood mood,
  nickname text DEFAULT 'anon'
);
CREATE TABLE posts (
  id bigint PRIMARY KEY,
  user_id int REFERENCES users(id) ON DELETE CASCADE,
  body text NOT NULL
);
CREATE INDEX posts_user_idx ON posts (user_id);
"#;

const SHOP_V2: &str = r#"
CREATE SCHEMA app;
CREATE TYPE mood AS ENUM ('sad', 'ok', 'happy');
CREATE TABLE users (
  id serial PRIMARY KEY,
  email varchar(255) NOT NULL UNIQUE,
  age bigint CHECK (age > 0),
  mood mood DEFAULT 'happy',
  nickname text NOT NULL,
  name text NOT NULL DEFAULT ''
);
CREATE TABLE app.audit (
  id int PRIMARY KEY,
  user_id int,
  at timestamptz NOT NULL DEFAULT now(),
  CONSTRAINT audit_user_fk FOREIGN KEY (user_id) REFERENCES users(id),
  CONSTRAINT audit_id_positive CHECK (id > 0)
);
CREATE UNIQUE INDEX users_lower_email ON users (lower(email)) WHERE age > 18;
CREATE INDEX audit_at_idx ON app.audit USING btree (at DESC NULLS LAST);
"#;

#[test]
fn shop_forward_and_back() {
    check_pair(SHOP_V1, SHOP_V2);
    check_pair(
        SHOP_V2,
        &SHOP_V1.replace("('sad', 'ok')", "('sad', 'ok', 'happy')"),
    );
}

#[test]
fn empty_to_shop_and_back() {
    check_pair("", SHOP_V2);
    check_pair(SHOP_V2, "");
}

#[test]
fn circular_foreign_keys() {
    let to = r#"
CREATE TABLE a (id int PRIMARY KEY, b_id int);
CREATE TABLE b (id int PRIMARY KEY, a_id int REFERENCES a(id));
ALTER TABLE a ADD CONSTRAINT a_b_fk FOREIGN KEY (b_id) REFERENCES b(id) ON UPDATE CASCADE;
"#;
    check_pair("", to);
    check_pair(to, "");
    check_pair(to, "CREATE TABLE a (id int PRIMARY KEY, b_id int);");
}

#[test]
fn enum_values_are_appended() {
    check_pair(
        "CREATE TYPE s AS ENUM ('a'); CREATE TABLE t (id int, v s DEFAULT 'a');",
        "CREATE TYPE s AS ENUM ('a', 'b', 'c'); CREATE TABLE t (id int, v s DEFAULT 'c');",
    );
}

#[test]
fn unused_enum_is_recreated() {
    check_pair(
        "CREATE TYPE s AS ENUM ('a', 'b');",
        "CREATE TYPE s AS ENUM ('b', 'a');",
    );
}

#[test]
fn indexes_partial_unique_expression() {
    let from = r#"
CREATE TABLE t (id int PRIMARY KEY, a text, b int);
CREATE INDEX t_a ON t (a);
CREATE INDEX t_b ON t (b) WHERE b > 0;
"#;
    let to = r#"
CREATE TABLE t (id int PRIMARY KEY, a text, b int);
CREATE UNIQUE INDEX t_a ON t (a);
CREATE INDEX t_b ON t (b) WHERE b > 10;
CREATE INDEX t_lower ON t (lower(a), b DESC);
CREATE INDEX t_hash ON t USING hash (a);
CREATE INDEX ON t (b, a);
"#;
    check_pair(from, to);
    check_pair(to, from);
}

#[test]
fn column_changes() {
    let from = r#"
CREATE TABLE t (
  id int PRIMARY KEY,
  a int DEFAULT 1,
  b text,
  c varchar(10) NOT NULL,
  d numeric(10,2) DEFAULT 0,
  gone int
);
"#;
    let to = r#"
CREATE TABLE t (
  id int PRIMARY KEY,
  a bigint DEFAULT 2,
  b text NOT NULL,
  c varchar(20),
  d integer,
  e boolean NOT NULL DEFAULT false,
  f int[]
);
"#;
    check_pair(from, to);
    check_pair(to, from);
}

#[test]
fn constraints_change() {
    let from = r#"
CREATE TABLE p (id int PRIMARY KEY, code text UNIQUE);
CREATE TABLE c (id int PRIMARY KEY, p_id int REFERENCES p(id), qty int CHECK (qty > 0));
"#;
    let to = r#"
CREATE TABLE p (id int PRIMARY KEY, code text, CONSTRAINT p_code_key UNIQUE (code, id));
CREATE TABLE c (id int PRIMARY KEY, p_id int REFERENCES p(id) ON DELETE SET NULL, qty int CHECK (qty >= 0));
"#;
    check_pair(from, to);
    check_pair(to, from);
}

#[test]
fn column_leaves_enum_that_is_dropped() {
    let from = r#"
CREATE TYPE mood AS ENUM ('a', 'b');
CREATE TABLE t (id int PRIMARY KEY, m mood DEFAULT 'a', n mood NOT NULL);
"#;
    let to = r#"
CREATE TABLE t (id int PRIMARY KEY, m text DEFAULT 'a', n text NOT NULL);
"#;
    check_pair(from, to);
    check_pair(to, from);
    let from = r#"
CREATE SCHEMA app;
CREATE TYPE app.mood AS ENUM ('a', 'b');
CREATE TABLE t (id int PRIMARY KEY, m app.mood);
"#;
    let to = "CREATE TABLE t (id int PRIMARY KEY, m text);";
    check_pair(from, to);
    check_pair(to, from);
}

#[test]
fn key_replaced_under_kept_foreign_key() {
    let from = r#"
CREATE TABLE p (id int, code text, CONSTRAINT p_pkey PRIMARY KEY (id), CONSTRAINT p_code_key UNIQUE (code));
CREATE TABLE c (id int PRIMARY KEY, p_id int REFERENCES p(id), p_code text REFERENCES p(code) ON DELETE CASCADE);
"#;
    let to = r#"
CREATE TABLE p (id int, code text, CONSTRAINT p_id_pk PRIMARY KEY (id), CONSTRAINT p_code_uq UNIQUE (code));
CREATE TABLE c (id int PRIMARY KEY, p_id int REFERENCES p(id), p_code text REFERENCES p(code) ON DELETE CASCADE);
"#;
    check_pair(from, to);
    check_pair(to, from);
    let from = r#"
CREATE TABLE p (code text UNIQUE, n int);
CREATE TABLE c (id int PRIMARY KEY, p_code text REFERENCES p(code));
"#;
    let to = r#"
CREATE TABLE p (code text PRIMARY KEY, n int);
CREATE TABLE c (id int PRIMARY KEY, p_code text REFERENCES p(code));
"#;
    check_pair(from, to);
    check_pair(to, from);
    let from = r#"
CREATE TABLE p (id int PRIMARY KEY, parent int, CONSTRAINT p_parent_fk FOREIGN KEY (parent) REFERENCES p(id));
"#;
    let to = r#"
CREATE TABLE p (id int, parent int, CONSTRAINT p_id_pk PRIMARY KEY (id), CONSTRAINT p_parent_fk FOREIGN KEY (parent) REFERENCES p(id));
"#;
    check_pair(from, to);
    check_pair(to, from);
}

#[test]
fn column_type_change_under_check_and_index() {
    let table = |qty: &str, note: &str| {
        format!(
            r#"
CREATE TABLE p (id int PRIMARY KEY, code text UNIQUE);
CREATE TABLE t (
  id int PRIMARY KEY,
  qty {qty} CHECK (qty > 0),
  note {note},
  p_code text REFERENCES p(code),
  CONSTRAINT t_note_check CHECK (note <> '')
);
CREATE INDEX t_qty_idx ON t (qty) WHERE qty > 0;
CREATE INDEX t_qty_expr ON t ((qty * 2));
CREATE INDEX t_note_idx ON t (lower(note)) WHERE note <> '';
CREATE UNIQUE INDEX t_note_key ON t (note);
"#
        )
    };
    for (from, to) in [
        (("integer", "varchar(20)"), ("bigint", "text")),
        (("numeric(10,2)", "text"), ("integer", "varchar(20)")),
        (("integer", "text"), ("numeric(10,2)", "text")),
    ] {
        let from = table(from.0, from.1);
        let to = table(to.0, to.1);
        check_pair(&from, &to);
        check_pair(&to, &from);
    }
}

#[test]
fn unique_indexes_on_retyped_tables() {
    let referenced = |ty: &str| {
        format!(
            r#"
CREATE TABLE p (id int PRIMARY KEY, code {ty});
CREATE UNIQUE INDEX p_code_uidx ON p (code);
CREATE TABLE c (id int PRIMARY KEY, p_code {ty} REFERENCES p(code));
"#
        )
    };
    let partial = |ty: &str| {
        format!(
            r#"
CREATE TABLE t (id int PRIMARY KEY, qty {ty}, note text);
CREATE UNIQUE INDEX t_note_uq ON t (note) WHERE qty > 0;
CREATE UNIQUE INDEX t_qty_uq ON t ((qty * 2));
"#
        )
    };
    for (from, to) in [("varchar(20)", "text"), ("integer", "bigint")] {
        check_pair(&referenced(from), &referenced(to));
        check_pair(&referenced(to), &referenced(from));
    }
    for (from, to) in [("numeric(10,2)", "integer"), ("integer", "bigint")] {
        check_pair(&partial(from), &partial(to));
        check_pair(&partial(to), &partial(from));
    }
}

#[test]
fn foreign_key_on_unique_index_in_same_migration() {
    let plain = r#"
CREATE TABLE p (id int PRIMARY KEY, code text);
CREATE TABLE c (id int PRIMARY KEY, p_code text);
"#;
    let created = r#"
CREATE TABLE p (id int PRIMARY KEY, code text);
CREATE UNIQUE INDEX p_code_uidx ON p (code);
CREATE TABLE c (id int PRIMARY KEY, p_code text REFERENCES p(code));
"#;
    let replaced = r#"
CREATE TABLE p (id int PRIMARY KEY, code text);
CREATE UNIQUE INDEX p_code_key2 ON p USING btree (code DESC);
CREATE TABLE c (id int PRIMARY KEY, p_code text REFERENCES p(code) ON DELETE CASCADE);
"#;
    for (from, to) in [("", created), (plain, created), (created, replaced)] {
        check_pair(from, to);
        check_pair(to, from);
    }
    let schema = r#"
CREATE SCHEMA app;
CREATE TABLE app.p (id int PRIMARY KEY, a int, b int);
CREATE UNIQUE INDEX p_ab ON app.p (a, b);
CREATE TABLE app.c (id int PRIMARY KEY, a int, b int, CONSTRAINT c_ab_fk FOREIGN KEY (a, b) REFERENCES app.p (a, b));
"#;
    check_pair(
        "CREATE SCHEMA app; CREATE TABLE app.p (id int PRIMARY KEY, a int, b int);",
        schema,
    );
    check_pair(
        schema,
        "CREATE SCHEMA app; CREATE TABLE app.p (id int PRIMARY KEY, a int, b int);",
    );
}

const ENUM_V1: &str = r#"
CREATE SCHEMA app;
CREATE TYPE mood AS ENUM ('sad', 'ok', 'happy', 'gone');
CREATE TYPE app.level AS ENUM ('low', 'high');
CREATE TABLE p (m mood PRIMARY KEY);
CREATE TABLE t (
  id int PRIMARY KEY,
  m mood NOT NULL DEFAULT 'ok',
  n mood,
  ms mood[] DEFAULT '{ok}',
  lv app.level NOT NULL DEFAULT 'low',
  leaving mood DEFAULT 'sad',
  CONSTRAINT t_m_check CHECK (m <> 'sad'),
  CONSTRAINT t_n_fk FOREIGN KEY (n) REFERENCES p (m)
);
CREATE TABLE app.u (id int PRIMARY KEY, lv app.level);
CREATE INDEX t_happy ON t (id) WHERE m = 'happy';
CREATE INDEX t_m ON t (m);
CREATE UNIQUE INDEX t_id_m ON t (id, m);
"#;

const ENUM_V2: &str = r#"
CREATE SCHEMA app;
CREATE TYPE mood AS ENUM ('happy', 'ok', 'sad');
CREATE TYPE app.level AS ENUM ('high', 'low');
CREATE TABLE p (m mood PRIMARY KEY);
CREATE TABLE t (
  id int PRIMARY KEY,
  m mood NOT NULL DEFAULT 'happy',
  n mood,
  ms mood[] DEFAULT '{ok}',
  lv app.level NOT NULL DEFAULT 'low',
  leaving text DEFAULT 'sad',
  CONSTRAINT t_m_check CHECK (m <> 'sad'),
  CONSTRAINT t_n_fk FOREIGN KEY (n) REFERENCES p (m)
);
CREATE TABLE app.u (id int PRIMARY KEY, lv app.level);
CREATE INDEX t_happy ON t (id) WHERE m = 'happy';
CREATE INDEX t_m ON t (m);
CREATE UNIQUE INDEX t_id_m ON t (id, m);
"#;

const ENUM_ROWS: &str = r#"
INSERT INTO p VALUES ('ok'), ('happy');
INSERT INTO t VALUES (1, 'ok', 'ok', '{ok,happy}', 'high', 'gone'), (2, 'happy', 'happy', NULL, 'low', 'sad');
INSERT INTO t (id, n) VALUES (3, NULL);
INSERT INTO app.u VALUES (1, 'high'), (2, NULL);
"#;

const ENUM_QUERY: &str = "SELECT string_agg(concat_ws(':', id, m, n, ms, lv, leaving), ',' ORDER BY id) FROM t \
     UNION ALL SELECT string_agg(concat_ws(':', id, lv), ',' ORDER BY id) FROM app.u";

#[test]
fn enum_labels_removed_or_reordered_with_rows() {
    check_pair_seeded(ENUM_V1, ENUM_V2, ENUM_ROWS, Some(ENUM_QUERY));
    check_pair_seeded(ENUM_V2, ENUM_V1, ENUM_ROWS, Some(ENUM_QUERY));
    let unused = "CREATE TYPE s AS ENUM ('a', 'b', 'c'); CREATE TABLE t (id int PRIMARY KEY);";
    check_pair(
        unused,
        "CREATE TYPE s AS ENUM ('c', 'a'); CREATE TABLE t (id int PRIMARY KEY);",
    );
    let typed = |labels: &str, ty: &str| {
        format!(
            "CREATE TYPE s AS ENUM ({labels}); CREATE TABLE t (id int PRIMARY KEY, v {ty} NOT NULL DEFAULT 'a');"
        )
    };
    check_pair_seeded(
        &typed("'a', 'b', 'c'", "s"),
        &typed("'c', 'a'", "s"),
        "INSERT INTO t VALUES (1, 'a'), (2, 'c'), (3, DEFAULT);",
        Some("SELECT string_agg(id || '=' || v, ',' ORDER BY id) FROM t"),
    );
    check_pair_seeded(
        &typed("'a', 'b', 'c'", "s"),
        &typed("'c', 'a'", "text"),
        "INSERT INTO t VALUES (1, 'a'), (2, 'b');",
        Some("SELECT string_agg(id || '=' || v, ',' ORDER BY id) FROM t"),
    );
}

const SEQ_V1: &str = r#"
CREATE SEQUENCE ticket START 10;
CREATE SEQUENCE retired;
CREATE TABLE t (id bigint PRIMARY KEY DEFAULT nextval('ticket'), old bigint DEFAULT nextval('retired'));
"#;

const SEQ_V2: &str = r#"
CREATE SCHEMA s;
CREATE SEQUENCE ticket AS integer INCREMENT 5 START 10 CACHE 2 CYCLE;
CREATE SEQUENCE s.fresh INCREMENT -1;
CREATE TABLE t (id bigint PRIMARY KEY DEFAULT nextval('ticket'), down bigint DEFAULT nextval('s.fresh'));
"#;

#[test]
fn sequences_are_created_altered_and_dropped() {
    check_pair(SEQ_V1, SEQ_V2);
    check_pair(SEQ_V2, SEQ_V1);
    check_pair("", SEQ_V2);
    check_pair(SEQ_V2, "");
}

const CODE_V1: &str = r#"
CREATE TABLE t (id integer PRIMARY KEY, n integer NOT NULL, note text);
CREATE FUNCTION double_it(x integer) RETURNS integer LANGUAGE sql IMMUTABLE RETURN x * 2;
CREATE INDEX t_double ON t ((double_it(n)));
CREATE FUNCTION positive(x integer) RETURNS boolean LANGUAGE sql IMMUTABLE AS $$ select x >= 0 $$;
ALTER TABLE t ADD CONSTRAINT t_n_positive CHECK (positive(n));
CREATE FUNCTION touch() RETURNS trigger LANGUAGE plpgsql AS $$ begin new.note := 'v1'; return new; end $$;
CREATE TRIGGER t_touch BEFORE INSERT ON t FOR EACH ROW EXECUTE FUNCTION touch();
CREATE FUNCTION total() RETURNS bigint LANGUAGE sql BEGIN ATOMIC SELECT sum(n) FROM t; END;
CREATE FUNCTION rows_over(m integer) RETURNS SETOF t LANGUAGE sql STABLE AS $$ select * from t where n > m $$;
CREATE VIEW big AS SELECT id, n FROM t WHERE n > 10;
CREATE VIEW bigger AS SELECT id FROM big WHERE n > 100;
CREATE FUNCTION old_helper() RETURNS integer LANGUAGE sql AS 'select 1';
"#;

const CODE_V2: &str = r#"
CREATE TABLE t (id integer PRIMARY KEY, n integer NOT NULL, label text);
CREATE FUNCTION double_it(x integer) RETURNS integer LANGUAGE sql IMMUTABLE RETURN x * 2;
CREATE INDEX t_double ON t ((double_it(n)));
CREATE FUNCTION positive(x integer) RETURNS boolean LANGUAGE sql IMMUTABLE AS $$ select x > 0 $$;
ALTER TABLE t ADD CONSTRAINT t_n_positive CHECK (positive(n));
CREATE FUNCTION touch() RETURNS trigger LANGUAGE plpgsql AS $$ begin new.label := 'v2'; return new; end $$;
CREATE TRIGGER t_touch BEFORE INSERT OR UPDATE ON t FOR EACH ROW EXECUTE FUNCTION touch();
CREATE FUNCTION total() RETURNS numeric LANGUAGE sql BEGIN ATOMIC SELECT sum(n) FROM t; END;
CREATE FUNCTION rows_over(m integer) RETURNS SETOF t LANGUAGE sql STABLE AS $$ select * from t where n >= m $$;
CREATE VIEW big AS SELECT id, n, label FROM t WHERE n > 10;
CREATE VIEW bigger AS SELECT id, label FROM big WHERE n > 100;
CREATE VIEW totals AS SELECT total() AS total;
CREATE FUNCTION new_helper(a text, b text DEFAULT 'x') RETURNS text LANGUAGE sql AS 'select a || b';
"#;

#[test]
fn functions_views_and_triggers() {
    check_pair_seeded(
        CODE_V1,
        CODE_V2,
        "INSERT INTO t (id, n) VALUES (1, 5), (2, 50), (3, 500);",
        Some("SELECT string_agg(id || ':' || n, ',' ORDER BY id) FROM t"),
    );
    check_pair(CODE_V2, CODE_V1);
    check_pair("", CODE_V2);
    check_pair(CODE_V2, "");
    check_pair("", CODE_V1);
    check_pair(CODE_V1, "");
}

const VIEW_ENUM_V1: &str = r#"
CREATE TYPE mood AS ENUM ('a', 'b', 'c');
CREATE TABLE t (id integer PRIMARY KEY, m mood NOT NULL DEFAULT 'a');
CREATE VIEW moods AS SELECT id, m FROM t WHERE m <> 'b';
CREATE FUNCTION stamp() RETURNS trigger LANGUAGE plpgsql AS $$ begin return new; end $$;
CREATE TRIGGER t_stamp AFTER UPDATE OF m ON t FOR EACH ROW EXECUTE FUNCTION stamp();
"#;

const VIEW_ENUM_V2: &str = r#"
CREATE TYPE mood AS ENUM ('c', 'a');
CREATE TABLE t (id integer PRIMARY KEY, m mood NOT NULL DEFAULT 'a');
CREATE VIEW moods AS SELECT id, m FROM t WHERE m <> 'c';
CREATE FUNCTION stamp() RETURNS trigger LANGUAGE plpgsql AS $$ begin return new; end $$;
CREATE TRIGGER t_stamp AFTER UPDATE OF m ON t FOR EACH ROW EXECUTE FUNCTION stamp();
"#;

#[test]
fn views_and_triggers_around_a_recreated_enum() {
    check_pair_seeded(
        VIEW_ENUM_V1,
        VIEW_ENUM_V2,
        "INSERT INTO t VALUES (1, 'a'), (2, 'c');",
        Some("SELECT string_agg(id || ':' || m, ',' ORDER BY id) FROM t"),
    );
    check_pair(VIEW_ENUM_V2, VIEW_ENUM_V1);
}

#[test]
fn quoted_identifiers() {
    check_pair(
        "",
        r#"CREATE SCHEMA "Sales"; CREATE TABLE "Sales"."Order" ("Id" int PRIMARY KEY, "select" text, "user" int); CREATE INDEX "Order_select" ON "Sales"."Order" ("select");"#,
    );
}

#[test]
fn unnamed_expression_index_is_dropped() {
    check_pair(
        "CREATE TABLE u (email text); CREATE INDEX ON u (lower(email));",
        "CREATE TABLE u (email text);",
    );
}

#[test]
fn interval_field_types_migrate() {
    check_pair(
        "CREATE TABLE t (a interval YEAR, b interval DAY TO SECOND(3), c interval(2));",
        "CREATE TABLE t (a interval MONTH, b interval HOUR TO MINUTE, c interval);",
    );
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

#[derive(Clone, Debug)]
struct TableSpec {
    present: bool,
    named_pk: bool,
    name_col: Option<(bool, bool)>,
    qty: Option<(usize, bool, usize)>,
    status: Option<bool>,
    ref_to: Option<(usize, usize)>,
    note: Option<usize>,
    check_qty: bool,
    unique_name: bool,
    index_name: Option<bool>,
    index_partial: bool,
    index_expr: bool,
}

#[derive(Clone, Debug)]
struct Version {
    app: bool,
    mood: Option<usize>,
    mood_reversed: bool,
    tables: Vec<TableSpec>,
}

const TABLES: [(&str, &str); 4] = [
    ("public", "t1"),
    ("public", "t2"),
    ("public", "t3"),
    ("app", "t4"),
];
const QTY_TYPES: [&str; 3] = ["integer", "bigint", "numeric(10,2)"];
const NOTE_TYPES: [&str; 2] = ["text", "varchar(20)"];
const ACTIONS: [&str; 3] = ["NO ACTION", "CASCADE", "SET NULL"];
const MOOD: [&str; 4] = ["a", "b", "c", "d"];

fn random_table(r: &mut Rng) -> TableSpec {
    TableSpec {
        present: r.chance(70),
        named_pk: r.chance(50),
        name_col: r.chance(70).then(|| (r.chance(50), r.chance(30))),
        qty: r
            .chance(60)
            .then(|| (r.below(3) as usize, r.chance(40), r.below(3) as usize)),
        status: r.chance(50).then(|| r.chance(50)),
        ref_to: r
            .chance(50)
            .then(|| (r.below(4) as usize, r.below(3) as usize)),
        note: r.chance(50).then(|| r.below(2) as usize),
        check_qty: r.chance(50),
        unique_name: r.chance(40),
        index_name: r.chance(50).then(|| r.chance(40)),
        index_partial: r.chance(40),
        index_expr: r.chance(40),
    }
}

fn mix<T: Clone>(r: &mut Rng, old: &T, new: T) -> T {
    if r.chance(60) { old.clone() } else { new }
}

fn random_version(r: &mut Rng) -> Version {
    Version {
        app: r.chance(50),
        mood: r.chance(70).then(|| 1 + r.below(3) as usize),
        mood_reversed: r.chance(30),
        tables: (0..4).map(|_| random_table(r)).collect(),
    }
}

fn mutate(r: &mut Rng, v: &Version) -> Version {
    let fresh = random_version(r);
    let mood = match (v.mood, fresh.mood) {
        (Some(a), Some(b)) => Some(a.max(b) + usize::from(r.chance(50) && a.max(b) < 4)),
        (a, b) => mix(r, &a, b),
    };
    Version {
        app: mix(r, &v.app, fresh.app),
        mood,
        mood_reversed: mix(r, &v.mood_reversed, fresh.mood_reversed),
        tables: v
            .tables
            .iter()
            .zip(fresh.tables)
            .map(|(old, new)| TableSpec {
                present: mix(r, &old.present, new.present),
                named_pk: mix(r, &old.named_pk, new.named_pk),
                name_col: mix(r, &old.name_col, new.name_col),
                qty: mix(r, &old.qty, new.qty),
                status: mix(r, &old.status, new.status),
                ref_to: mix(r, &old.ref_to, new.ref_to),
                note: mix(r, &old.note, new.note),
                check_qty: mix(r, &old.check_qty, new.check_qty),
                unique_name: mix(r, &old.unique_name, new.unique_name),
                index_name: mix(r, &old.index_name, new.index_name),
                index_partial: mix(r, &old.index_partial, new.index_partial),
                index_expr: mix(r, &old.index_expr, new.index_expr),
            })
            .collect(),
    }
}

fn table_present(v: &Version, i: usize) -> bool {
    v.tables[i].present && (TABLES[i].0 != "app" || v.app)
}

fn render(v: &Version) -> String {
    let mut out = Vec::new();
    if v.app {
        out.push("CREATE SCHEMA app;".to_string());
    }
    if let Some(n) = v.mood {
        let mut labels = MOOD[..n].to_vec();
        if v.mood_reversed {
            labels.reverse();
        }
        out.push(format!(
            "CREATE TYPE mood AS ENUM ({});",
            labels
                .iter()
                .map(|m| format!("'{m}'"))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let mut after = Vec::new();
    for (i, t) in v.tables.iter().enumerate() {
        if !table_present(v, i) {
            continue;
        }
        let (schema, name) = TABLES[i];
        let q = format!("{schema}.{name}");
        let mut cols = vec![if t.named_pk {
            "id integer".to_string()
        } else {
            "id integer PRIMARY KEY".to_string()
        }];
        if let Some((not_null, default)) = t.name_col {
            cols.push(format!(
                "name text{}{}",
                if not_null { " NOT NULL" } else { "" },
                if default { " DEFAULT 'x'" } else { "" }
            ));
        }
        if let Some((ty, not_null, default)) = t.qty {
            cols.push(format!(
                "qty {}{}{}",
                QTY_TYPES[ty],
                if not_null { " NOT NULL" } else { "" },
                match default {
                    1 => " DEFAULT 0",
                    2 => " DEFAULT 1",
                    _ => "",
                }
            ));
        }
        if let Some(default) = t.status {
            cols.push(format!(
                "status {}{}",
                if v.mood.is_some() { "mood" } else { "text" },
                if default { " DEFAULT 'a'" } else { "" }
            ));
        }
        if let Some(ty) = t.note {
            cols.push(format!("note {}", NOTE_TYPES[ty]));
        }
        if let Some((target, action)) = t.ref_to
            && table_present(v, target)
        {
            cols.push("ref_id integer".to_string());
            let (ts, tn) = TABLES[target];
            after.push(format!(
                "ALTER TABLE ONLY {q} ADD CONSTRAINT {name}_ref_id_fkey FOREIGN KEY (ref_id) REFERENCES {ts}.{tn}(id) ON DELETE {};",
                ACTIONS[action]
            ));
        }
        if t.named_pk {
            cols.push(format!("CONSTRAINT {name}_id_pk PRIMARY KEY (id)"));
        }
        if t.check_qty && t.qty.is_some() {
            cols.push("CHECK (qty > 0)".to_string());
        }
        if t.unique_name && t.name_col.is_some() {
            cols.push("UNIQUE (name)".to_string());
        }
        out.push(format!("CREATE TABLE {q} (\n  {}\n);", cols.join(",\n  ")));
        if let Some(unique) = t.index_name
            && t.name_col.is_some()
        {
            after.push(format!(
                "CREATE {}INDEX {name}_name_idx ON {q} (name);",
                if unique { "UNIQUE " } else { "" }
            ));
        }
        if t.index_partial && t.qty.is_some() {
            after.push(format!(
                "CREATE INDEX {name}_qty_idx ON {q} (qty) WHERE qty > 0;"
            ));
        }
        if t.index_expr && t.name_col.is_some() {
            after.push(format!(
                "CREATE INDEX {name}_lower_idx ON {q} (lower(name));"
            ));
        }
    }
    out.extend(after);
    out.join("\n")
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 32, failure_persistence: None, ..ProptestConfig::default() })]
    #[test]
    fn random_schema_pairs_migrate_exactly(seed in any::<u64>()) {
        let mut r = Rng(seed);
        let v1 = random_version(&mut r);
        let v2 = mutate(&mut r, &v1);
        check_pair(&render(&v1), &render(&v2));
    }
}

#[test]
fn star_view_over_a_widened_table() {
    let narrow = "CREATE TABLE t (id int); CREATE VIEW v AS SELECT * FROM t;";
    let wide = "CREATE TABLE t (id int, n int); CREATE VIEW v AS SELECT * FROM t;";
    check_pair(narrow, wide);
    check_pair(wide, narrow);
}

#[test]
fn atomic_function_over_a_changed_column() {
    let base = "CREATE TABLE t (id int, n int); \
        CREATE FUNCTION total() RETURNS bigint LANGUAGE sql BEGIN ATOMIC SELECT sum(n) FROM t; END;";
    let retyped = "CREATE TABLE t (id int, n bigint); \
        CREATE FUNCTION total() RETURNS bigint LANGUAGE sql BEGIN ATOMIC SELECT sum(n) FROM t; END;";
    let dropped = "CREATE TABLE t (id int); \
        CREATE FUNCTION total() RETURNS bigint LANGUAGE sql BEGIN ATOMIC SELECT count(id) FROM t; END;";
    check_pair(base, retyped);
    check_pair(retyped, base);
    check_pair(base, dropped);
    check_pair(dropped, base);
}

const GEN_EXPR_V1: &str = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  price integer NOT NULL,
  qty integer NOT NULL,
  total integer GENERATED ALWAYS AS (price * qty) STORED NOT NULL,
  label text GENERATED ALWAYS AS ('#' || id) STORED UNIQUE,
  frozen integer GENERATED ALWAYS AS (price + 1) STORED
);
CREATE INDEX t_total ON t (total);
ALTER TABLE t ADD CONSTRAINT t_total_check CHECK (total >= 0);
CREATE TABLE r (id integer PRIMARY KEY, label text REFERENCES t (label));
CREATE VIEW totals AS SELECT id, total, label FROM t;
"#;

const GEN_EXPR_V2: &str = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  price integer NOT NULL,
  qty integer NOT NULL,
  total integer GENERATED ALWAYS AS (price * qty + 1) STORED NOT NULL,
  label text GENERATED ALWAYS AS ('#' || id) STORED UNIQUE,
  frozen integer
);
CREATE INDEX t_total ON t (total);
ALTER TABLE t ADD CONSTRAINT t_total_check CHECK (total >= 0);
CREATE TABLE r (id integer PRIMARY KEY, label text REFERENCES t (label));
CREATE VIEW totals AS SELECT id, total, label FROM t;
"#;

const GEN_EXPR_V3: &str = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  price integer NOT NULL,
  qty integer GENERATED ALWAYS AS (price * 2) STORED,
  total integer GENERATED ALWAYS AS (price * 2 + 1) STORED NOT NULL,
  label text GENERATED ALWAYS AS ('#' || id) STORED UNIQUE,
  frozen integer
);
CREATE INDEX t_total ON t (total);
ALTER TABLE t ADD CONSTRAINT t_total_check CHECK (total >= 0);
CREATE TABLE r (id integer PRIMARY KEY, label text REFERENCES t (label));
CREATE VIEW totals AS SELECT id, total, label FROM t;
"#;

const GEN_ROWS: &str =
    "INSERT INTO t (id, price, qty) VALUES (1, 2, 3), (2, 5, 5); INSERT INTO r VALUES (1, '#1');";

#[test]
fn generated_expressions_change_in_place() {
    check_pair_seeded(
        GEN_EXPR_V1,
        GEN_EXPR_V2,
        GEN_ROWS,
        Some(
            "SELECT string_agg(concat_ws(':', id, price, qty, label, frozen), ',' ORDER BY id) FROM t",
        ),
    );
    check_pair(GEN_EXPR_V2, GEN_EXPR_V1);
}

#[test]
fn plain_columns_become_generated() {
    check_pair_seeded(
        GEN_EXPR_V2,
        GEN_EXPR_V3,
        "INSERT INTO t (id, price, qty, frozen) VALUES (1, 2, 3, 4), (2, 5, 5, 6); INSERT INTO r VALUES (1, '#1');",
        Some("SELECT string_agg(concat_ws(':', id, price, label, frozen), ',' ORDER BY id) FROM t"),
    );
    check_pair(GEN_EXPR_V3, GEN_EXPR_V2);
    check_pair("", GEN_EXPR_V3);
    check_pair(GEN_EXPR_V3, "");
}

const GEN_BASE_V1: &str = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  a integer NOT NULL,
  b integer NOT NULL,
  legacy integer NOT NULL DEFAULT 0,
  g bigint GENERATED ALWAYS AS (a + legacy) STORED,
  h integer GENERATED ALWAYS AS (b * 2) STORED,
  k bigint GENERATED ALWAYS AS (a + b) STORED
);
CREATE INDEX t_h ON t (h);
"#;

const GEN_BASE_V2: &str = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  a bigint NOT NULL,
  b integer NOT NULL,
  g bigint GENERATED ALWAYS AS (a + b) STORED,
  h integer GENERATED ALWAYS AS (b * 2) STORED,
  k bigint
);
CREATE INDEX t_h ON t (h);
"#;

#[test]
fn generated_columns_over_dropped_and_retyped_base_columns() {
    check_pair_seeded(
        GEN_BASE_V1,
        GEN_BASE_V2,
        "INSERT INTO t (id, a, b) VALUES (1, 2, 3), (2, 10, 20);",
        Some("SELECT string_agg(concat_ws(':', id, a, b, k), ',' ORDER BY id) FROM t"),
    );
    check_pair(GEN_BASE_V2, GEN_BASE_V1);
}

const GEN_ENUM_V1: &str = r#"
CREATE TYPE mood AS ENUM ('a', 'b', 'c');
CREATE TABLE t (
  id integer PRIMARY KEY,
  m mood NOT NULL,
  n integer NOT NULL,
  g integer GENERATED ALWAYS AS (n * 10) STORED,
  is_a boolean GENERATED ALWAYS AS (m = 'a') STORED
);
CREATE VIEW gs AS SELECT id, g, is_a FROM t;
"#;

const GEN_ENUM_V2: &str = r#"
CREATE TYPE mood AS ENUM ('c', 'a');
CREATE TABLE t (
  id integer PRIMARY KEY,
  m mood NOT NULL,
  n integer NOT NULL,
  g integer GENERATED ALWAYS AS (n * 10) STORED,
  is_a boolean GENERATED ALWAYS AS (m = 'a') STORED
);
CREATE VIEW gs AS SELECT id, g, is_a FROM t;
"#;

#[test]
fn generated_columns_on_a_recreated_enum_table() {
    check_pair_seeded(
        GEN_ENUM_V1,
        GEN_ENUM_V2,
        "INSERT INTO t (id, m, n) VALUES (1, 'a', 1), (2, 'c', 2);",
        Some("SELECT string_agg(concat_ws(':', id, m, n, g, is_a), ',' ORDER BY id) FROM t"),
    );
    check_pair(GEN_ENUM_V2, GEN_ENUM_V1);
}

#[test]
fn migration_temporary_names_avoid_existing_objects() {
    let from = "
        CREATE TYPE state AS ENUM ('ready', 'paused');
        CREATE TYPE state_migraft_old AS ENUM ('untouched');
        CREATE TABLE state_migraft_old1 (id integer);
        CREATE TABLE t (
            id integer PRIMARY KEY,
            v state,
            CONSTRAINT t_v_migraft_not_null CHECK (id > 0),
            CONSTRAINT t_v_migraft_not_null1 CHECK (v IS DISTINCT FROM 'paused')
        );
    ";
    let to = from
        .replace("'ready', 'paused'", "'ready', 'paused', 'finished'")
        .replace("v state,", "v state NOT NULL,");
    check_pair_seeded(
        from,
        &to,
        "INSERT INTO t VALUES (1, 'ready')",
        Some("SELECT id::text || ':' || v::text FROM t"),
    );
    let reordered = to.replace("'ready', 'paused', 'finished'", "'paused', 'ready'");
    check_pair_seeded(
        &to,
        &reordered,
        "INSERT INTO t VALUES (1, 'ready')",
        Some("SELECT id::text || ':' || v::text FROM t"),
    );
}

#[test]
fn executable_text_keeps_multiline_hazard_names_inside_comments() {
    let Some((config, mut admin)) = admin() else {
        eprintln!("MIGRAFT_POSTGRES is not set; skipping");
        return;
    };
    let mut db = create_database(&config, &mut admin, "text_output");
    let from = "CREATE TABLE \"first\r\nsecond\" (id integer);";
    db.client.batch_execute(from).expect("create quoted table");
    let plan = compute_diff(from, "", false).expect("plan quoted table drop");
    let sql = migraft::output::diff_text(&plan);
    assert!(sql.starts_with("-- [DropTable] public.first\\r\\nsecond:"));
    db.client.batch_execute(&sql).expect("execute text output");
    assert!(catalog(&mut db.client).tables.is_empty());
    drop_database(&mut admin, db);
}

#[test]
fn cli_policy_allows_online_index_sql_to_run() {
    let Some((config, mut admin)) = admin() else {
        eprintln!("MIGRAFT_POSTGRES is not set; skipping");
        return;
    };
    let from = "CREATE TABLE users (id integer);";
    let to = "CREATE TABLE users (id integer); CREATE INDEX users_id_idx ON users (id);";
    let run = |extra: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_migraft"))
            .args([
                "migration",
                "compute-diff",
                "--from",
                from,
                "--to",
                to,
                "--fail-on-destructive",
                "--max-lock-level",
                "share-update-exclusive",
                "--output",
                "text",
            ])
            .args(extra)
            .output()
            .expect("run migraft")
    };
    let blocked = run(&[]);
    assert_eq!(blocked.status.code(), Some(254));
    assert!(blocked.stdout.is_empty());

    let online = run(&["--online"]);
    assert!(
        online.status.success(),
        "{}",
        String::from_utf8_lossy(&online.stderr)
    );
    let sql = String::from_utf8(online.stdout).unwrap();
    assert!(sql.contains("CREATE INDEX CONCURRENTLY"));
    let mut db = create_database(&config, &mut admin, "checked_index");
    db.client.batch_execute(from).expect("create table");
    db.client
        .batch_execute(&sql)
        .expect("apply allowed index SQL");
    assert_eq!(
        catalog(&mut db.client).indexes,
        [
            "public.users_id_idx CREATE INDEX users_id_idx ON public.users USING btree (id) valid=true"
        ],
    );
    drop_database(&mut admin, db);
}

#[test]
fn default_b_expr_parentheses_migrate_in_postgres() {
    let from = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  c_not boolean,
  c_and boolean DEFAULT (1 > 0 OR 2 < 1),
  c_in boolean,
  c_between boolean,
  c_like boolean,
  c_isnull boolean
);
"#;
    let to = r#"
CREATE TABLE t (
  id integer PRIMARY KEY,
  c_not boolean NOT NULL DEFAULT (NOT false),
  c_and boolean NOT NULL DEFAULT (1 > 0 AND 2 > 1),
  c_in boolean NOT NULL DEFAULT ('a' IN ('a', 'b')),
  c_between boolean NOT NULL DEFAULT (1 BETWEEN 0 AND 2),
  c_like boolean NOT NULL DEFAULT ('abc' LIKE 'a%'),
  c_isnull boolean NOT NULL DEFAULT (NULL IS NULL)
);
"#;
    check_pair("", to);
    check_pair_seeded(
        from,
        to,
        "INSERT INTO t VALUES (1, true, true, true, true, true, true);",
        Some("SELECT concat_ws(':', id, c_not, c_and, c_in, c_between, c_like, c_isnull) FROM t"),
    );
    check_pair(to, from);
}

#[test]
fn return_functions_subquery_views_and_cte_shadowing_migrate_in_postgres() {
    let from = r#"
CREATE TABLE t (id integer PRIMARY KEY, x integer NOT NULL);
CREATE FUNCTION ret_sum() RETURNS bigint LANGUAGE sql RETURN (SELECT sum(x) FROM t);
CREATE VIEW summary AS SELECT id, x FROM t;
"#;
    let to = r#"
CREATE TABLE t (id integer PRIMARY KEY);
CREATE FUNCTION ret_sum() RETURNS bigint LANGUAGE sql RETURN (SELECT count(*) FROM t);
CREATE FUNCTION fn_cte() RETURNS bigint LANGUAGE sql
  BEGIN ATOMIC WITH summary AS (SELECT id FROM t) SELECT count(*) FROM summary; END;
CREATE VIEW zz_base AS SELECT id FROM t;
CREATE VIEW aa_lim AS SELECT id FROM t LIMIT (SELECT count(*) FROM zz_base);
CREATE VIEW aa_arr AS SELECT (ARRAY(SELECT id FROM zz_base ORDER BY id))[1] AS first_id;
CREATE VIEW summary AS WITH summary AS (SELECT id FROM t) SELECT id FROM summary;
CREATE RECURSIVE VIEW seq_nums (n) AS VALUES (1) UNION ALL SELECT n + 1 FROM seq_nums WHERE n < 4;
"#;
    check_pair("", to);
    check_pair_seeded(
        from,
        to,
        "INSERT INTO t VALUES (1, 10), (2, 20);",
        Some("SELECT string_agg(id::text, ',' ORDER BY id) FROM t"),
    );
    check_pair(to, from);
}

#[test]
fn bpchar_unnamed_expression_indexes_cross_table_unique_and_builtin_triggers_match_postgres() {
    let from = r#"
CREATE TABLE bp (a bpchar, b char, c char(3), d character);
CREATE TABLE a_b (c integer UNIQUE);
CREATE TABLE a (b integer, c integer, UNIQUE (b, c));
CREATE TABLE idx_t (a text, b text, c integer, d integer, tsv tsvector);
CREATE UNIQUE INDEX idx_t_a_key ON idx_t (a);
ALTER TABLE idx_t ADD UNIQUE (a);
CREATE INDEX ON idx_t (lower(a), lower(b));
CREATE INDEX ON idx_t (coalesce(c, 0));
CREATE INDEX ON idx_t (nullif(c, 0));
CREATE INDEX ON idx_t (greatest(c, d));
CREATE INDEX ON idx_t ((CASE WHEN c > 0 THEN 1 ELSE 0 END));
CREATE INDEX ON idx_t ((CASE WHEN a IS NULL THEN b ELSE a END));
CREATE INDEX ON idx_t (((c + d)::text));
CREATE INDEX ON idx_t ((a::varchar(5)));
CREATE INDEX ON idx_t ((ARRAY[a, b]));
CREATE TRIGGER trg_tsv BEFORE INSERT OR UPDATE ON idx_t FOR EACH ROW
  EXECUTE FUNCTION tsvector_update_trigger(tsv, 'pg_catalog.english', a, b);
CREATE TRIGGER trg_min BEFORE UPDATE ON idx_t FOR EACH ROW
  EXECUTE FUNCTION suppress_redundant_updates_trigger();
"#;
    let to = r#"
CREATE TABLE bp (a bpchar, b char(3));
CREATE TABLE a_b (c integer);
CREATE TABLE a (b integer, c integer);
CREATE TABLE idx_t (a text, b text, c integer, d integer, tsv tsvector);
"#;
    check_pair("", from);
    check_pair(from, to);
    check_pair(to, from);
}
