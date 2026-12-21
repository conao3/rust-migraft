use std::ffi::OsString;
use std::io::Write;

struct Outcome {
    code: u8,
    stdout: String,
    stderr: String,
}

fn run_with(args: &[&str], stdin: &str) -> Outcome {
    let mut argv: Vec<OsString> = vec!["migraft".into()];
    argv.extend(args.iter().map(OsString::from));
    let mut input = stdin.as_bytes();
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = migraft::cli::run(argv, &mut input, &mut stdout, &mut stderr);
    Outcome {
        code,
        stdout: String::from_utf8(stdout).unwrap(),
        stderr: String::from_utf8(stderr).unwrap(),
    }
}

fn run(args: &[&str]) -> Outcome {
    run_with(args, "")
}

const FROM: &str = "CREATE TABLE users (id int PRIMARY KEY);";
const TO: &str = "CREATE TABLE users (id int PRIMARY KEY, email text NOT NULL DEFAULT '');\
                  CREATE INDEX users_email_idx ON users (email);";

fn json(text: &str) -> serde_json::Value {
    serde_json::from_str(text).unwrap()
}

#[test]
fn help_at_every_level() {
    for args in [
        vec!["--help"],
        vec!["help"],
        vec!["migration", "--help"],
        vec!["migration", "help"],
        vec!["migration", "compute-diff", "--help"],
        vec!["migration", "compute-diff", "help"],
        vec!["migration", "inspect-schema", "help"],
    ] {
        let out = run(&args);
        assert_eq!(out.code, 0, "{args:?}: {}", out.stderr);
        assert!(out.stdout.contains("Usage:"), "{args:?}");
    }
    assert!(
        run(&["migration", "compute-diff", "help"])
            .stdout
            .contains("--online")
    );
}

#[test]
fn version_is_printed() {
    let out = run(&["--version"]);
    assert_eq!(out.code, 0);
    assert!(out.stdout.contains(migraft::version()));
}

#[test]
fn grammar_errors_exit_252() {
    for args in [
        vec![],
        vec!["migration"],
        vec!["unknown"],
        vec!["migration", "compute-diff", "--from", FROM],
        vec![
            "migration",
            "compute-diff",
            "--from",
            FROM,
            "--to",
            TO,
            "--output",
            "yaml",
        ],
        vec!["migration", "compute-diff", "--bogus"],
    ] {
        assert_eq!(run(&args).code, 252, "{args:?}");
    }
}

#[test]
fn ddl_errors_exit_254() {
    let syntax = run(&[
        "migration",
        "compute-diff",
        "--from",
        "CREATE TABLE (",
        "--to",
        TO,
    ]);
    assert_eq!(syntax.code, 254);
    let policy = run(&[
        "migration",
        "inspect-schema",
        "--source",
        "CREATE POLICY p ON users USING (true);",
    ]);
    assert_eq!(policy.code, 254);
    assert!(policy.stderr.contains("CREATE POLICY"), "{}", policy.stderr);
    let matview = run(&[
        "migration",
        "inspect-schema",
        "--source",
        "CREATE MATERIALIZED VIEW m AS SELECT 1;",
    ]);
    assert_eq!(matview.code, 254);
    assert!(
        matview.stderr.contains("MATERIALIZED VIEW"),
        "{}",
        matview.stderr
    );
    let dialect = run(&[
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        TO,
        "--dialect",
        "mysql",
    ]);
    assert_eq!(dialect.code, 254);
    assert!(dialect.stderr.contains("mysql"));
}

#[test]
fn io_errors_exit_255() {
    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        "file:///nonexistent/a.sql",
        "--to",
        TO,
    ]);
    assert_eq!(out.code, 255);
    assert!(out.stderr.contains("/nonexistent/a.sql"));
}

#[test]
fn file_urls_and_stdin_are_loaded() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("to.sql");
    std::fs::File::create(&path)
        .unwrap()
        .write_all(TO.as_bytes())
        .unwrap();
    let to = format!("file://{}", path.display());
    let from_file = run_with(
        &[
            "migration",
            "compute-diff",
            "--from",
            "file:///dev/stdin",
            "--to",
            &to,
        ],
        FROM,
    );
    assert_eq!(from_file.code, 0, "{}", from_file.stderr);
    let literal = run(&["migration", "compute-diff", "--from", FROM, "--to", TO]);
    assert_eq!(from_file.stdout, literal.stdout);
    assert_eq!(json(&literal.stdout)["Summary"]["StatementCount"], 2);
}

#[test]
fn stdin_cannot_be_read_twice() {
    let out = run_with(
        &[
            "migration",
            "compute-diff",
            "--from",
            "file:///dev/stdin",
            "--to",
            "file:///dev/stdin",
        ],
        "CREATE TABLE t (a int);",
    );
    assert_eq!(out.code, 252, "stdout={} stderr={}", out.stdout, out.stderr);
    assert!(out.stderr.contains("file:///dev/stdin"), "{}", out.stderr);
}

#[test]
fn json_output_shape() {
    let out = run(&["migration", "compute-diff", "--from", FROM, "--to", TO]);
    assert_eq!(out.code, 0);
    let v = json(&out.stdout);
    assert_eq!(v["Dialect"], "postgres");
    assert_eq!(v["Online"], false);
    assert_eq!(v["Summary"]["HazardCount"], 1);
    assert_eq!(v["Summary"]["MaxLockLevel"], "ACCESS EXCLUSIVE");
    assert_eq!(v["Summary"]["Destructive"], false);
    let statements = v["Statements"].as_array().unwrap();
    assert_eq!(statements[0]["Order"], 1);
    assert_eq!(
        statements[0]["Sql"],
        "ALTER TABLE public.users ADD COLUMN email text DEFAULT '' NOT NULL;"
    );
    assert_eq!(statements[1]["LockLevel"], "SHARE");
    assert_eq!(statements[1]["Transactional"], true);
    assert_eq!(statements[1]["Hazards"][0]["Code"], "BlockingIndexBuild");
    assert_eq!(statements[1]["Hazards"][0]["Severity"], "Warning");
    assert_eq!(
        statements[1]["Hazards"][0]["Object"],
        "public.users_email_idx"
    );
}

#[test]
fn online_flags() {
    let args = ["migration", "compute-diff", "--from", FROM, "--to", TO];
    let online = run(&[&args[..], &["--online"]].concat());
    let v = json(&online.stdout);
    assert_eq!(v["Online"], true);
    assert_eq!(
        v["Statements"][1]["Sql"],
        "CREATE INDEX CONCURRENTLY users_email_idx ON public.users USING btree (email);"
    );
    assert_eq!(v["Statements"][1]["Transactional"], false);
    assert_eq!(v["Statements"][1]["LockLevel"], "SHARE UPDATE EXCLUSIVE");
    let last_wins = run(&[&args[..], &["--online", "--no-online"]].concat());
    assert_eq!(json(&last_wins.stdout)["Online"], false);
    let again = run(&[&args[..], &["--no-online", "--online"]].concat());
    assert_eq!(json(&again.stdout)["Online"], true);
}

#[test]
fn text_output_is_executable_sql() {
    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        TO,
        "--output",
        "text",
    ]);
    assert_eq!(out.code, 0);
    assert_eq!(
        out.stdout,
        "ALTER TABLE public.users ADD COLUMN email text DEFAULT '' NOT NULL;\n\n\
         -- [BlockingIndexBuild] public.users_email_idx: Builds the index while blocking writes; use --online for CREATE INDEX CONCURRENTLY.\n\
         CREATE INDEX users_email_idx ON public.users USING btree (email);\n"
    );
}

#[test]
fn empty_diff() {
    for (format, expected) in [("text", Some("")), ("json", None), ("table", None)] {
        let out = run(&[
            "migration",
            "compute-diff",
            "--from",
            TO,
            "--to",
            TO,
            "--output",
            format,
        ]);
        assert_eq!(out.code, 0);
        if let Some(expected) = expected {
            assert_eq!(out.stdout, expected);
        }
    }
    let v = json(&run(&["migration", "compute-diff", "--from", TO, "--to", TO]).stdout);
    assert_eq!(v["Summary"]["StatementCount"], 0);
    assert_eq!(v["Statements"].as_array().unwrap().len(), 0);
}

#[test]
fn table_output() {
    let out = run(&[
        "--output",
        "table",
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        TO,
    ]);
    assert_eq!(out.code, 0);
    assert!(out.stdout.contains("ComputeDiff"));
    assert!(out.stdout.contains("ACCESS EXCLUSIVE"));
    let widths: Vec<usize> = out
        .stdout
        .lines()
        .filter(|l| l.starts_with('+'))
        .map(|l| l.chars().count())
        .collect();
    assert!(!widths.is_empty());
}

#[test]
fn inspect_schema_outputs() {
    let source = "CREATE TABLE users (id serial PRIMARY KEY, email varchar(255));";
    let out = run(&["migration", "inspect-schema", "--source", source]);
    assert_eq!(out.code, 0);
    let v = json(&out.stdout);
    let text = run(&[
        "migration",
        "inspect-schema",
        "--source",
        source,
        "--output",
        "text",
    ]);
    assert_eq!(text.code, 0);
    assert!(
        text.stdout.contains("CREATE TABLE public.users"),
        "{}",
        text.stdout
    );
    assert!(
        text.stdout.contains("email character varying(255)"),
        "{}",
        text.stdout
    );
    assert!(v.to_string().contains("users_pkey"), "{v}");
}

#[test]
fn inspect_schema_lists_sequences_functions_views_and_triggers() {
    let source = "CREATE SEQUENCE q; CREATE TABLE t (id int DEFAULT nextval('q')); \
        CREATE FUNCTION tg() RETURNS trigger LANGUAGE plpgsql AS 'begin return new; end'; \
        CREATE VIEW v AS SELECT id FROM t; \
        CREATE TRIGGER trg BEFORE INSERT ON t FOR EACH ROW EXECUTE FUNCTION tg();";
    let out = run(&["migration", "inspect-schema", "--source", source]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    let v = json(&out.stdout);
    assert_eq!(v["Sequences"][0]["Name"], "q");
    assert_eq!(v["Functions"][0]["Name"], "tg");
    assert_eq!(v["Views"][0]["Name"], "v");
    assert_eq!(v["Triggers"][0]["Name"], "trg");
    let text = run(&[
        "migration",
        "inspect-schema",
        "--source",
        source,
        "--output",
        "text",
    ]);
    let order: Vec<usize> = [
        "CREATE SEQUENCE",
        "CREATE OR REPLACE FUNCTION public.tg",
        "CREATE TABLE",
        "CREATE VIEW",
        "CREATE TRIGGER",
    ]
    .iter()
    .map(|k| {
        text.stdout
            .find(k)
            .unwrap_or_else(|| panic!("{k}: {}", text.stdout))
    })
    .collect();
    assert!(order.windows(2).all(|w| w[0] < w[1]), "{}", text.stdout);
    let table = run(&[
        "migration",
        "inspect-schema",
        "--source",
        source,
        "--output",
        "table",
    ]);
    for kind in ["Sequence", "Function", "View", "Trigger"] {
        assert!(table.stdout.contains(kind), "{}", table.stdout);
    }
}

#[test]
fn debug_writes_to_stderr() {
    let out = run(&[
        "--debug",
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        TO,
    ]);
    assert_eq!(out.code, 0);
    assert!(out.stderr.contains("[debug]"));
    json(&out.stdout);
}

#[test]
fn destructive_gate_rejects_removals_without_emitting_sql() {
    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        "",
        "--fail-on-destructive",
        "--output",
        "text",
    ]);
    assert_eq!(out.code, 254);
    assert!(out.stdout.is_empty());
    assert!(
        out.stderr.contains("--fail-on-destructive"),
        "{}",
        out.stderr
    );

    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        TO,
        "--fail-on-destructive",
    ]);
    assert_eq!(out.code, 0, "{}", out.stderr);
}

#[test]
fn lock_gate_accepts_equal_locks_and_empty_plans() {
    let after = format!("{FROM} CREATE INDEX users_id_idx ON users (id);");
    let mut args = vec![
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        &after,
        "--max-lock-level",
        "share-update-exclusive",
    ];
    let out = run(&args);
    assert_eq!(out.code, 254);
    assert!(out.stdout.is_empty());
    assert!(out.stderr.contains("requires SHARE"), "{}", out.stderr);
    assert!(
        out.stderr
            .contains("--max-lock-level share-update-exclusive"),
        "{}",
        out.stderr
    );
    args.push("--online");
    let out = run(&args);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert_eq!(
        json(&out.stdout)["Summary"]["MaxLockLevel"],
        "SHARE UPDATE EXCLUSIVE"
    );

    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        FROM,
        "--max-lock-level",
        "access-share",
        "--fail-on-destructive",
    ]);
    assert_eq!(out.code, 0, "{}", out.stderr);
    assert!(json(&out.stdout)["Summary"]["MaxLockLevel"].is_null());
}

#[test]
fn both_policy_violations_are_reported_and_invalid_lock_limits_are_usage_errors() {
    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        FROM,
        "--to",
        "",
        "--max-lock-level",
        "share",
        "--fail-on-destructive",
        "--output",
        "table",
    ]);
    assert_eq!(out.code, 254);
    assert!(out.stdout.is_empty());
    assert!(out.stderr.contains("--fail-on-destructive"));
    assert!(out.stderr.contains("--max-lock-level"));

    for invalid in ["nonsense", "help"] {
        let out = run(&[
            "migration",
            "compute-diff",
            "--from",
            FROM,
            "--to",
            FROM,
            "--max-lock-level",
            invalid,
        ]);
        assert_eq!(out.code, 252);
        assert!(out.stderr.contains("access-exclusive"), "{}", out.stderr);
    }
}

#[test]
fn cli_rejects_serial_null_and_serial_type_changes_with_254() {
    let null_out = run(&[
        "migration",
        "inspect-schema",
        "--source",
        "CREATE TABLE t (id serial NULL);",
    ]);
    assert_eq!(null_out.code, 254);
    assert!(null_out.stdout.is_empty());
    assert!(null_out.stderr.contains("id"), "{}", null_out.stderr);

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
    ] {
        let out = run(&["migration", "compute-diff", "--from", from, "--to", to]);
        assert_eq!(out.code, 254, "{from} -> {to}: {}", out.stdout);
        assert!(out.stdout.is_empty());
        assert!(out.stderr.contains("public.t.id"), "{}", out.stderr);
    }
}

#[test]
fn error_diagnostics_report_input_label_line_number_and_file_url_hint() {
    let dir = tempfile::tempdir().unwrap();
    let before = dir.path().join("before.sql");
    let bad = dir.path().join("bad.sql");
    std::fs::write(&before, "CREATE TABLE users (id int PRIMARY KEY);\n").unwrap();
    std::fs::write(
        &bad,
        "CREATE TABLE users (id int PRIMARY KEY);\nCREATE TABLE broken (id int;\n",
    )
    .unwrap();

    // --to syntax error on line 2 reports --to and line 2
    let out = run(&[
        "migration",
        "compute-diff",
        "--from",
        &format!("file://{}", before.display()),
        "--to",
        &format!("file://{}", bad.display()),
    ]);
    assert_eq!(out.code, 254);
    assert!(out.stderr.contains("--to"), "{}", out.stderr);
    assert!(out.stderr.contains("line 2"), "{}", out.stderr);

    // Unsupported statement on line 3 in --source reports --source and line 3
    let unsupported = run(&[
        "migration",
        "inspect-schema",
        "--source",
        "CREATE TABLE t (\n  id int\n);\nCREATE POLICY p ON t USING (true);",
    ]);
    assert_eq!(unsupported.code, 254);
    assert!(
        unsupported.stderr.contains("--source"),
        "{}",
        unsupported.stderr
    );
    assert!(
        unsupported.stderr.contains("line 4"),
        "{}",
        unsupported.stderr
    );
    assert!(
        unsupported.stderr.contains("CREATE POLICY"),
        "{}",
        unsupported.stderr
    );

    // Existing file passed without file:// prefix gets a file:// hint
    let before_str = before.to_str().unwrap();
    let missing_prefix = run(&[
        "migration",
        "compute-diff",
        "--from",
        before_str,
        "--to",
        TO,
    ]);
    assert_eq!(missing_prefix.code, 254);
    assert!(
        missing_prefix.stderr.contains("--from"),
        "{}",
        missing_prefix.stderr
    );
    assert!(
        missing_prefix
            .stderr
            .contains(&format!("hint: use file://{before_str} to read a file")),
        "{}",
        missing_prefix.stderr
    );

    // Non-existent .sql filename without file:// also gets a file:// hint
    let sql_name = run(&[
        "migration",
        "inspect-schema",
        "--source",
        "schema_before.sql",
    ]);
    assert_eq!(sql_name.code, 254);
    assert!(
        sql_name
            .stderr
            .contains("hint: use file://schema_before.sql to read a file"),
        "{}",
        sql_name.stderr
    );
}

#[test]
fn debug_reports_all_eight_object_kinds_for_compute_diff_and_inspect_schema() {
    let ddl = "CREATE SCHEMA app;\
               CREATE TYPE mood AS ENUM ('a');\
               CREATE SEQUENCE q;\
               CREATE FUNCTION tg() RETURNS trigger LANGUAGE plpgsql AS 'begin return new; end';\
               CREATE TABLE t (id int PRIMARY KEY, m mood);\
               CREATE INDEX t_m_idx ON t (m);\
               CREATE VIEW v AS SELECT id FROM t;\
               CREATE TRIGGER trg BEFORE INSERT ON t FOR EACH ROW EXECUTE FUNCTION tg();";
    let diff = run(&[
        "--debug",
        "migration",
        "compute-diff",
        "--from",
        "",
        "--to",
        ddl,
    ]);
    assert_eq!(diff.code, 0, "{}", diff.stderr);
    for kind in [
        "1 schemas",
        "1 enums",
        "1 sequences",
        "1 functions",
        "1 tables",
        "1 indexes",
        "1 views",
        "1 triggers",
    ] {
        assert!(
            diff.stderr.contains(kind),
            "{kind} missing in {}",
            diff.stderr
        );
    }

    let inspect = run(&["--debug", "migration", "inspect-schema", "--source", ddl]);
    assert_eq!(inspect.code, 0, "{}", inspect.stderr);
    for kind in [
        "[debug] source:",
        "1 schemas",
        "1 enums",
        "1 sequences",
        "1 functions",
        "1 tables",
        "1 indexes",
        "1 views",
        "1 triggers",
    ] {
        assert!(
            inspect.stderr.contains(kind),
            "{kind} missing in {}",
            inspect.stderr
        );
    }
}

fn assert_each_box_has_uniform_display_width(output: &str) {
    // Multiple stacked boxes (e.g. ComputeDiff + Statements) each start with "+---...---+"
    // without internal '+' column separators on the title border, and end at the final rule
    // before the next title box.
    let lines: Vec<&str> = output.lines().collect();
    assert!(!lines.is_empty());
    let mut i = 0;
    while i < lines.len() {
        let top_width = migraft::output::display_width(lines[i]);
        assert!(lines[i].starts_with('+') && lines[i].ends_with('+'));
        // Title row, header top rule, header row, header bottom rule, 0+ data rows, bottom rule
        i += 1;
        let mut rules_seen = 0usize;
        while i < lines.len() {
            assert_eq!(
                migraft::output::display_width(lines[i]),
                top_width,
                "misaligned table line: {}\nfull output:\n{output}",
                lines[i]
            );
            if lines[i].starts_with('+') {
                rules_seen += 1;
                // After header top rule (1) and header bottom rule (2), rule (3) closes the box
                if rules_seen == 3 {
                    i += 1;
                    break;
                }
            }
            i += 1;
        }
        assert_eq!(rules_seen, 3, "incomplete table box in:\n{output}");
    }
}

#[test]
fn table_output_handles_newlines_multiline_sql_east_asian_width_and_narrow_columns() {
    // Empty schema table
    let empty_inspect = run(&[
        "--output",
        "table",
        "migration",
        "inspect-schema",
        "--source",
        "",
    ]);
    assert_eq!(empty_inspect.code, 0);
    assert_each_box_has_uniform_display_width(&empty_inspect.stdout);

    // Quoted identifiers with newlines/tabs, East Asian wide names/enum values, and multiline CREATE TABLE
    let complex = "CREATE TYPE \"状態\" AS ENUM ('待機中', '完了');\
                   CREATE TABLE \"first\r\nsecond\tthird\" (\
                     id integer PRIMARY KEY,\
                     \"顧客名\" text NOT NULL DEFAULT '名無し',\
                     \"ステータス\" \"状態\" NOT NULL DEFAULT '待機中',\
                     extra_column_one character varying(128),\
                     extra_column_two timestamp with time zone\
                   );";
    let inspect = run(&[
        "--output",
        "table",
        "migration",
        "inspect-schema",
        "--source",
        complex,
    ]);
    assert_eq!(inspect.code, 0, "{}", inspect.stderr);
    assert!(
        inspect.stdout.contains("first\\r\\nsecond\\tthird"),
        "{}",
        inspect.stdout
    );
    assert_each_box_has_uniform_display_width(&inspect.stdout);

    let diff = run(&[
        "--output",
        "table",
        "migration",
        "compute-diff",
        "--from",
        "",
        "--to",
        complex,
    ]);
    assert_eq!(diff.code, 0, "{}", diff.stderr);
    assert_each_box_has_uniform_display_width(&diff.stdout);
    // Multiline CREATE TABLE SQL is normalized onto one line (includes column definitions) and truncated with ...
    assert!(
        diff.stdout
            .contains("CREATE TABLE public.\"first\\r\\nsecond\\tthird\" (")
            && diff.stdout.contains("..."),
        "{}",
        diff.stdout
    );
}
