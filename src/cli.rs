use crate::error::Error;
use crate::model::model::LockLevel;
use crate::output;
use crate::parser::parse_schema;
use crate::plan::{Plan, creation_ops, lock_level_name, plan_between, trace_plan};
use clap::{Parser, Subcommand, ValueEnum};
use std::ffi::OsString;
use std::io::{Read, Write};

pub const USAGE_EXIT: u8 = 252;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum OutputFormat {
    Json,
    Text,
    Table,
}

// Weakest to strongest, matching the planner's lock ranking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
pub enum LockLimit {
    AccessShare,
    RowShare,
    RowExclusive,
    ShareUpdateExclusive,
    Share,
    ShareRowExclusive,
    Exclusive,
    AccessExclusive,
}

impl From<LockLevel> for LockLimit {
    fn from(level: LockLevel) -> Self {
        match level {
            LockLevel::AccessShare => Self::AccessShare,
            LockLevel::RowShare => Self::RowShare,
            LockLevel::RowExclusive => Self::RowExclusive,
            LockLevel::ShareUpdateExclusive => Self::ShareUpdateExclusive,
            LockLevel::Share => Self::Share,
            LockLevel::ShareRowExclusive => Self::ShareRowExclusive,
            LockLevel::Exclusive => Self::Exclusive,
            LockLevel::AccessExclusive => Self::AccessExclusive,
        }
    }
}

#[derive(Debug, Parser)]
#[command(
    name = "migraft",
    version,
    about = "Offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core",
    disable_help_subcommand = true,
    subcommand_required = true,
    arg_required_else_help = true
)]
pub struct Cli {
    #[arg(
        long,
        global = true,
        value_enum,
        default_value = "json",
        help = "The formatting style for command output"
    )]
    pub output: OutputFormat,
    #[arg(
        long,
        global = true,
        help = "Print the parsed schemas and the replayed plan to standard error"
    )]
    pub debug: bool,
    #[command(subcommand)]
    pub command: Command,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    #[command(
        about = "Compute and inspect schema migrations",
        subcommand_required = true,
        arg_required_else_help = true
    )]
    Migration {
        #[command(subcommand)]
        command: MigrationCommand,
    },
}

#[derive(Debug, Subcommand)]
pub enum MigrationCommand {
    #[command(
        about = "Compute the migration SQL that turns the --from schema into the --to schema"
    )]
    ComputeDiff {
        #[arg(
            long,
            value_name = "DDL",
            help = "DDL of the current schema, or file://path"
        )]
        from: String,
        #[arg(
            long,
            value_name = "DDL",
            help = "DDL of the target schema, or file://path"
        )]
        to: String,
        #[arg(long, default_value = "postgres", help = "SQL dialect of the DDL")]
        dialect: String,
        #[arg(
            long,
            overrides_with = "no_online",
            help = "Use online DDL (CONCURRENTLY, NOT VALID + VALIDATE)"
        )]
        online: bool,
        #[arg(long, overrides_with = "online", help = "Use plain DDL (default)")]
        no_online: bool,
        #[arg(long, help = "Reject plans classified as destructive")]
        fail_on_destructive: bool,
        #[arg(long, value_enum, help = "Reject plans requiring a stronger lock")]
        max_lock_level: Option<LockLimit>,
    },
    #[command(about = "Parse DDL and print the normalized schema")]
    InspectSchema {
        #[arg(long, value_name = "DDL", help = "DDL to inspect, or file://path")]
        source: String,
        #[arg(long, default_value = "postgres", help = "SQL dialect of the DDL")]
        dialect: String,
    },
}

const VALUE_FLAGS: &[&str] = &[
    "--from",
    "--to",
    "--source",
    "--dialect",
    "--output",
    "--max-lock-level",
];

fn rewrite_help(args: Vec<OsString>) -> Vec<OsString> {
    let n = args.len();
    if n >= 2 && args[n - 1] == "help" {
        let previous = args[n - 2].to_string_lossy();
        if !VALUE_FLAGS.contains(&previous.as_ref()) {
            let mut out = args;
            out[n - 1] = OsString::from("--help");
            return out;
        }
    }
    args
}

fn load(value: &str, stdin: &mut dyn Read) -> Result<String, Error> {
    if value == "file:///dev/stdin" {
        let mut text = String::new();
        stdin
            .read_to_string(&mut text)
            .map_err(|e| Error::Io(format!("cannot read standard input: {e}")))?;
        return Ok(text);
    }
    if let Some(path) = value.strip_prefix("file://") {
        return std::fs::read_to_string(path)
            .map_err(|e| Error::Io(format!("cannot read {path}: {e}")));
    }
    Ok(value.to_string())
}

fn check_dialect(dialect: &str) -> Result<(), Error> {
    if dialect == "postgres" {
        Ok(())
    } else {
        Err(Error::Dialect(dialect.to_string()))
    }
}

fn check_plan_policy(
    plan: &Plan,
    fail_on_destructive: bool,
    max_lock_level: Option<LockLimit>,
) -> Result<(), Error> {
    let mut reasons = Vec::new();
    if fail_on_destructive && plan.destructive {
        reasons.push("plan contains destructive changes (--fail-on-destructive)".into());
    }
    if let (Some(limit), Some(actual)) = (max_lock_level, plan.max_lock_level)
        && LockLimit::from(actual) > limit
    {
        let value = limit.to_possible_value().expect("a CLI lock limit");
        reasons.push(format!(
            "plan requires {}, exceeding --max-lock-level {}",
            lock_level_name(actual),
            value.get_name()
        ));
    }
    if reasons.is_empty() {
        Ok(())
    } else {
        Err(Error::PlanPolicy(reasons.join("; ")))
    }
}

pub fn run(
    args: Vec<OsString>,
    stdin: &mut dyn Read,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> u8 {
    let cli = match Cli::try_parse_from(rewrite_help(args)) {
        Ok(cli) => cli,
        Err(e) => {
            use clap::error::ErrorKind;
            return match e.kind() {
                ErrorKind::DisplayHelp | ErrorKind::DisplayVersion => {
                    let _ = write!(stdout, "{e}");
                    0
                }
                _ => {
                    let _ = write!(stderr, "{e}");
                    USAGE_EXIT
                }
            };
        }
    };
    if let Command::Migration {
        command: MigrationCommand::ComputeDiff { from, to, .. },
    } = &cli.command
        && from == "file:///dev/stdin"
        && to == "file:///dev/stdin"
    {
        let _ = writeln!(
            stderr,
            "migraft: --from and --to cannot both read from file:///dev/stdin"
        );
        return USAGE_EXIT;
    }
    match execute(&cli, stdin, stderr) {
        Ok(text) => {
            if stdout.write_all(text.as_bytes()).is_err() {
                return 255;
            }
            0
        }
        Err(e) => {
            let _ = writeln!(stderr, "migraft: {e}");
            e.exit_code()
        }
    }
}

fn execute(cli: &Cli, stdin: &mut dyn Read, stderr: &mut dyn Write) -> Result<String, Error> {
    let debug = |stderr: &mut dyn Write, line: String| {
        if cli.debug {
            let _ = writeln!(stderr, "[debug] {line}");
        }
    };
    match &cli.command {
        Command::Migration { command } => match command {
            MigrationCommand::ComputeDiff {
                from,
                to,
                dialect,
                online,
                no_online,
                fail_on_destructive,
                max_lock_level,
            } => {
                check_dialect(dialect)?;
                let online = *online && !*no_online;
                let from_sql = load(from, stdin)?;
                let to_sql = load(to, stdin)?;
                let before = parse_schema(&from_sql)?;
                let after = parse_schema(&to_sql)?;
                debug(
                    stderr,
                    format!(
                        "from: {} schemas, {} enums, {} tables, {} indexes",
                        before.schemas.len(),
                        before.enums.len(),
                        before.tables.len(),
                        before.indexes.len()
                    ),
                );
                debug(
                    stderr,
                    format!(
                        "to: {} schemas, {} enums, {} tables, {} indexes",
                        after.schemas.len(),
                        after.enums.len(),
                        after.tables.len(),
                        after.indexes.len()
                    ),
                );
                let plan = plan_between(&before, &after, online)?;
                if cli.debug {
                    for line in trace_plan(&before, &plan.steps) {
                        debug(stderr, line);
                    }
                }
                check_plan_policy(&plan, *fail_on_destructive, *max_lock_level)?;
                Ok(match cli.output {
                    OutputFormat::Json => output::diff_json(&plan),
                    OutputFormat::Text => output::diff_text(&plan),
                    OutputFormat::Table => output::diff_table(&plan),
                })
            }
            MigrationCommand::InspectSchema { source, dialect } => {
                check_dialect(dialect)?;
                let sql = load(source, stdin)?;
                let schema = parse_schema(&sql)?;
                Ok(match cli.output {
                    OutputFormat::Json => output::schema_json(&schema),
                    OutputFormat::Text => output::schema_text(&creation_ops(&schema)),
                    OutputFormat::Table => output::schema_table(&schema),
                })
            }
        },
    }
}
