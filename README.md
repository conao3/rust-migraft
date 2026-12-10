<p align="center">
  <img src="docs/assets/banner.png" alt="migraft: Offline DDL-to-migration SQL generator with static lock checks and a Lean 4 verified core" width="880">
</p>

<p align="center"><strong>Offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core</strong></p>

<p align="center">
  <a href="https://crates.io/crates/migraft"><img src="https://img.shields.io/crates/v/migraft" alt="crates.io"></a>
  <a href="https://github.com/conao3/rust-migraft/actions/workflows/ci.yml"><img src="https://github.com/conao3/rust-migraft/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/rust-migraft" alt="License: Apache-2.0"></a>
  <a href="Cargo.toml"><img src="https://img.shields.io/badge/Rust-edition%202024-orange" alt="Rust edition 2024"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="https://github.com/conao3/rust-migraft/stargazers"><img src="https://img.shields.io/github/stars/conao3/rust-migraft?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#install">Install</a> |
  <a href="#usage">Usage</a> |
  <a href="#what-is-proved">Proofs</a> |
  <a href="#development">Development</a> |
  <a href="https://crates.io/crates/migraft">crates.io</a>
</p>

<h1>migraft</h1>

`migraft` is a CLI for PostgreSQL developers to generate safe, verified migration SQL and static lock/destructive-change diagnostics from two local DDL files without starting a database.

The name `migraft` blends `migration` and `graft`: grafting a target schema onto an existing schema cleanly and safely.

## Problem

Schema changes are written twice: once as the desired DDL and once as a hand-written migration. The migration drifts from the DDL, and nothing tells you before deploy that `CREATE INDEX` blocks writes, that `SET NOT NULL` scans the whole table under `ACCESS EXCLUSIVE`, or that a dropped column loses data. Diff tools that do help usually need a running database and trust their own diff code.

## Solution

`migraft` reads two DDL files offline, computes the migration in a Lean 4 core whose diff is proved to reach the target schema exactly, renders PostgreSQL 17 SQL, and reports the lock level, transactionality and hazards of every statement. `--online` switches to `CREATE INDEX CONCURRENTLY`, `NOT VALID` + `VALIDATE CONSTRAINT`, and a scan-free `SET NOT NULL` pattern.

```bash
nix run github:conao3/rust-migraft -- migration compute-diff --from file://before.sql --to file://after.sql --online --output text
```

## Install

```bash
cargo install migraft
# or run directly with Nix
nix run github:conao3/rust-migraft -- --version
```

## Usage

```bash
migraft migration compute-diff \
  --from file://schema_before.sql \
  --to file://schema_after.sql \
  --dialect postgres \
  --online
migraft migration inspect-schema --source file://schema.sql --output table
pg_dump --schema-only mydb | migraft migration compute-diff --from file:///dev/stdin --to file://schema.sql
```

| Option | Meaning |
|---|---|
| `--from`, `--to`, `--source` | DDL text, `file://path`, or `file:///dev/stdin` |
| `--dialect` | `postgres` (the only dialect) |
| `--online` / `--no-online` | Online DDL patterns (the last flag wins; default `--no-online`) |
| `--output json\|text\|table` | Output format (default `json`); `text` is executable SQL |
| `--debug` | Print the parsed schemas and the replayed plan to standard error |
| `help` / `--help` | Help at every level, for example `migraft migration compute-diff help` |

Exit codes: `0` success, `252` command-line grammar error, `254` DDL syntax error, unsupported DDL (named in the message, such as `CREATE TRIGGER`) or unknown dialect, `255` I/O error.

Supported DDL: `CREATE SCHEMA`, `CREATE TYPE ... AS ENUM`, `CREATE TABLE` (columns, defaults, `NOT NULL`, primary key, unique, foreign key and check constraints), `ALTER TABLE ... ADD CONSTRAINT` / `ADD COLUMN` / `ALTER COLUMN ... SET DEFAULT | SET NOT NULL | DROP NOT NULL`, and `CREATE [UNIQUE] INDEX [CONCURRENTLY]` with expressions and partial predicates. Unnamed objects get PostgreSQL's default names, and names without a schema go to `public`.

Statement order follows PostgreSQL's dependencies: foreign keys are dropped first and added after every table exists, and an enum that is removed is dropped only after columns stop using it. Some unchanged objects are dropped and added again so that PostgreSQL accepts the migration and the result matches a fresh build: a foreign key whose referenced table drops or changes a primary key, unique constraint or unique index, and the check constraints and indexes of a table whose column types change, except unique indexes without expressions or a predicate, which a foreign key can reference and PostgreSQL rebuilds itself. These steps carry the usual drop hazards, so such plans are reported as destructive.

### Before and after

`before.sql`

```sql
CREATE TABLE users (
  id bigint PRIMARY KEY,
  email text
);
```

`after.sql`

```sql
CREATE TABLE users (
  id bigint PRIMARY KEY,
  email text NOT NULL
);
CREATE INDEX users_email_idx ON users (email);
```

`migraft migration compute-diff --from file://before.sql --to file://after.sql --online`

```json
{
  "Dialect": "postgres",
  "Online": true,
  "Summary": {
    "StatementCount": 2,
    "HazardCount": 1,
    "MaxLockLevel": "ACCESS EXCLUSIVE",
    "Destructive": false
  },
  "Statements": [
    {
      "Order": 1,
      "Sql": "ALTER TABLE public.users ADD CONSTRAINT users_email_migraft_not_null CHECK (email IS NOT NULL) NOT VALID;\nALTER TABLE public.users VALIDATE CONSTRAINT users_email_migraft_not_null;\nALTER TABLE public.users ALTER COLUMN email SET NOT NULL;\nALTER TABLE public.users DROP CONSTRAINT users_email_migraft_not_null;",
      "LockLevel": "ACCESS EXCLUSIVE",
      "Transactional": false,
      "Hazards": [
        {
          "Code": "NotNullRequiresBackfill",
          "Severity": "Warning",
          "Object": "public.users.email",
          "Message": "SET NOT NULL fails while the column holds NULL values; backfill them first."
        }
      ]
    },
    {
      "Order": 2,
      "Sql": "CREATE INDEX CONCURRENTLY users_email_idx ON public.users USING btree (email);",
      "LockLevel": "SHARE UPDATE EXCLUSIVE",
      "Transactional": false,
      "Hazards": []
    }
  ]
}
```

The same plan with `--output text`:

```sql
-- [NotNullRequiresBackfill] public.users.email: SET NOT NULL fails while the column holds NULL values; backfill them first.
-- run outside a transaction block
ALTER TABLE public.users ADD CONSTRAINT users_email_migraft_not_null CHECK (email IS NOT NULL) NOT VALID;
ALTER TABLE public.users VALIDATE CONSTRAINT users_email_migraft_not_null;
ALTER TABLE public.users ALTER COLUMN email SET NOT NULL;
ALTER TABLE public.users DROP CONSTRAINT users_email_migraft_not_null;

-- run outside a transaction block
CREATE INDEX CONCURRENTLY users_email_idx ON public.users USING btree (email);
```

## What is proved

The schema IR, the diff, the transition semantics `applyOp` / `applyPlan`, and the lock/hazard classifier live in Lean 4 in [`src/model.rs`](src/model.rs) and compile to Rust via [leanfran](https://github.com/conao3/lean-leanfran). The proofs have no `sorry` and no axioms of their own. `WellFormed s` means every keyed list is strictly sorted by its key, enum values are distinct, and every table is well-formed; the parser always returns `normalizeSchema` of what it read, so every parsed schema is well-formed.

| Theorem | Statement |
|---|---|
| `applyPlan_diffSchema` | `WellFormed a → WellFormed b → applyPlan a (diffSchema a b online) = .ok b` |
| `diffSchema_self_empty` | `WellFormed s → diffSchema s s online = []` |
| `diffSchema_ordered` | `((diffSchema a b online).map opPhase).Pairwise (· ≤ ·)`: drops, then drops of enums that are recreated, schema and enum creation, table changes, index creation, drops of removed enums, schema drops |
| `diffSchema_drops_foreign_keys_first` | `(diffSchema a b online).take (dropForeignKeyOps a b).length = dropForeignKeyOps a b`: foreign keys are dropped before the indexes and keys they depend on |
| `planMigration_spec` | `(planMigration a b online).map PlannedStep.op = diffSchema a b online ∧ planMigration a b online = (diffSchema a b online).map classifyOp` |
| `destructive_op_flagged` | `isDestructiveOp op = true → (classifyOp op).hazards ≠ []` |
| `isDestructiveOp_iff_drop_phase` | `isDestructiveOp op = true ↔ (opPhase op ≤ 1 ∨ 6 ≤ opPhase op)`: exactly the drop operations are destructive |
| `concurrent_op_nontransactional` | `isConcurrentOp op = true → (classifyOp op).transactional = false` |
| `normalizeSchema_wellFormed` | `WellFormed (normalizeSchema s)` |
| `normalizeSchema_of_wellFormed` | `WellFormed s → normalizeSchema s = s` |
| `normalizeSchema_idem` | `normalizeSchema (normalizeSchema s) = normalizeSchema s` |
| `maxLockLevel_upper` | `∀ st ∈ steps, lockRank st.lockLevel ≤ lockRank (maxLockLevel steps)` |
| `maxLockLevel_upper_all` | `(steps.all fun st => decide (lockRank st.lockLevel ≤ lockRank (maxLockLevel steps))) = true` |
| `maxLockLevel_attained` | `steps ≠ [] → ∃ st ∈ steps, lockRank st.lockLevel = lockRank (maxLockLevel steps)` |
| `maxLockLevel_nil` | `maxLockLevel [] = .accessShare` |
| `classifyOp_op` | `(classifyOp op).op = op` |

`make audit` runs [leanassay](https://github.com/conao3/lean-leanassay) `#assay` on every Lean function the Rust side calls (`normalizeSchema`, `diffSchema`, `planMigration`, `isDestructiveOp`, `maxLockLevel`, `applyOp`, `applyPlan`) and fails on any mutated function body that the theorems do not reject.

Trusted computing base and assumptions:

- The Lean 4 kernel and compiler, and the leanfran Lean-to-Rust translation of the definitions.
- `applyOp` models PostgreSQL DDL. The model is checked against real PostgreSQL by the integration tests, not proved: they apply every plan to a temporary database and compare `pg_catalog` with a fresh build of the target schema.
- The Rust parser (`pg_query` plus canonicalization of types, default names and expressions) and the SQL renderer are tested, not proved. At run time `migraft` also replays each plan through the verified `applyPlan` and fails if it does not reach the target.
- Column order is not modeled; columns are compared by name.
- Lock levels and hazards are a static classification of each statement, not an observation of a running server.

Known limitations:

- Removing or reordering enum values recreates the enum (hazard `EnumRecreationRequired`); PostgreSQL rejects this while a column still uses the enum.
- A unique index (as opposed to a constraint) is built after foreign keys are added, so a foreign key that depends on a unique index created or replaced in the same migration fails.
- Triggers, functions, views, policies, sequences other than `serial`, partitioning, `EXCLUDE`, deferrable and `NOT VALID` constraints in the input are rejected with exit code 254.

## Development

```bash
nix develop --command make check   # format, clippy, Lean proofs, leanfran sync, tests with a temporary PostgreSQL
nix develop --command make audit   # leanassay mutation audit of the theorems
nix build                          # package ./result/bin/migraft
```

The PostgreSQL integration tests run when `MIGRAFT_POSTGRES` holds an admin connection string; `tools/with-postgres.sh -- cargo test` starts a temporary server and sets it. The Lean source is the `lean!` block in `src/model.rs`; after editing it, run `leanfran --lang rust sync` and commit the regenerated `.leanfran/rust/cache/` file and `leanfran.manifest.json`.
