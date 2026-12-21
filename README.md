<p align="center">
  <img src="docs/assets/banner.png" alt="migraft: Offline DDL-to-migration SQL generator with static lock checks and a Lean 4 verified core" width="880">
</p>

<p align="center"><strong>Offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core</strong></p>

<p align="center">
  <a href="https://crates.io/crates/migraft"><img src="https://img.shields.io/crates/v/migraft" alt="crates.io"></a>
  <a href="https://github.com/conao3/rust-migraft/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/conao3/rust-migraft/ci.yml?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/rust-migraft" alt="License: Apache-2.0"></a>
  <a href="https://github.com/conao3/rust-migraft/stargazers"><img src="https://img.shields.io/github/stars/conao3/rust-migraft?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#before-and-after">Before &amp; After</a> |
  <a href="#install">Install</a> |
  <a href="#usage">Usage</a> |
  <a href="#how-it-works">How it works</a> |
  <a href="#what-is-proved">Proofs</a> |
  <a href="#development">Development</a> |
  <a href="https://crates.io/crates/migraft">crates.io</a>
</p>

# migraft

`migraft` generates verified PostgreSQL 17 migration SQL and static lock/destructive-change diagnostics from two local DDL files without starting a database. The name blends `migration` and `graft`: grafting a target schema onto an existing schema cleanly and safely.

## Problem

Schema changes are written twice: once in the desired DDL and once in a hand-written migration. Migrations drift from the schema definition, and nothing warns before deploy that `CREATE INDEX` blocks writes, `SET NOT NULL` scans the entire table under `ACCESS EXCLUSIVE`, or a dropped column loses data. Existing diff tools usually require a live database and rely on unverified diff logic.

## Solution

Run `migraft` offline on two DDL files to compute a Lean 4 verified migration plan, render executable PostgreSQL 17 SQL, and surface lock levels, transactionality, and hazards up front:

```bash
migraft migration compute-diff --from file://before.sql --to file://after.sql --online --output text
```

## Before and after

`before.sql`:
```sql
CREATE TABLE users (id bigint PRIMARY KEY, email text);
```
`after.sql`:
```sql
CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL);
CREATE INDEX users_email_idx ON users (email);
```
Executable SQL (`--online --output text`):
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
Structured JSON diagnostics (`migraft migration compute-diff --from file://before.sql --to file://after.sql --online`):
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

With `--online`, step 1 validates non-nullness via `CHECK (...) NOT VALID` + `VALIDATE CONSTRAINT` (`SHARE UPDATE EXCLUSIVE`) so the final `SET NOT NULL` takes only a brief metadata `ACCESS EXCLUSIVE` lock instead of scanning the table under `ACCESS EXCLUSIVE`.

## Install

```bash
cargo install migraft
# or run directly with Nix
nix run github:conao3/rust-migraft -- --version
```

## Usage

Compare two DDL files, diff against a previous Git revision on standard input, or inspect a single schema:

```bash
migraft migration compute-diff \
  --from file://before.sql \
  --to file://after.sql \
  --dialect postgres \
  --online

git show HEAD~1:schema.sql | migraft migration compute-diff \
  --from file:///dev/stdin \
  --to file://schema.sql \
  --online \
  --output text

migraft migration inspect-schema --source file://after.sql --output table
```

| Option | Meaning |
|---|---|
| `--from`, `--to`, `--source` | DDL text, `file://path`, or `file:///dev/stdin` |
| `--dialect` | `postgres` (the only dialect) |
| `--online` / `--no-online` | Online DDL patterns (`CONCURRENTLY`, `NOT VALID` + `VALIDATE`; last flag wins; default `--no-online`) |
| `--output json\|text\|table` | Output format (default `json`); `text` is executable SQL |
| `--fail-on-destructive` | Reject a plan with any operation classified as destructive |
| `--max-lock-level LEVEL` | Reject a plan with a modeled lock stronger than `LEVEL` |
| `--debug` | Print parsed object counts across all 8 object kinds and the replayed plan to standard error |
| `help` / `--help` | Help at every level, for example `migraft migration compute-diff help` |

Exit codes: `0` success, `252` command-line grammar error, `254` DDL syntax error, unsupported DDL (named in the message, such as `CREATE POLICY`), invalid schema, unknown dialect, or rejected migration policy, `255` I/O or internal error.

### CI policy gates

`--fail-on-destructive` and `--max-lock-level` apply to `migration compute-diff`. On rejection, `migraft` explains what exceeded the policy on standard error, writes nothing to standard output, and exits with `254`. Empty plans pass both gates, and a lock equal to the configured maximum passes. Lock names from weakest to strongest are `access-share`, `row-share`, `row-exclusive`, `share-update-exclusive`, `share`, `share-row-exclusive`, `exclusive`, and `access-exclusive`.

Because PostgreSQL takes `ACCESS EXCLUSIVE` for almost all `ALTER TABLE` steps, `--max-lock-level share-update-exclusive` passes non-blocking index builds (`--online`) while rejecting blocking index builds or `ALTER TABLE` migrations:

```bash
# Passes (exit 0): online index creation requires at most SHARE UPDATE EXCLUSIVE
migraft migration compute-diff \
  --from "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL);" \
  --to "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL); CREATE INDEX users_email_idx ON users (email);" \
  --online --fail-on-destructive --max-lock-level share-update-exclusive --output text

# Rejected (exit 254): plain CREATE INDEX requires SHARE, exceeding share-update-exclusive
migraft migration compute-diff \
  --from "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL);" \
  --to "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL); CREATE INDEX users_email_idx ON users (email);" \
  --fail-on-destructive --max-lock-level share-update-exclusive --output text
```

### Supported DDL

- `CREATE SCHEMA [IF NOT EXISTS]` and `CREATE TYPE ... AS ENUM`.
- `CREATE TABLE [IF NOT EXISTS]` with columns, defaults, `NOT NULL`, `GENERATED ALWAYS AS (...) STORED`, and primary key, unique, foreign key, and check constraints.
- `ALTER TABLE [IF EXISTS] ... ADD CONSTRAINT` / `ADD COLUMN [IF NOT EXISTS]` / `ALTER COLUMN ... SET DEFAULT | DROP DEFAULT | SET NOT NULL | DROP NOT NULL`.
- `CREATE [UNIQUE] INDEX [CONCURRENTLY] [IF NOT EXISTS]` with expressions and partial predicates.
- `CREATE SEQUENCE [IF NOT EXISTS]` (every option is resolved to its effective value, so omitted and explicit defaults compare equal).
- `CREATE [OR REPLACE] FUNCTION`, `CREATE [OR REPLACE] [RECURSIVE] VIEW`, and `CREATE [OR REPLACE] TRIGGER` on tables (including PostgreSQL built-in `pg_catalog` trigger functions such as `tsvector_update_trigger` and `suppress_redundant_updates_trigger`).

Unnamed constraints and indexes receive PostgreSQL 17 default names across the schema's `pg_class` namespace, and unqualified object names default to `public`. Temporary check constraints for online `SET NOT NULL` and temporary enum names avoid collisions with existing objects in either input schema.

## How it works

`migraft` orders generated operations across 11 phases (`0` through `10`):

| Phase | Statements |
|---|---|
| 0 | Drops: foreign keys first, then triggers, views, functions that must be dropped before tables change, indexes, constraints, `DROP EXPRESSION`, columns, and tables |
| 1 | Enums that lose or reorder labels are swapped: rename the old type, create the new type, cast surviving columns through `text`, and drop the old type |
| 2-3 | Schemas, enums, added enum labels, sequences, and functions that do not read tables |
| 4 | Tables, column changes (including `SET EXPRESSION`), and non-foreign-key constraints |
| 5 | Indexes |
| 6-7 | Foreign keys, then `VALIDATE CONSTRAINT` for `NOT VALID` steps (`--online`) |
| 8 | Functions whose signature or SQL body reads a table, views (in dependency rank order), and triggers |
| 9-10 | Removed functions, sequences, and enums, then schemas |

Unchanged objects are dropped in phase 0 and recreated when PostgreSQL requires a rebuild:

- A foreign key whose referenced table drops or changes a primary key, unique constraint, or unique index.
- Check constraints and indexes on a table whose column types change or whose enum is swapped (plain unique indexes without expressions or predicates stay because foreign keys can reference them and PostgreSQL rebuilds them automatically).
- Every view, whenever any view changes, a table changes or gains a column, an enum is swapped, or a sequence or function is dropped.
- Table-reading functions, whenever any table changes or an enum is swapped.
- Triggers whose table changes or whose function is dropped.
- Generated columns on a table that changes or converts another plain column to generated, together with the table's keys, constraints, and indexes. Changing only a generated expression uses `SET EXPRESSION`, and converting a generated column to a plain column uses `DROP EXPRESSION`.

Operations that emit phase 0, 1, 9, or 10 drops carry drop hazards and classify the plan as `Destructive: true`.

## What is proved

The schema IR, the diff engine, the transition semantics `applyOp` / `applyPlan`, and the lock/hazard classifier live in Lean 4 inside [`src/model.rs`](src/model.rs) and compile to Rust via [leanfran](https://github.com/conao3/lean-leanfran). All 17 specification theorems below are proved with zero `sorry` and zero custom axioms. `WellFormed s` states that every keyed list is strictly sorted by its key, enum labels are distinct, and every table is well-formed; `parse_schema` always normalizes its output via `normalizeSchema`.

| Theorem | Statement |
|---|---|
| `applyPlan_diffSchema` | `WellFormed a → WellFormed b → applyPlan a (diffSchema a b online) = .ok b` |
| `diffSchema_self_empty` | `WellFormed s → diffSchema s s online = []` |
| `diffSchema_ordered` | `((diffSchema a b online).map opPhase).Pairwise (· ≤ ·)`: operations follow the phase table above |
| `diffSchema_drops_foreign_keys_first` | `(diffSchema a b online).take (dropForeignKeyOps a b).length = dropForeignKeyOps a b`: foreign keys are dropped before the indexes and keys they depend on |
| `planMigration_ops` | `(planMigration a b online).map PlannedStep.op = diffSchema a b online` |
| `planMigration_spec` | `(planMigration a b online).map PlannedStep.op = diffSchema a b online ∧ planMigration a b online = (diffSchema a b online).map classifyOp` |
| `destructive_op_flagged` | `isDestructiveOp op = true → (classifyOp op).hazards ≠ []` |
| `isDestructiveOp_iff_drop_phase` | `isDestructiveOp op = true ↔ (opPhase op ≤ 1 ∨ 9 ≤ opPhase op)`: exactly the drop and enum-swap phases are destructive |
| `concurrent_op_nontransactional` | `isConcurrentOp op = true → (classifyOp op).transactional = false` |
| `classifyOp_op` | `(classifyOp op).op = op` |
| `normalizeSchema_wellFormed` | `WellFormed (normalizeSchema s)` |
| `normalizeSchema_of_wellFormed` | `WellFormed s → normalizeSchema s = s` |
| `normalizeSchema_idem` | `normalizeSchema (normalizeSchema s) = normalizeSchema s` |
| `maxLockLevel_upper` | `∀ st ∈ steps, lockRank st.lockLevel ≤ lockRank (maxLockLevel steps)` |
| `maxLockLevel_upper_all` | `(steps.all fun st => decide (lockRank st.lockLevel ≤ lockRank (maxLockLevel steps))) = true` |
| `maxLockLevel_attained` | `steps ≠ [] → ∃ st ∈ steps, lockRank st.lockLevel = lockRank (maxLockLevel steps)` |
| `maxLockLevel_nil` | `maxLockLevel [] = .accessShare` |

`make audit` runs [leanassay](https://github.com/conao3/lean-leanassay) `#assay` on every Lean function called from Rust (`normalizeSchema`, `diffSchema`, `planMigration`, `isDestructiveOp`, `maxLockLevel`, `applyOp`, `applyPlan`) and fails if any mutated function body survives as a `HOLE` (passes the specifying theorems while changing an output on sampled inputs), goes untested, or times out.

### Trusted computing base and assumptions

- The Lean 4 kernel and compiler, and `leanfran`'s Lean-to-Rust translation of definitions.
- `applyOp` models keyed-collection state transitions, not PostgreSQL's full catalog dependency graph. Whether PostgreSQL accepts each intermediate step in dependency order is outside the Lean proof and is verified against real PostgreSQL 17 by the integration test suite (`pg_catalog` comparison against a fresh target build).
- The Rust frontend (`pg_query` parsing plus canonicalization of types, default names, and expressions) and the SQL renderer are tested rather than formally proved. At run time `migraft` also replays every generated plan through the verified `applyPlan` and aborts if the result does not equal the target schema.
- Column physical order is not modeled; columns are compared and sorted by name.
- Lock levels and hazards are static per-statement classifications, not runtime measurements of a live server.

### Known limitations

- Raw `pg_dump --schema-only` output is not currently supported as direct input (it includes `\restrict` meta-commands, `SELECT pg_catalog.set_config(...)`, `ALTER ... OWNER TO`, and `ALTER SEQUENCE ... OWNED BY`). Pass clean schema DDL files instead.
- `serial`, `bigserial`, and `smallserial` are supported when creating tables or adding columns, but changing an existing column's type to or from a `serial` pseudo-type is rejected with exit code `254`.
- Function bodies, view queries, and generated expressions are compared as deparsed SQL text; catalog-level dependencies are inferred statically. Changing or removing a function still fails while a column default, check constraint, or expression index calls it.
- An enum referenced by a function signature cannot be swapped (removing or reordering its labels fails in PostgreSQL).
- Views that depend on a primary key implicitly through `GROUP BY` are not tracked when that key changes.
- Rebuilds are coarse: touching any table rebuilds all views and table-reading functions, plain indexes on retyped or enum-swapped tables are rebuilt, an enum swap rewrites the table once per affected column, and generated columns are dropped and re-added whenever their table changes.
- Policies, materialized views, procedures, constraint triggers, triggers on views, `VIRTUAL` generated columns, `GENERATED ... AS IDENTITY` columns, `OWNED BY` sequences, `CREATE INDEX ... INCLUDE`, temporary or unlogged relations, functions that read views, partitioning, `EXCLUDE`, deferrable constraints, and `NOT VALID` constraints in input DDL are rejected with exit code `254`.

## Development

Toolchain: Rust edition 2024, Lean `v4.35.0`, `leanfran` `0.17.0`, PostgreSQL 17 (managed via Nix flake).

```bash
nix develop --command make check   # format, Clippy, Lean proofs, leankeel, leanfran sync, PostgreSQL 17 tests
nix develop --command make audit   # leanassay mutation audit of the theorems
nix build                          # package ./result/bin/migraft
```

The PostgreSQL integration tests run when `MIGRAFT_POSTGRES` holds an admin connection string; `tools/with-postgres.sh -- cargo test` starts an ephemeral PostgreSQL 17 server and sets it automatically. The Lean source lives in the `lean!` block of `src/model.rs`; after editing it, run `leanfran --lang rust sync` and commit the regenerated `.leanfran/rust/cache/` file and `leanfran.manifest.json`.
