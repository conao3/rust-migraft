# AGENTS.md

`migraft` (`conao3/rust-migraft`) is an offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core.

## Primary Purpose

A CLI for PostgreSQL developers to generate safe, verified migration SQL and static lock/destructive-change diagnostics from two local DDL files without starting a database.

## Stack and Layout

- Rust edition 2024 (`rustfmt.toml` `style_edition = "2024"`), Nix flake (`nixpkgs-unstable` + `flake-parts` + `treefmt-nix`).
- Lean 4 core (`leanprover/lean4:v4.35.0`) embedded via `leanfran` (`=0.17.0`) and audited via `leanassay` in `audit/`.
- PostgreSQL official parser via `pg_query` (`18.1.0`).
- CLI follows AWS CLI grammar (`<cli> <command> <subcommand> --kebab-case`, `file://` input loading, default `--output json`, PascalCase JSON keys, exit codes 0 / 252 / 254 / 255).

## Lean vs Rust Boundary

- **Lean 4 (`src/model.rs` via `leanfran::lean!`):** The dialect-independent schema IR (`Schema`, `TableDef`, `ColumnDef`, `ConstraintDef`, `IndexDef`, `EnumDef`, `SequenceDef`, `FunctionDef`, `ViewDef`, `TriggerDef`), `MigrationOp`, `LockLevel`, `HazardSeverity`, `HazardCode`, `Hazard`, `PlannedStep`, and the functions `normalizeSchema`, `diffSchema`, `applyOp`, `applyPlan`, `classifyOp`, `planMigration`, `isDestructiveOp`, `maxLockLevel` and `opPhase`.
- **Rust (`src/`):** CLI (`cli.rs`, clap), `file://` and stdin loading, the `pg_query` DDL frontend (`parser.rs` and full-field protobuf AST walker `ast.rs`, returning `normalizeSchema` of the parsed schema), the PostgreSQL 17 SQL renderer (`render.rs`), plan assembly with `serial` type-change checks and a run-time `applyPlan` replay check (`plan.rs`), JSON/text/table output (`output.rs`), and exit codes (`error.rs`).
- Every keyed list in the IR is strictly sorted by its key (`keyLt` on `List String`). Columns are keyed by name, so column order is not modeled.
- `diffSchema` concatenates 22 op lists in `opPhase` order:
  - 0: drops of foreign keys (first), triggers, views, early-dropped functions (`dropFunction _ _ _ false`), indexes, constraints, `dropColumnExpression`, columns and tables.
  - 1: `recreateEnum` (rename, create, cast columns through text, drop the old type).
  - 2: schema creation.
  - 3: enum creation, `addEnumValue`, sequences and functions with `afterTables = false`.
  - 4: table creation, column changes (`setColumnExpression` included) and non-foreign-key constraints.
  - 5: index creation.
  - 6: foreign keys.
  - 7: `validateConstraint`.
  - 8: functions with `afterTables = true`, views (in `rank` order) and triggers.
  - 9: late `dropFunction _ _ _ true`, `dropSequence`, `dropEnum`.
  - 10: schema drops.
- `keptConstraint`, `keptIndex`, `keptView`, `keptTrigger` and `functionDropped` decide which unchanged objects stay. An unchanged object is still dropped in phase 0 and added again when PostgreSQL would reject or rewrite it:
  - A foreign key whose referenced table drops or changes a primary key, unique constraint or unique index (`keysChanged`).
  - The check constraints and indexes of a table whose column types change or whose enum is swapped (`retypedTable`). Unique indexes without expressions or a predicate (`foreignKeyTarget`) stay, because a kept foreign key may depend on them and PostgreSQL rebuilds them itself.
  - All views when `viewsDisturbed` (a view changes, a table is touched or widened, an enum is swapped, a sequence or function is dropped).
  - Functions with `afterTables` when `lateDisturbed` (a table is touched or an enum is swapped), and triggers whose table is touched or whose function is dropped.
  - Generated columns for which `colReplaced` holds (the column was plain, the table changes per `tableChanged`, or another plain column becomes generated per `gainsGenerated`), together with every key, constraint and index of the table (`replacedTable`).
- The parser computes `FunctionDef.afterTables` (a type in the signature names a table, or a `BEGIN ATOMIC` / `RETURN` body reads a relation), `ViewDef.rank` (dependency depth, cycles rejected) and rejects functions that read views, so the phase order is a valid dependency order.

## Theorems

All 17 specification theorems live in the `lean!` block of `src/model.rs`, with zero `sorry` and zero custom axioms:

- `applyPlan_diffSchema`: `WellFormed a → WellFormed b → applyPlan a (diffSchema a b online) = .ok b`
- `diffSchema_self_empty`: `WellFormed s → diffSchema s s online = []`
- `diffSchema_ordered`: `((diffSchema a b online).map opPhase).Pairwise (· ≤ ·)`
- `diffSchema_drops_foreign_keys_first`: `(diffSchema a b online).take (dropForeignKeyOps a b).length = dropForeignKeyOps a b` (PostgreSQL refuses to drop a unique index or key that a foreign key depends on)
- `planMigration_ops`: `(planMigration a b online).map PlannedStep.op = diffSchema a b online`
- `planMigration_spec`: `(planMigration a b online).map PlannedStep.op = diffSchema a b online ∧ planMigration a b online = (diffSchema a b online).map classifyOp`
- `destructive_op_flagged`: `isDestructiveOp op = true → (classifyOp op).hazards ≠ []`
- `isDestructiveOp_iff_drop_phase`: `isDestructiveOp op = true ↔ (opPhase op ≤ 1 ∨ 9 ≤ opPhase op)`
- `concurrent_op_nontransactional`: `isConcurrentOp op = true → (classifyOp op).transactional = false`
- `classifyOp_op`: `(classifyOp op).op = op`
- `normalizeSchema_wellFormed`: `WellFormed (normalizeSchema s)`
- `normalizeSchema_of_wellFormed`: `WellFormed s → normalizeSchema s = s`
- `normalizeSchema_idem`: `normalizeSchema (normalizeSchema s) = normalizeSchema s`
- `maxLockLevel_upper`: `∀ st ∈ steps, lockRank st.lockLevel ≤ lockRank (maxLockLevel steps)`
- `maxLockLevel_upper_all`: `(steps.all fun st => decide (lockRank st.lockLevel ≤ lockRank (maxLockLevel steps))) = true`
- `maxLockLevel_attained`: `steps ≠ [] → ∃ st ∈ steps, lockRank st.lockLevel = lockRank (maxLockLevel steps)`
- `maxLockLevel_nil`: `maxLockLevel [] = .accessShare`

## Audit

- One file per function in `audit/Audit/` runs `#assay f using <theorems>` on every Lean function Rust calls, against the theorems that specify it:

  | Function | Theorems |
  |---|---|
  | `normalizeSchema` | `normalizeSchema_wellFormed`, `normalizeSchema_of_wellFormed`, `normalizeSchema_idem` |
  | `diffSchema` | `applyPlan_diffSchema`, `diffSchema_self_empty`, `diffSchema_ordered`, `diffSchema_drops_foreign_keys_first` |
  | `planMigration` | `planMigration_spec` |
  | `isDestructiveOp` | `destructive_op_flagged`, `isDestructiveOp_iff_drop_phase` |
  | `maxLockLevel` | `maxLockLevel_upper_all`, `maxLockLevel_attained`, `maxLockLevel_nil` |
  | `applyOp`, `applyPlan` | `applyPlan_diffSchema` |

- `using` keeps each mutant to the specifying theorems; without it every helper lemma runs on every mutant and the audit takes hours. The files set `assay.maxSize 10` and `assay.timeout 60000`.
- `classifyOp` and `opPhase` are not called from Rust and are not audited directly. `classifyOp` is a structure literal with no mutation sites and is reached through `planMigration`. `opPhase` only labels phases for `diffSchema_ordered`; any relabeling that keeps the order is equally valid, so it is a proof device and not part of the output.
- `audit/Audit/Generators.lean` builds random schemas from small name pools and passes them through `normalizeSchema`, so generated schemas are well-formed and keys collide often. When `#assay` samples `List MigrationOp`, `genList 4 genOp` supplies lists of zero to four migration operations.
- Lean helpers that Rust does not call (`lookup`, `insertK`, `setK`, `normK`, `editTable`, `tableStep`, the phase op builders, `keptConstraint`, `keptIndex`, `keptView`, `keptTrigger`, `functionDropped`, `retypedTable`, `keysChanged`, `rebuildConstraint`, `foreignKeyTarget`, `colReplaced`, `midColumn`, `opLockLevel`, `opHazardCodes`, `opObject`, `hazardMessage`, and so on) are not audited directly either; they are reached through the audited functions above. Keep Rust from calling any new Lean function without adding an `#assay` for it here.

## Testing

- `tests/cli.rs`: help at every level, `--version`, exit codes 0/252/254/255, `file://`, `file:///dev/stdin`, input-source/line diagnostics and `file://` path hints, json/text/table output (including multiline SQL compaction, control-character sanitization, East Asian display width, and narrow-column alignment), `--online`/`--no-online`, `--fail-on-destructive` and `--max-lock-level` policy gates, `serial` type-change and `serial NULL` rejection, `--debug` across all 8 object kinds for `compute-diff` and `inspect-schema`, and executable verification of `README.md` CLI examples and theorem parity.
- `tests/parser_render.rs`: type canonicalization (including lengthless `bpchar` vs `character(n)` and `serial NULL` rejection), default names and schema (`pg_class`/`pg_type` collision handling and expression-index default naming), column existence and primary-key `DROP NOT NULL` validation, `IF EXISTS` / `IF NOT EXISTS` clauses, unsupported statements with human-readable SQL names, identifier quoting and `b_expr` parenthesized default deparsing, rendering of online patterns, sequence option resolution, full-AST dependency extraction and CTE scope exclusion for functions and views, built-in `pg_catalog` triggers, and generated columns.
- `tests/postgres_integration.rs`: with `MIGRAFT_POSTGRES` set (by `tools/with-postgres.sh`), applies every plan to temporary databases in both online modes, runs non-transactional steps in autocommit, compares `pg_catalog` against a fresh build of the target and checks that a second diff is empty. Covers a column leaving an enum that is dropped, primary keys and unique constraints replaced under kept foreign keys, column type changes under check constraints and partial or expression indexes, unique indexes on retyped tables, foreign keys on unique indexes created in the same migration, enum labels removed or reordered with rows, sequences, functions, views and triggers (including `SELECT *` views over widened tables, `RETURN` and `BEGIN ATOMIC` functions, subquery views, CTE shadowing, and built-in `pg_catalog` triggers), generated columns (expression changes, plain to generated and back, dropped and retyped base columns, recreated enums), `b_expr` parenthesized defaults, lengthless `bpchar` and unnamed expression-index / cross-table constraint default names, temporary-name collision avoidance, multiline hazard comments in executable `--output text`, and CI policy gate SQL execution. Seeded tests also check that row data survives. Includes randomized schema pairs (32 cases) that also change those column types, enum types and primary key names.

## Commands

- Full check (format, Clippy, Lean proof build, leankeel proof hygiene using `leankeel.toml`, leanfran sync check, PostgreSQL tests):
  ```bash
  nix develop --command make check
  ```
- Theorem mutation audit (run locally whenever Lean functions or theorems change):
  ```bash
  nix develop --command make audit
  ```
- Package build:
  ```bash
  nix build
  ```
