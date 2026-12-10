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

- **Lean 4 (`src/model.rs` via `leanfran::lean!`):** The dialect-independent schema IR (`Schema`, `TableDef`, `ColumnDef`, `ConstraintDef`, `IndexDef`, `EnumDef`), `MigrationOp`, `LockLevel`, `HazardSeverity`, `HazardCode`, `Hazard`, `PlannedStep`, and the functions `normalizeSchema`, `diffSchema`, `applyOp`, `applyPlan`, `classifyOp`, `planMigration`, `isDestructiveOp`, `maxLockLevel` and `opPhase`.
- **Rust (`src/`):** CLI (`cli.rs`, clap), `file://` and stdin loading, the `pg_query` DDL frontend (`parser.rs`, which returns `normalizeSchema` of its result), the PostgreSQL 17 SQL renderer (`render.rs`), plan assembly with a run-time `applyPlan` replay check (`plan.rs`), JSON/text/table output (`output.rs`), and exit codes (`error.rs`).
- Every keyed list in the IR is strictly sorted by its key (`keyLt` on `List String`). Columns are keyed by name, so column order is not modeled.
- `diffSchema` emits operations in `opPhase` order: 0 drops of constraints, indexes, tables and columns (foreign keys first); 1 drops of enums that are recreated (`dropEnum _ _ true`); 2 schema creation; 3 enum creation and `addEnumValue`; 4 table creation, column changes, constraint adds and validation; 5 index creation; 6 drops of removed enums (`dropEnum _ _ false`); 7 schema drops. Foreign keys are added after every table exists.
- `keptConstraint a b` and `keptIndex a b` decide which unchanged objects stay. An unchanged object is still dropped in phase 0 and added again when PostgreSQL would reject or rewrite it: a foreign key whose referenced table drops or changes a primary key, unique constraint or unique index (`keysChanged`), and the check constraints and indexes of a table whose column types change (`retypedTable`). Unique indexes without expressions or a predicate (`foreignKeyTarget`) stay, because a kept foreign key may depend on them and PostgreSQL rebuilds them itself.

## Theorems

All in the `lean!` block of `src/model.rs`, with no `sorry`:

- `applyPlan_diffSchema`: `WellFormed a → WellFormed b → applyPlan a (diffSchema a b online) = .ok b`
- `diffSchema_self_empty`: `WellFormed s → diffSchema s s online = []`
- `diffSchema_ordered`: `((diffSchema a b online).map opPhase).Pairwise (· ≤ ·)`
- `diffSchema_drops_foreign_keys_first`: `(diffSchema a b online).take (dropForeignKeyOps a b).length = dropForeignKeyOps a b` (PostgreSQL refuses to drop a unique index or key that a foreign key depends on)
- `planMigration_spec`, `planMigration_ops`: `planMigration` is `diffSchema` mapped through `classifyOp`
- `destructive_op_flagged`: `isDestructiveOp op = true → (classifyOp op).hazards ≠ []`
- `isDestructiveOp_iff_drop_phase`: `isDestructiveOp op = true ↔ (opPhase op ≤ 1 ∨ 6 ≤ opPhase op)`
- `concurrent_op_nontransactional`: `isConcurrentOp op = true → (classifyOp op).transactional = false`
- `classifyOp_op`: `(classifyOp op).op = op`
- `normalizeSchema_wellFormed`, `normalizeSchema_of_wellFormed`, `normalizeSchema_idem`
- `maxLockLevel_upper`, `maxLockLevel_upper_all` (the same bound as a `List.all` check), `maxLockLevel_attained`, `maxLockLevel_nil`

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
- `audit/Audit/Generators.lean` builds random schemas from small name pools and passes them through `normalizeSchema`, so generated schemas are well-formed and keys collide often.
- Lean helpers that Rust does not call (`lookup`, `insertK`, `setK`, `normK`, `editTable`, `tableStep`, the phase op builders, `keptConstraint`, `keptIndex`, `retypedTable`, `keysChanged`, `rebuildConstraint`, `foreignKeyTarget`, `opLockLevel`, `opHazardCodes`, `opObject`, `hazardMessage`, and so on) are not audited directly either; they are reached through the audited functions above. Keep Rust from calling any new Lean function without adding an `#assay` for it here.

## Testing

- `tests/cli.rs`: help at every level, `--version`, exit codes 0/252/254/255, `file://`, `file:///dev/stdin`, json/text/table output, `--online`/`--no-online`, `--debug`.
- `tests/parser_render.rs`: type canonicalization, default names and schema, unsupported statements, identifier quoting, rendering of online patterns.
- `tests/postgres_integration.rs`: with `MIGRAFT_POSTGRES` set (by `tools/with-postgres.sh`), applies every plan to temporary databases in both online modes, runs non-transactional steps in autocommit, compares `pg_catalog` against a fresh build of the target and checks that a second diff is empty. Covers a column leaving an enum that is dropped, primary keys and unique constraints replaced under kept foreign keys, column type changes under check constraints and partial or expression indexes, and unique indexes on retyped tables. Includes randomized schema pairs (32 cases) that also change those column types, enum types and primary key names.

## Commands

- Full check (format, clippy, Lean proof build, leanfran sync check, PostgreSQL tests):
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
