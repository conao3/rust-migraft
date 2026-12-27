# Lean 4 Proofs and Trusted Computing Base

The schema IR, diff engine, transition semantics (`applyOp` / `applyPlan`), and lock/hazard classifier live in Lean 4 inside [`src/model.rs`](../src/model.rs) and compile to Rust via [leanfran](https://github.com/conao3/lean-leanfran).

`WellFormed s` states that every keyed list is strictly sorted by its key, enum labels are distinct, and every table is well-formed. `parse_schema` always normalizes its output via `normalizeSchema`.

## Specification Theorems

| Theorem | Statement |
| --- | --- |
| `applyPlan_diffSchema` | `WellFormed a -> WellFormed b -> applyPlan a (diffSchema a b online) = .ok b` |
| `diffSchema_self_empty` | `WellFormed s -> diffSchema s s online = []` |
| `diffSchema_ordered` | `((diffSchema a b online).map opPhase).Pairwise (fun x y => x <= y)` |
| `diffSchema_drops_foreign_keys_first` | `(diffSchema a b online).take (dropForeignKeyOps a b).length = dropForeignKeyOps a b` |
| `planMigration_ops` | `(planMigration a b online).map PlannedStep.op = diffSchema a b online` |
| `planMigration_spec` | `(planMigration a b online).map PlannedStep.op = diffSchema a b online /\ planMigration a b online = (diffSchema a b online).map classifyOp` |
| `destructive_op_flagged` | `isDestructiveOp op = true -> (classifyOp op).hazards != []` |
| `isDestructiveOp_iff_drop_phase` | `isDestructiveOp op = true <-> (opPhase op <= 1 \/ 9 <= opPhase op)` |
| `concurrent_op_nontransactional` | `isConcurrentOp op = true -> (classifyOp op).transactional = false` |
| `classifyOp_op` | `(classifyOp op).op = op` |
| `normalizeSchema_wellFormed` | `WellFormed (normalizeSchema s)` |
| `normalizeSchema_of_wellFormed` | `WellFormed s -> normalizeSchema s = s` |
| `normalizeSchema_idem` | `normalizeSchema (normalizeSchema s) = normalizeSchema s` |
| `maxLockLevel_upper` | `forall st in steps, lockRank st.lockLevel <= lockRank (maxLockLevel steps)` |
| `maxLockLevel_upper_all` | `(steps.all fun st => decide (lockRank st.lockLevel <= lockRank (maxLockLevel steps))) = true` |
| `maxLockLevel_attained` | `steps != [] -> exists st in steps, lockRank st.lockLevel = lockRank (maxLockLevel steps)` |
| `maxLockLevel_nil` | `maxLockLevel [] = .accessShare` |

## Mutation Audit (`leanassay`)

`make audit` runs [leanassay](https://github.com/conao3/lean-leanassay) `#assay` on every Lean function called from Rust (`normalizeSchema`, `diffSchema`, `planMigration`, `isDestructiveOp`, `maxLockLevel`, `applyOp`, `applyPlan`) and fails if any mutated body survives as a `HOLE`, goes untested, or times out.

## Trusted Computing Base and Assumptions

- The Lean 4 kernel and compiler, and `leanfran`'s Lean-to-Rust translation of definitions.
- `applyOp` models keyed-collection state transitions rather than PostgreSQL's full catalog dependency graph. Whether PostgreSQL accepts each intermediate step in dependency order is verified against real PostgreSQL 17 by the integration test suite (`pg_catalog` comparison against a fresh target build).
- The Rust frontend (`pg_query` parsing plus canonicalization of types, default names, and expressions) and the SQL renderer are verified by tests. At run time, `migraft` replays every generated plan through the verified `applyPlan` and aborts if the result does not equal the target schema.
- Column physical order is not modeled; columns are compared and sorted by name.
- Lock levels and hazards are static per-statement classifications rather than live server measurements.
