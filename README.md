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
  <a href="#quick-start">Quick start</a> |
  <a href="#before-and-after">Before and after</a> |
  <a href="#key-capabilities">Capabilities</a> |
  <a href="#usage">Usage</a> |
  <a href="#documentation">Docs</a> |
  <a href="#development">Development</a> |
  <a href="https://crates.io/crates/migraft">crates.io</a>
</p>

# migraft

Schema changes are often written twice: once in the desired DDL and once in a hand-written migration that can drift, block writes with `CREATE INDEX`, scan tables under `ACCESS EXCLUSIVE` on `SET NOT NULL`, or silently drop data. **migraft** diffs two local PostgreSQL 17 DDL files offline using a Lean 4 verified diff core, emits executable migration SQL, and reports static lock levels, transactionality, and destructive hazards before deploy.

## Quick start

```bash
cargo install migraft
# or run directly with Nix:
nix run github:conao3/rust-migraft -- --version
```

Compute an online migration plan from two DDL files:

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

With `--output json` (default), `migraft` returns structured `Summary` (`StatementCount`, `HazardCount`, `MaxLockLevel`, `Destructive`) and per-statement `LockLevel`, `Transactional`, and `Hazards` diagnostics.

## Key capabilities

- **Offline PostgreSQL 17 diffing**: Parses schemas, enums, tables, columns, generated columns, constraints, indexes, sequences, functions, views, and triggers without starting a live database.
- **Online DDL patterns (`--online`)**: Rewrites `CREATE INDEX` to `CONCURRENTLY` and validates `SET NOT NULL` via `CHECK (...) NOT VALID` + `VALIDATE CONSTRAINT` (`SHARE UPDATE EXCLUSIVE`) so the final metadata lock stays brief.
- **CI policy gates**: Enforce `--fail-on-destructive` and `--max-lock-level LEVEL` in CI; policy violations print the reason to stderr and exit with `254`.
- **11-phase dependency ordering**: Drops foreign keys first, handles enum swaps and view/trigger/function rebuilds safely, and replays every plan at runtime against the target schema.
- **Lean 4 verified diff core**: The schema IR, diff engine, transition semantics (`applyPlan`), and lock/hazard classifier live in Lean 4 (`src/model.rs`) with 17 specification theorems compiled to Rust via [leanfran](https://github.com/conao3/lean-leanfran).

## Usage

```bash
# Diff against the previous Git revision
git show HEAD~1:schema.sql | migraft migration compute-diff \
  --from file:///dev/stdin --to file://schema.sql --online --output text

# Inspect a single schema as a table
migraft migration inspect-schema --source file://after.sql --output table
```

| Option | Meaning |
| --- | --- |
| `--from`, `--to`, `--source` | DDL text, `file://path`, or `file:///dev/stdin` |
| `--dialect` | `postgres` (the only dialect) |
| `--online` / `--no-online` | Online DDL patterns (`CONCURRENTLY`, `NOT VALID` + `VALIDATE`; default `--no-online`) |
| `--output json\|text\|table` | Output format (default `json`); `text` emits executable SQL |
| `--fail-on-destructive` | Exit `254` if any operation is classified as destructive |
| `--max-lock-level LEVEL` | Exit `254` if modeled lock exceeds `LEVEL` (`access-share` through `access-exclusive`) |
| `--debug` | Print parsed object counts and replayed plan to stderr |

Exit codes: `0` success, `252` CLI grammar error, `254` DDL/schema/policy failure, `255` I/O or internal error.

## Documentation

- [CLI policy gates, supported DDL, 11-phase ordering, and known limitations](docs/reference.md)
- [Lean 4 proofs, leanassay audit, and trusted computing base](docs/proofs.md)

## Development

Toolchain: Rust edition 2024, Lean `v4.35.0`, `leanfran` `0.17.0`, PostgreSQL 17 (managed via Nix flake).

```bash
nix develop --command make check   # format, Clippy, Lean proofs, leankeel, leanfran sync, PostgreSQL 17 tests
nix develop --command make audit   # leanassay mutation audit of the theorems
nix build                          # package ./result/bin/migraft
```

After editing the `lean!` block in `src/model.rs`, run `leanfran --lang rust sync` and commit `.leanfran/rust/cache/` and `leanfran.manifest.json`.

## License

Apache-2.0. See [LICENSE](LICENSE).
