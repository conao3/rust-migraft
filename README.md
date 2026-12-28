<p align="center"><img src="docs/assets/banner.png" alt="migraft: Offline DDL-to-migration SQL generator with static lock checks and a Lean 4 verified core" width="880"></p>
<p align="center"><strong>Offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core</strong></p>
<p align="center"><a href="https://crates.io/crates/migraft"><img src="https://img.shields.io/crates/v/migraft" alt="crates.io"></a> <a href="https://github.com/conao3/rust-migraft/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/conao3/rust-migraft/ci.yml?branch=master" alt="CI"></a> <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/rust-migraft" alt="License: Apache-2.0"></a> <a href="https://github.com/conao3/rust-migraft/stargazers"><img src="https://img.shields.io/github/stars/conao3/rust-migraft?style=flat" alt="GitHub stars"></a></p>
<p align="center"><a href="#quick-start">Quick start</a> | <a href="#before-and-after">Before and after</a> | <a href="#capabilities">Capabilities</a> | <a href="#license">License</a></p>
<h1>migraft</h1>

Writing PostgreSQL migrations by hand makes it easy to introduce table-blocking locks or accidental data loss, while live schema diff tools require spinning up a database in CI. `migraft` reads two PostgreSQL DDL files offline, generates migration SQL, and flags PostgreSQL 17 lock and data-loss hazards statically. Its core schema diff logic is formally verified in Lean 4 and compiled into `src/model.rs`.

## Quick start

```bash
# Install from crates.io (0.2.1)
cargo install migraft

# Or run directly with Nix
nix run github:conao3/rust-migraft -- --version
```

Compute a migration between two schema files:

```bash
migraft migration compute-diff --from file://old.sql --to file://new.sql
```

## Before and after

`old.sql`:

```sql
CREATE TABLE users (
  id BIGINT PRIMARY KEY,
  email TEXT
);
```

`new.sql`:

```sql
CREATE TABLE users (
  id BIGINT PRIMARY KEY,
  email TEXT NOT NULL,
  created_at TIMESTAMPTZ DEFAULT now()
);
CREATE INDEX idx_users_email ON users (email);
```

Running `migraft migration compute-diff --from file://old.sql --to file://new.sql --output text` produces executable migration SQL together with static PostgreSQL 17 hazard diagnostics:

```sql
ALTER TABLE public.users ADD COLUMN created_at timestamp with time zone DEFAULT now();

-- [NotNullRequiresBackfill] public.users.email: SET NOT NULL fails while the column holds NULL values; backfill them first.
-- [ConstraintValidationLock] public.users.email: Validates every row while holding the lock; use --online to validate separately.
ALTER TABLE public.users ALTER COLUMN email SET NOT NULL;

-- [BlockingIndexBuild] public.idx_users_email: Builds the index while blocking writes; use --online for CREATE INDEX CONCURRENTLY.
CREATE INDEX idx_users_email ON public.users USING btree (email);
```

| Statement | Static PostgreSQL 17 check |
| --- | --- |
| `ALTER TABLE public.users ALTER COLUMN email SET NOT NULL` | Warns that `SET NOT NULL` acquires `ACCESS EXCLUSIVE` and scans the table |
| `CREATE INDEX idx_users_email ON public.users (email)` | Warns that plain `CREATE INDEX` blocks writes on `users` |
| `DROP TABLE` / `DROP COLUMN` | Flags destructive operations that remove stored data |

## Capabilities

- **Offline DDL diffing**: Computes migration SQL directly from two `.sql` schema files with zero database connection required.
- **PostgreSQL 17 static lock and hazard checks**: Detects write-blocking `CREATE INDEX`, `ACCESS EXCLUSIVE` locks on `SET NOT NULL`, and destructive drop statements before deployment.
- **Lean 4 verified diff core**: Models schema transformations in Lean 4 and compiles the verified core into `src/model.rs`.
- **Single-binary CLI**: Fits directly into local pre-commit checks, code reviews, and CI pipelines.

## Documentation

- [CLI policy gates, supported DDL, 11-phase ordering, and known limitations](docs/reference.md)
- [Lean 4 proofs, leanassay audit, and trusted computing base](docs/proofs.md)

## License

Licensed under the [Apache License, Version 2.0](LICENSE). Copyright `conao3`.
