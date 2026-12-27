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
migraft migration compute-diff --from old.sql --to new.sql
```

## Before and after

Given `old.sql` and `new.sql`:

```sql
-- old.sql
CREATE TABLE users (
  id BIGINT PRIMARY KEY,
  email TEXT
);

-- new.sql
CREATE TABLE users (
  id BIGINT PRIMARY KEY,
  email TEXT NOT NULL,
  created_at TIMESTAMPTZ DEFAULT now()
);
CREATE INDEX idx_users_email ON users (email);
```

Running `migraft migration compute-diff --from old.sql --to new.sql` produces the migration statements together with static PostgreSQL 17 hazard diagnostics:

```sql
ALTER TABLE users ADD COLUMN created_at TIMESTAMPTZ DEFAULT now();
ALTER TABLE users ALTER COLUMN email SET NOT NULL;
CREATE INDEX idx_users_email ON users (email);
```

| Statement | Static PostgreSQL 17 check |
| --- | --- |
| `ALTER TABLE users ALTER COLUMN email SET NOT NULL` | Warns that `SET NOT NULL` acquires `ACCESS EXCLUSIVE` and scans the table |
| `CREATE INDEX idx_users_email ON users (email)` | Warns that plain `CREATE INDEX` blocks writes on `users` |
| `DROP TABLE` / `DROP COLUMN` | Flags destructive operations that remove stored data |

## Capabilities

- **Offline DDL diffing**: Computes migration SQL directly from two `.sql` schema files with zero database connection required.
- **PostgreSQL 17 static lock and hazard checks**: Detects write-blocking `CREATE INDEX`, `ACCESS EXCLUSIVE` locks on `SET NOT NULL`, and destructive drop statements before deployment.
- **Lean 4 verified diff core**: Models schema transformations in Lean 4 and compiles the verified core into `src/model.rs`.
- **Single-binary CLI**: Fits directly into local pre-commit checks, code reviews, and CI pipelines.

## License

Licensed under the [Apache License, Version 2.0](LICENSE). Copyright `conao3`.
