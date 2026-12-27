# Reference: Policy Gates, Supported DDL, Phases, and Limitations

## CI Policy Gates

`--fail-on-destructive` and `--max-lock-level` apply to `migration compute-diff`. On rejection, `migraft` explains what exceeded the policy on stderr, writes nothing to stdout, and exits with `254`. Empty plans pass both gates, and a lock equal to the configured maximum passes.

Lock levels from weakest to strongest:

1. `access-share`
2. `row-share`
3. `row-exclusive`
4. `share-update-exclusive`
5. `share`
6. `share-row-exclusive`
7. `exclusive`
8. `access-exclusive`

Because PostgreSQL takes `ACCESS EXCLUSIVE` for almost all `ALTER TABLE` steps, `--max-lock-level share-update-exclusive` allows non-blocking index builds (`--online`) while rejecting blocking index builds or `ALTER TABLE` migrations:

```bash
# Passes (exit 0): online index creation requires at most SHARE UPDATE EXCLUSIVE
migraft migration compute-diff \
  --from "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL);" \
  --to "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL); CREATE INDEX users_email_idx ON users (email);" \
  --online --fail-on-destructive --max-lock-level share-update-exclusive --output text

# Rejected (exit 254): plain CREATE INDEX requires SHARE
migraft migration compute-diff \
  --from "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL);" \
  --to "CREATE TABLE users (id bigint PRIMARY KEY, email text NOT NULL); CREATE INDEX users_email_idx ON users (email);" \
  --fail-on-destructive --max-lock-level share-update-exclusive --output text
```

## Supported DDL

- `CREATE SCHEMA [IF NOT EXISTS]` and `CREATE TYPE ... AS ENUM`.
- `CREATE TABLE [IF NOT EXISTS]` with columns, defaults, `NOT NULL`, `GENERATED ALWAYS AS (...) STORED`, and primary key, unique, foreign key, and check constraints.
- `ALTER TABLE [IF EXISTS] ... ADD CONSTRAINT` / `ADD COLUMN [IF NOT EXISTS]` / `ALTER COLUMN ... SET DEFAULT | DROP DEFAULT | SET NOT NULL | DROP NOT NULL`.
- `CREATE [UNIQUE] INDEX [CONCURRENTLY] [IF NOT EXISTS]` with expressions and partial predicates.
- `CREATE SEQUENCE [IF NOT EXISTS]` (every option resolves to its effective value so omitted and explicit defaults compare equal).
- `CREATE [OR REPLACE] FUNCTION`, `CREATE [OR REPLACE] [RECURSIVE] VIEW`, and `CREATE [OR REPLACE] TRIGGER` on tables (including PostgreSQL built-in `pg_catalog` trigger functions such as `tsvector_update_trigger` and `suppress_redundant_updates_trigger`).

Unnamed constraints and indexes receive PostgreSQL 17 default names across the schema's `pg_class` namespace, and unqualified object names default to `public`. Temporary check constraints for online `SET NOT NULL` and temporary enum names avoid collisions with existing objects in either input schema.

## 11-Phase Ordering and Rebuild Rules

`migraft` orders generated operations across phases `0` through `10`:

| Phase | Statements |
| --- | --- |
| 0 | Drops: foreign keys first, then triggers, views, functions that must be dropped before tables change, indexes, constraints, `DROP EXPRESSION`, columns, and tables |
| 1 | Enums that lose or reorder labels are swapped: rename old type, create new type, cast surviving columns through `text`, drop old type |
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

Operations emitting phase 0, 1, 9, or 10 drops carry drop hazards and set `Destructive: true`.

## Known Limitations

- Raw `pg_dump --schema-only` output is not supported directly (it includes `\restrict` meta-commands, `SELECT pg_catalog.set_config(...)`, `ALTER ... OWNER TO`, and `ALTER SEQUENCE ... OWNED BY`). Pass clean schema DDL files instead.
- `serial`, `bigserial`, and `smallserial` are supported when creating tables or adding columns, while changing an existing column's type to or from a `serial` pseudo-type is rejected with exit code `254`.
- Function bodies, view queries, and generated expressions are compared as deparsed SQL text; catalog-level dependencies are inferred statically.
- An enum referenced by a function signature cannot be swapped.
- Views depending implicitly on a primary key via `GROUP BY` are not tracked when that key changes.
- Rebuilds are coarse: touching any table rebuilds all views and table-reading functions; plain indexes on retyped or enum-swapped tables are rebuilt; enum swaps rewrite the table once per affected column; generated columns are dropped and re-added whenever their table changes.
- Policies, materialized views, procedures, constraint triggers, triggers on views, `VIRTUAL` generated columns, `GENERATED ... AS IDENTITY`, `OWNED BY` sequences, `CREATE INDEX ... INCLUDE`, temporary or unlogged relations, functions reading views, partitioning, `EXCLUDE`, deferrable constraints, and `NOT VALID` constraints in input DDL are rejected with exit code `254`.

## Ephemeral PostgreSQL Testing

PostgreSQL integration tests run when `MIGRAFT_POSTGRES` holds an admin connection string. Use `tools/with-postgres.sh -- cargo test` to start an ephemeral PostgreSQL 17 server automatically.
