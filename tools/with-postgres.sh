#!/usr/bin/env bash
# Usage: with-postgres.sh -- COMMAND...
# Starts a throwaway PostgreSQL 17 cluster on a Unix socket and runs COMMAND with
# MIGRAFT_POSTGRES set to the libpq connection string.
set -euo pipefail

if [ "${1:-}" = "--" ]; then
	shift
fi

tmp_base="${TMPDIR:-/tmp}"
if [ "${#tmp_base}" -gt 60 ]; then
	tmp_base="/tmp"
fi
dir=$(mktemp -d "${tmp_base}/migraft.XXXXXX")
trap 'pg_ctl -D "$dir/data" -m immediate stop >/dev/null 2>&1 || true; rm -rf "$dir"' EXIT
initdb -D "$dir/data" -U postgres -A trust --no-sync >/dev/null
pg_ctl -D "$dir/data" -l "$dir/log" -o "-c listen_addresses='' -c unix_socket_directories=$dir" -w start >/dev/null
MIGRAFT_POSTGRES="host=$dir user=postgres dbname=postgres" "$@"
