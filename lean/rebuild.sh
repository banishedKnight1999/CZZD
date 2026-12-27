#!/bin/sh
# From the locked dependencies, compile all project modules in an empty directory.
set -eu
cd "$(dirname "$0")"
export SU8_WORKERS="${SU8_WORKERS:-3}"
export SU8_AUDIT_DIR="$PWD/rebuilt/audit"
export SU8_KEEP_OLEAN="$PWD/rebuilt/compiled"
mkdir -p "$SU8_AUDIT_DIR"
if [ "${1:-}" != --prepared ]; then
    lake exe cache get
fi
lake env python3 -Bu verify.py
