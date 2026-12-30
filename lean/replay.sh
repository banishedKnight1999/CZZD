#!/bin/sh
# Recheck the statements and replay the modules built by rebuild.sh.
set -eu
cd "$(dirname "$0")"
if [ ! -f rebuilt/compiled/SU8.olean ]; then
    echo 'Run sh rebuild.sh before replaying the proof.' >&2
    exit 1
fi
lake env sh -ec '
    export LEAN_PATH="$PWD/rebuilt/compiled:$LEAN_PATH"
    lean -s65536 -DwarningAsError=true CheckCoverage.lean
    lean -s131072 -DwarningAsError=true Audit.lean
    lean -s131072 -DwarningAsError=true --run Replay.lean
'
