#!/bin/sh
# Replay the proof using the modules built by rebuild.sh.
set -eu
cd "$(dirname "$0")"
if [ ! -f rebuilt/compiled/SU8/PhysicalCoverage.olean ]; then
    echo 'Run sh rebuild.sh before replaying the proof.' >&2
    exit 1
fi
lake env sh -ec '
    export LEAN_PATH="$PWD/rebuilt/compiled:$LEAN_PATH"
    lean -DwarningAsError=true CheckCoverage.lean
    lean -DwarningAsError=true --run Replay.lean
'
