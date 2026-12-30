#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONPATH="$PWD/compiler:$PWD/experiments${PYTHONPATH:+:$PYTHONPATH}"
export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1
export MPLCONFIGDIR="$PWD/build/matplotlib" MPLBACKEND=Agg
unset PYTHONOPTIMIZE
task="${1:-}"
if [ "$#" -gt 0 ]; then shift; fi

case "$task" in
    target)       python3 experiments/targets.py "$@" ;;
    timing)       python3 experiments/benchmark.py
                  python3 experiments/figure4.py ;;
    noise)        python3 experiments/hardware.py haar
                  python3 experiments/figure5.py ;;
    gates)        python3 experiments/hardware.py special
                  python3 experiments/endpoints.py > runs/noise/endpoints.csv ;;
    four)         python3 experiments/four/run.py table "$@" ;;
    selection|independent)
                  python3 experiments/four/run.py "$task" "$@" ;;
    blocks)       python3 experiments/blocks.py "$@" ;;
    counts)       python3 compiler/recursion/masks.py ;;
    certificates) python3 tests/regular.py ;;
    *)            echo 'Usage: sh reproduce.sh {target|timing|noise|gates|four|selection|independent|blocks|counts|certificates}' >&2
                  exit 2 ;;
esac
