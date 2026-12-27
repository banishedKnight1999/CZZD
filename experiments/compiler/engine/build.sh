#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PY="${PY:-python3}"
if [ "$(uname)" = Darwin ] && command -v brew >/dev/null 2>&1; then
    export GMP_PREFIX="${GMP_PREFIX:-$(brew --prefix gmp)}"
    export MPFR_PREFIX="${MPFR_PREFIX:-$(brew --prefix mpfr)}"
    export FLINT_PREFIX="${FLINT_PREFIX:-$(brew --prefix flint)}"
else
    export GMP_PREFIX="${GMP_PREFIX:-/usr}"
    export MPFR_PREFIX="${MPFR_PREFIX:-/usr}"
    export FLINT_PREFIX="${FLINT_PREFIX:-/usr}"
fi
sh rapidbuild.sh
sh recover/build.sh
sh fast/build.sh
sh precision/build.sh
sh precision/adjbuild.sh
sh ordered_fast/build.sh
sh lbfgs/build.sh
