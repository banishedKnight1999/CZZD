#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build

if [ "$(uname)" = Darwin ] && command -v brew >/dev/null 2>&1; then
    opt="$(brew --prefix)/opt"
    gmp="${GMP_PREFIX:-$opt/gmp}"
    flint="${FLINT_PREFIX:-$opt/flint}"
    mpfr="${MPFR_PREFIX:-$opt/mpfr}"
else
    gmp="${GMP_PREFIX:-/usr}"
    flint="${FLINT_PREFIX:-/usr}"
    mpfr="${MPFR_PREFIX:-/usr}"
fi
cxx="${CXX:-c++}"
compile_executable() {
    "$cxx" -std=c++17 -O3 -ffp-contract=off -fno-fast-math \
        -Wall -Wextra -Wno-unused-function -fPIC \
        -I"$gmp/include" -I"$flint/include" -I"$mpfr/include" \
        -L"$gmp/lib" -L"$flint/lib" -L"$mpfr/lib" \
        "$@" -lflint -lmpfr -lgmpxx -lgmp
}
compile_executable compiler/src/compiler.cpp -o build/compile8
compile_executable compiler/recursion/check.cpp -o build/check-tree
compile_executable experiments/lbfgs/validate.cpp -o build/angle-test
"$cxx" -std=c++17 -O3 -ffast-math -fPIC -shared experiments/lbfgs/eval.cpp -o build/eval.so
"$cxx" -std=c++17 -O3 -ffp-contract=fast -fPIC -shared experiments/ray.cpp -o build/ray.so
