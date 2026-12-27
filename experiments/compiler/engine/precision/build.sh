#!/bin/sh
set -eu
cd "$(dirname "$0")"
p="${FLINT_PREFIX:-/opt/homebrew/opt/flint}"
"${CXX:-c++}" -O3 -std=c++17 normarb.cpp -I"$p/include" -I"${GMP_PREFIX:-/opt/homebrew/opt/gmp}/include" -I"${MPFR_PREFIX:-/opt/homebrew/opt/mpfr}/include" -L"$p/lib" -lflint -o normarb
