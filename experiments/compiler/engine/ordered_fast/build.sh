#!/bin/sh
set -eu
cd "$(dirname "$0")"
p="${FLINT_PREFIX:-/opt/homebrew/opt/flint}"
"${CXX:-c++}" -O3 -std=c++17 stream.cpp -I"$p/include" -I"${GMP_PREFIX:-/opt/homebrew/opt/gmp}/include" -I"${MPFR_PREFIX:-/opt/homebrew/opt/mpfr}/include" -I../precision -L"$p/lib" -lflint -o stream.tmp
mv stream.tmp stream
