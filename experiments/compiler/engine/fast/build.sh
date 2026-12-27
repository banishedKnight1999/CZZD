#!/bin/sh
set -eu
cd "$(dirname "$0")"
p="${GMP_PREFIX:-/opt/homebrew/opt/gmp}"
mode=-shared
if [ "$(uname)" = Darwin ];then mode=-dynamiclib;fi
"${CXX:-c++}" -O3 -std=c++17 -fPIC "$mode" dyad.cpp -I"$p/include" -L"$p/lib" -lgmpxx -lgmp -o dyad.tmp
mv dyad.tmp dyad.so
