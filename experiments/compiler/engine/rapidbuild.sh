#!/bin/sh
set -eu
cd "$(dirname "$0")"
p="${GMP_PREFIX:-/opt/homebrew/opt/gmp}"
"${CXX:-c++}" -std=c++17 -O3 -I"$p/include" rapidproxy.cpp -L"$p/lib" -lgmpxx -lgmp -o rapidproxy_gmp
