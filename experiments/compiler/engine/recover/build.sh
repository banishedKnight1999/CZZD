#!/bin/sh
set -eu
cd "$(dirname "$0")"
p="${GMP_PREFIX:-/opt/homebrew/opt/gmp}"
python="${PY:-python3}"
if [ "$(uname)" = Darwin ]; then
    mode='-dynamiclib'
    dyn='-bundle -undefined dynamic_lookup'
else
    mode='-shared'
    dyn='-shared'
fi
"${CXX:-c++}" -std=c++17 -O3 -fPIC $mode determinant.cpp -I"$p/include" -L"$p/lib" -lgmp -o det8.so
"$python" -B mkcore.py
"$python" -m cython -3 r4core.pyx
"${CC:-cc}" -O3 -fPIC $dyn -I"$("$python" -c 'import sysconfig;print(sysconfig.get_path("include"))')" r4core.c -o r4core.so
