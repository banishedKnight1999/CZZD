#!/bin/sh
set -eu
cd "$(dirname "$0")"
"${CXX:-c++}" -std=c++17 -ffp-contract=fast -O3 -fPIC -shared ray.cpp -o ray.so
