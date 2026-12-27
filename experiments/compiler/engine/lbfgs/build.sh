#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$(uname)" = Darwin ];then MODE=-dynamiclib;else MODE=-shared;fi
"${CXX:-c++}" -std=c++17 -O3 -ffast-math -fPIC "$MODE" eval.cpp -o eval.so
