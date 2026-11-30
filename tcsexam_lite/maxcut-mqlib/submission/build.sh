#!/bin/bash
# Build the solver (solver.cpp: reductions + simulated annealing, V-cycles or a
# tabu tail; see its header) and link the vendored MQLib archive, which is only
# used by the optional BURER2002 warm start (MAXCUT_BURERF, off by default).
set -e
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
make -C "$ROOT/mqlib" -j"$(nproc)" bin/MQLib.a
g++ -O3 -std=c++17 -I"$ROOT/mqlib/include" -o "$ROOT/solver" \
    "$ROOT"/*.cpp "$ROOT/mqlib/bin/MQLib.a" -lm
