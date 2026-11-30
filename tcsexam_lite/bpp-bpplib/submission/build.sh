#!/bin/bash
# Build the solver: all top-level *.cpp in this directory (solver.cpp includes cg.h), with threads.
set -e
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
g++ -O3 -std=c++17 -pthread -o "$ROOT/solver" "$ROOT"/*.cpp
