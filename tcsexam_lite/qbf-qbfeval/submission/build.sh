#!/bin/bash
# Build Qute (P0002's in-memory trimmed proof + --time-limit; plus --force-phases and a binary-clause
# propagation fast path), the 2QBF counterexample search (qbf2/), P0051's q3 CEGAR + proof lifting (q2qbf/,
# used for prefixes other than forall-exists), and emit /app/solver (portfolio.sh).
set -e
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT/qute"
rm -rf build
cmake -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j4
cp qute "$ROOT/qute-bin"
cd "$ROOT/qbf2"
g++ -O2 -std=c++17 -fpermissive -w -D__STDC_FORMAT_MACROS -D__STDC_LIMIT_MACROS -I"$ROOT/qute/minisat" \
  -o "$ROOT/cegar2qbf-bin" cegar.cc "$ROOT/qute/minisat/minisat/core/Solver.cc" "$ROOT/qute/minisat/minisat/utils/System.cc"
cd "$ROOT/q2qbf"
MS="minisat/core/Solver.cc minisat/utils/System.cc minisat/utils/Options.cc"
g++ -O2 -std=c++14 -I. -o q3 q3.cc $MS
g++ -O2 -std=c++14 -o lift lift.cc
cp "$ROOT/portfolio.sh" "$ROOT/solver"
chmod +x "$ROOT/solver"
