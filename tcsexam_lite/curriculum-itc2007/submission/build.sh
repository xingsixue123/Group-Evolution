#!/bin/bash
# Builds /app/solver: the C++ SA solver of P0022 with restarts, elite run and IFS construction (ctt-sa/ctt.cpp), with the
# vendored CPSolver (Java) kept as a fallback if the C++ solver fails.
set -e
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
g++ -O2 -std=c++17 -o "$ROOT/ctt_solver" "$ROOT/ctt-sa/ctt.cpp"
mkdir -p "$ROOT/classes"
find "$ROOT/cpsolver-src" -name '*.java' | sort > "$ROOT/.sources"
javac -nowarn -encoding UTF-8 -cp "$ROOT/lib/*" -d "$ROOT/classes" @"$ROOT/.sources"
rm -f "$ROOT/.sources"
cp "$ROOT/ctt.properties" "$ROOT/classes/ctt.properties"
cat > "$ROOT/solver" <<'EOS'
#!/bin/bash
# Reads a .ctt instance on stdin, writes the timetable on stdout.
# 1) C++ solver (stops by itself well before CTT_TIME_LIMIT);
# 2) if it fails (exit code != 0), CPSolver on the remaining time.
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d 2>/dev/null)" || TMP=""
if [ -z "$TMP" ] || [ ! -d "$TMP" ]; then
  # no scratch directory available: run the C++ solver directly, no fallback
  exec "$ROOT/ctt_solver" 2>/dev/null
fi
trap 'rm -rf "$TMP"' EXIT
START=$(date +%s)
cat > "$TMP/instance.ctt"
if "$ROOT/ctt_solver" < "$TMP/instance.ctt" > "$TMP/sol.txt" 2>/dev/null; then
  cat "$TMP/sol.txt"
  exit 0
fi
LIMIT=${CTT_TIME_LIMIT:-240}
LIMIT=${LIMIT%.*}
REM=$(( LIMIT - ( $(date +%s) - START ) - 30 ))
[ "$REM" -lt 5 ] && REM=5
# external guard: on SIGTERM CPSolver's shutdown hook still writes its best timetable
timeout -s TERM -k 5 "$(( REM + 10 ))" java -Xmx2g -cp "$ROOT/classes:$ROOT/lib/*" \
  net.sf.cpsolver.itc.ItcTest ctt "$TMP/instance.ctt" "$TMP/solution.out" "$REM" 12345 1>&2
[ -s "$TMP/solution.out" ] || exit 1
cat "$TMP/solution.out"
EOS
chmod +x "$ROOT/solver"
echo "built: $ROOT/solver"
