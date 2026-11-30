#!/bin/bash
# Kernel replay of every module listed in $1 with the trusted checker, $3 processes in parallel.
# Run inside the Lean container, cwd /workspace. One result file per module in $2/<module>.out:
#   line 1: module, exit code, wall seconds; then the checker's output (stdout+stderr).
# usage: bash replay_all.sh <modules.txt> <outdir> <parallelism>
mods=$1; out=$2; par=${3:-4}
mkdir -p "$out"
one() {
  m=$1; out=$2
  s=$(date +%s%N)
  r=$(lake env lean --run /check/TrustedCheck.lean --replay "$m" 2>&1); ec=$?
  e=$(date +%s%N)
  { printf '%s\t%s\t%s\n' "$m" "$ec" "$(( (e - s) / 1000000 ))ms"; printf '%s\n' "$r"; } > "$out/$m.out"
}
export -f one
xargs -a "$mods" -P "$par" -I{} bash -c 'one "$@"' _ {} "$out"
echo "replay_all done: $(ls "$out" | wc -l) result files"
