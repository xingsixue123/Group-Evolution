#!/bin/bash
# Rebuild the evaluation image and re-judge the final program (Linux x86-64 with Docker).
# usage: bash reproduce.sh [CPUS]
#   CPUS: four logical CPUs on four different physical cores (default 0,1,2,3). For timings comparable with ours, keep
#   the other hardware thread of each of these cores idle (see ENVIRONMENT.md).
set -euo pipefail
E=$(cd "$(dirname "$0")" && pwd)
T=$(dirname "$E")
CPUS=${1:-0,1,2,3}
TAG=${TAG:-txn-pool:0123dfb}     # image tag (the harness uses txn-pool:0123dfb)
CTX=$(mktemp -d)
trap 'rm -rf "$CTX"' EXIT
cp -a "$E/image/." "$CTX/"
mkdir -p "$CTX/app"
for f in initial_program.py txn_simulator.py workloads.py; do cp "$E/txn_eval/frozen/$f" "$CTX/app/$f"; done
cp "$E/txn_eval/TASK.md" "$CTX/app/TASK.md"
cp -a "$E/txn_eval" "$CTX/txn_eval"
# Optional: if the CORAL checkout is present, check that the frozen copies are byte-identical to it.
B="$(dirname "$T")/benchmarks/CORAL/examples/ADRS/txn_scheduling"
if [ -d "$B" ]; then
  cmp "$B/taskdata/txn_simulator.py" "$E/txn_eval/frozen/txn_simulator.py"
  cmp "$B/taskdata/workloads.py" "$E/txn_eval/frozen/workloads.py"
  cmp "$B/seed/initial_program.py" "$E/txn_eval/frozen/initial_program.py"
  echo "frozen task files: identical to $B"
fi
docker build -t "$TAG" "$CTX"
docker run --rm --network none -e TXN_EVAL_TMP=/tmp --entrypoint python3 "$TAG" -I \
  /opt/txn_eval/tests/test_txn_eval.py
sha256sum "$T/result/initial_program.py"
docker run --rm --network none --cpuset-cpus "$CPUS" --memory 16g -v "$T/result:/r:ro" \
  --entrypoint python3 "$TAG" -I -B /opt/txn_eval/txn_eval.py eval /r/initial_program.py \
  --runs 3 --gen-runs 1 --jobs 4
