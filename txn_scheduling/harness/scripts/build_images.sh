#!/bin/bash
# Build the image of the transaction-scheduling task. Operator only; agents never run this.
# The image: python:3.12-slim + numpy + /app (the task's seed directory from the frozen benchmarks/CORAL @ 0123dfb,
# examples/ADRS/txn_scheduling/seed, plus TASK.md) + /opt/txn_eval (the trusted evaluator, its frozen copies and its tests).
set -euo pipefail
C=$(cd "$(dirname "$0")/.." && pwd)
SF=__GE_ROOT__
B=$SF/benchmarks/CORAL/examples/ADRS/txn_scheduling
mkdir -p "$SF/.envs/tmp" "$C/logs"
CTX=$(mktemp -d "$SF/.envs/tmp/t82-build.XXXXXX")
trap 'chmod -R u+w "$CTX" 2>/dev/null; rm -rf "$CTX"' EXIT
cp -a "$C/image/docker/." "$CTX/"
mkdir -p "$CTX/app" "$CTX/txn_eval/frozen" "$CTX/txn_eval/tests"
for f in initial_program.py txn_simulator.py workloads.py; do cp "$B/seed/$f" "$CTX/app/$f"; done
cp "$C/txn_eval/TASK.md" "$CTX/app/TASK.md"
cp "$C/txn_eval/txn_eval.py" "$CTX/txn_eval/"
cp "$C/txn_eval/frozen/"*.py "$CTX/txn_eval/frozen/"
cp "$C/txn_eval/tests/test_txn_eval.py" "$CTX/txn_eval/tests/"
cmp "$B/taskdata/txn_simulator.py" "$CTX/txn_eval/frozen/txn_simulator.py"
cmp "$B/taskdata/workloads.py" "$CTX/txn_eval/frozen/workloads.py"
cmp "$B/seed/initial_program.py" "$CTX/txn_eval/frozen/initial_program.py"
cmp "$B/seed/txn_simulator.py" "$B/taskdata/txn_simulator.py"
cmp "$B/seed/workloads.py" "$B/taskdata/workloads.py"
chmod -R u+w "$CTX"
docker build --build-arg AGENT_UID="$(id -u)" --build-arg AGENT_GID="$(getent group docker | cut -d: -f3)" \
  -t txn-pool:0123dfb "$CTX" 2>&1 | tee "$C/logs/build_pool_image.log"
docker run --rm --network none --entrypoint python3 txn-pool:0123dfb -I /opt/txn_eval/txn_eval.py eval \
  /app/initial_program.py --seed-list 1,2 --jobs 2 | tee "$C/logs/image_selfcheck.log"
docker run --rm --network none -e TXN_EVAL_TMP=/tmp --entrypoint python3 txn-pool:0123dfb -I \
  /opt/txn_eval/tests/test_txn_eval.py 2>&1 | tail -4 | tee -a "$C/logs/image_selfcheck.log"
python3 -I "$SF/tools/benchmark_freeze.py" verify
