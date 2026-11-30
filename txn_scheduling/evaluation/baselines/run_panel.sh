#!/bin/bash
# Rerun the panel: each program 10 times on the official workloads with the run's evaluator (600 s per run).
# Run fetch.sh first. Each group runs 4 runs at a time on 4 logical CPUs; choose CPUs on different physical cores and
# keep their other hardware threads idle (we used 8-11 for ours and 0-3 for the public programs on a 12-core,
# 24-thread machine; ../ENVIRONMENT.md).
set -euo pipefail
B=$(cd "$(dirname "$0")" && pwd)
T=$(dirname "$(dirname "$B")")
OURS_CPUS=${OURS_CPUS:-8,9,10,11}
PUB_CPUS=${PUB_CPUS:-0,1,2,3}
TAG=${TAG:-txn-pool:0123dfb}
mkdir -p "$B/outputs.new"
run() {  # name cpuset mount files...
  local name=$1 cs=$2 mnt=$3; shift 3
  docker run --rm --name "txn-panel-$name" --network none --user "$(id -u):$(id -g)" --cpuset-cpus "$cs" --memory 12g \
    -e PYTHONDONTWRITEBYTECODE=1 -v "$mnt:/p:ro" --entrypoint python3 "$TAG" -I -B \
    /opt/txn_eval/txn_eval.py eval "$@" --runs 10 --original --jobs 4 > "$B/outputs.new/$name.txt" 2>&1 || true
  echo "$name done"
}
run ours_P0006 "$OURS_CPUS" "$T/result" /p/initial_program.P0006_v2.py &
run public "$PUB_CPUS" "$B/programs" /p/pub_levi.py /p/pub_openevolve.py /p/pub_gepa.py /p/pub_shinkaevolve.py &
wait
docker run --rm --network none --cpuset-cpus "$OURS_CPUS" --memory 12g --entrypoint python3 "$TAG" -I -B \
  /opt/txn_eval/txn_eval.py eval /opt/txn_eval/frozen/initial_program.py --runs 10 --original --jobs 4 \
  > "$B/outputs.new/seed.txt" 2>&1
echo "outputs in $B/outputs.new/"
