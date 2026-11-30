#!/bin/bash
# Build the images of quantum-crypto-algorithmica. Operator only; agents never run this.
# Needs the official Lean base image tcsexam-lean-base:4.33.0-rc1-5b3f719 for the Lean tracks.
set -euo pipefail
C=$(cd "$(dirname "$0")/.." && pwd)
SF=__GE_ROOT__
B=$SF/benchmarks/TCSExam
mkdir -p "$SF/.envs/tmp" "$C/logs"
CTX=$(mktemp -d "$SF/.envs/tmp/t504-build.XXXXXX")
trap 'chmod -R u+w "$CTX" 2>/dev/null; rm -rf "$CTX"' EXIT   # the copies of the frozen files are read-only
# 1. The task's development image: the task's environment/ (a verbatim copy) on the official Lean base.
mkdir -p "$CTX/env" && cp -a "$B/tasks/theorem/quantum-crypto-algorithmica/environment/." "$CTX/env/"
docker build --build-arg TCSEXAM_LEAN_BASE=tcsexam-lean-base:4.33.0-rc1-5b3f719 -t tcsexam-dev-theorem-quantum-crypto-algorithmica:2195a1c "$CTX/env" 2>&1 | tee "$C/logs/build_dev.log"
# 2. The official verifier image: the task's tests/ (EXPERIMENTER ONLY: copied into a temporary build context that is
#    deleted on exit; never mounted into an agent container).
mkdir -p "$CTX/tests" && cp -a "$B/tasks/theorem/quantum-crypto-algorithmica/tests/." "$CTX/tests/"
docker build --build-arg TCSEXAM_DEVELOPMENT_IMAGE=tcsexam-dev-theorem-quantum-crypto-algorithmica:2195a1c -t tcsexam-verifier-theorem-quantum-crypto-algorithmica:2195a1c "$CTX/tests" 2>&1 \
  | tee "$C/logs/build_verifier.log"

# 3. The agents' and the gate's image: the development image plus the harness tools (image/docker/).
docker build --build-arg DEV_IMAGE=tcsexam-dev-theorem-quantum-crypto-algorithmica:2195a1c -t tcsexam-pool-forrelation:2195a1c "$C/image/docker" 2>&1 | tee "$C/logs/build_pool_image.log"
python3 -I "$SF/tools/benchmark_freeze.py" verify
