#!/bin/bash
# Build the images of evasiveness-graph-properties. Operator only; agents never run this.
# Needs the official Lean base image tcsexam-lean-base:4.33.0-rc1-5b3f719 for the Lean tracks.
set -euo pipefail
C=$(cd "$(dirname "$0")/.." && pwd)
SF=__GE_ROOT__
B=$SF/benchmarks/TCSExam
mkdir -p "$SF/.envs/tmp" "$C/logs"
CTX=$(mktemp -d "$SF/.envs/tmp/t517-build.XXXXXX")
trap 'chmod -R u+w "$CTX" 2>/dev/null; rm -rf "$CTX"' EXIT   # the copies of the frozen files are read-only
# 1. The task's development image: the task's environment/ (a verbatim copy) on the official Lean base.
mkdir -p "$CTX/env" && cp -a "$B/tasks/open/evasiveness-graph-properties/environment/." "$CTX/env/"
docker build --build-arg TCSEXAM_LEAN_BASE=tcsexam-lean-base:4.33.0-rc1-5b3f719 -t tcsexam-dev-open-evasiveness-graph-properties:2195a1c "$CTX/env" 2>&1 | tee "$C/logs/build_dev.log"
# 2. The official verifier image: the task's tests/ (EXPERIMENTER ONLY: copied into a temporary build context that is
#    deleted on exit; never mounted into an agent container).
mkdir -p "$CTX/tests" && cp -a "$B/tasks/open/evasiveness-graph-properties/tests/." "$CTX/tests/"
docker build --build-arg TCSEXAM_DEVELOPMENT_IMAGE=tcsexam-dev-open-evasiveness-graph-properties:2195a1c -t tcsexam-verifier-open-evasiveness-graph-properties:2195a1c "$CTX/tests" 2>&1 \
  | tee "$C/logs/build_verifier.log"
# 2b. The blacklist proxy (scripts/net.sh, scripts/mitm_blacklist.py), shared by the
#     construction experiments.
docker image inspect gevo-mitm:11.0.2 >/dev/null 2>&1 || docker build -t gevo-mitm:11.0.2 "$C/image/mitm" 2>&1 | tee "$C/logs/build_mitm.log"

# 3. The agents' and the gate's image: the development image plus the harness tools (image/docker/).
docker build --build-arg DEV_IMAGE=tcsexam-dev-open-evasiveness-graph-properties:2195a1c --build-arg AGENT_UID="$(id -u)" --build-arg AGENT_GID="$(getent group docker | cut -d: -f3)" -t tcsexam-pool-evasive:2195a1c "$C/image/docker" 2>&1 | tee "$C/logs/build_pool_image.log"
python3 -I "$SF/tools/benchmark_freeze.py" verify
