#!/bin/bash
# Build the images of curriculum-itc2007. Operator only; agents never run this.
# Needs the official Lean base image tcsexam-lean-base:4.33.0-rc1-5b3f719 for the Lean tracks.
set -euo pipefail
C=$(cd "$(dirname "$0")/.." && pwd)
SF=__GE_ROOT__
B=$SF/benchmarks/TCSExam
mkdir -p "$SF/.envs/tmp" "$C/logs"
CTX=$(mktemp -d "$SF/.envs/tmp/t509-build.XXXXXX")
trap 'chmod -R u+w "$CTX" 2>/dev/null; rm -rf "$CTX"' EXIT   # the copies of the frozen files are read-only
# 1. The task's official OFFLINE development image, built with the benchmark's own tooling from a COPY of the
#    frozen benchmark (the tooling writes build state next to its sources; the frozen tree must not change).
# Caches stay inside the project (Rule 2): the benchmark's resource cache, pip's cache and XDG caches.
export TCSEXAM_CACHE="$SF/.envs/cache/tcsexam" PIP_CACHE_DIR="$SF/.envs/cache/pip" XDG_CACHE_HOME="$SF/.envs/cache/xdg"
mkdir -p "$TCSEXAM_CACHE" "$PIP_CACHE_DIR" "$XDG_CACHE_HOME"
SRC_COPY="$SF/.envs/cache/tcsexam_src_2195a1c"
[ -d "$SRC_COPY" ] || { cp -a "$B" "$SRC_COPY" && chmod -R u+w "$SRC_COPY"; }
VENV="$SF/.envs/venvs/tcsexam"
[ -x "$VENV/bin/tcsexam" ] || { python3 -m venv "$VENV" && "$VENV/bin/pip" install "$SRC_COPY[runtime]"; }
(cd "$SRC_COPY" && "$VENV/bin/tcsexam" build --suite lite --task curriculum-itc2007 --track solver --solver-protocol offline \
   --cache "$TCSEXAM_CACHE") 2>&1 | tee "$C/logs/build_dev.log"
# The CLI builds several images for an offline task and prints their identities (tcsexam/<identity>:<sig>), among
# them the agents' environment, dev-offline-curriculum-itc2007 (its official identity in assets/images.json), and the verifier (built
# with the hidden instances). Take exactly the development one, never the verifier.
OFF=$(grep -oE "tcsexam/dev-offline-curriculum-itc2007:[0-9a-f]+" "$C/logs/build_dev.log" | sort -u)
[ "$(printf '%s\n' "$OFF" | grep -c .)" = 1 ] || { echo "expected exactly one tcsexam/dev-offline-curriculum-itc2007 image in logs/build_dev.log, found: $OFF"; exit 1; }
# The agents' image must hold no judging data: no /tests, no /judge.
docker run --rm --network none --entrypoint sh "$OFF" -c 'test ! -e /tests && test ! -e /judge' \
  || { echo "$OFF contains /tests or /judge: refusing to use it as the development image"; exit 1; }
docker tag "$OFF" tcsexam-dev-solver-curriculum-itc2007:2195a1c
# 2. Final judging (hidden instances) uses the benchmark's own offline verifier, run after the run with its tooling
#    (scripts/final_judge.py, operator only); `tcsexam build` above also builds that verifier image, which no agent
#    container ever uses.

# 3. The agents' and the gate's image: the development image plus the harness tools (image/docker/).
docker build --build-arg DEV_IMAGE=tcsexam-dev-solver-curriculum-itc2007:2195a1c --build-arg AGENT_UID="$(id -u)" --build-arg AGENT_GID="$(getent group docker | cut -d: -f3)" -t tcsexam-pool-ctt:2195a1c "$C/image/docker" 2>&1 | tee "$C/logs/build_pool_image.log"
python3 -I "$SF/tools/benchmark_freeze.py" verify
