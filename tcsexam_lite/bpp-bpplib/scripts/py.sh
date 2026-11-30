#!/usr/bin/env bash
# Run a script of this experiment: scripts/py.sh <script.py> [args]  (under `sg docker -c` when it needs docker).
# -E -s: ignore PYTHON* variables and the user site; the script's own directory stays importable.
source "$(dirname "$0")/env.sh"
cd "$C/scripts" && exec "$PY" -E -s -B "$@"
