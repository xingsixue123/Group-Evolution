#!/usr/bin/env python3
"""Build a candidate with the task's own build_solver (inside a build container, as uid 65534). Operator side.
Prints one JSON line {"error": null | "..."}. like test_run.py, it survives signals a build
script sends to PID 1 (no-op handlers, reset for the build script itself) and always prints one record."""
import json, signal, sys

for _sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT, signal.SIGUSR1, signal.SIGUSR2):
    signal.signal(_sig, lambda *_: None)
try:
    sys.path.insert(0, "/opt/maxcut")
    import public_runner as pr  # the task's own runner (root-owned, read-only for this user)
    s, e = pr.build_solver("/app")
except BaseException as ex:  # noqa: BLE001
    e = f"build runner error: {type(ex).__name__}: {str(ex)[:300]}"
print(json.dumps({"error": e}), flush=True)
