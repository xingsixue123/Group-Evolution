#!/usr/bin/env python3
"""Run ONE public instance with the task's own runner functions (inside a test container). Operator side.

The container is started from a candidate image (dev image + the candidate's app files, built), pinned to one host CPU,
no network. This script imports the official /opt/maxcut/public_runner.py and uses exactly its run_solver (wall-clock
limit, SIGKILL of the process group at the limit) and verify_cut (official mc_check), so a test run is one record of
`python3 /app/run_public.py` for one instance, without the rebuild.
usage: python3 -I test_run.py <instance name> <seconds> ; extra env (MAXCUT_*) is passed to the solver unchanged.
prints one JSON line: {"instance", "A", "status", "seconds"}

this script is PID 1 of its container and the solver runs with the same uid, so a solver
could signal it (kill(1, SIGINT)) to end the run without a record and have the instance run again. SIGINT, SIGTERM and
a few other signals get a no-op handler here (a handler, not SIG_IGN: handlers are reset when the solver is exec'd,
so the solver's own signal environment is unchanged; for PID 1 the kernel drops other default-action signals sent from
inside the container, SIGKILL included), and any error still prints one record with an invalid status.
"""
import json, os, signal, sys, time

for _sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT, signal.SIGUSR1, signal.SIGUSR2):
    signal.signal(_sig, lambda *_: None)

name, secs = sys.argv[1], float(sys.argv[2])
rec = {"instance": name, "A": None, "status": "ok", "seconds": None}
try:
    sys.path.insert(0, "/opt/maxcut")
    import public_runner as pr  # the task's own runner (frozen in the dev image)
    inst = os.path.join("/app/instances", name)
    if not (os.path.isfile("/app/solver") and os.access("/app/solver", os.X_OK)):
        rec["status"] = "no executable /app/solver"
    elif not os.path.isfile(inst):
        rec["status"] = "instance file missing"
    else:
        out = f"/tmp/lane-{os.getpid()}-{int(time.time())}.out"
        used, err = pr.run_solver("/app/solver", inst, out, secs, None)
        rec["seconds"] = round(used, 2)
        if err is None:
            val, verr = pr.verify_cut(inst, out)
            if verr is None:
                rec["A"] = val
            else:
                rec["status"] = verr
        else:
            rec["status"] = err
except BaseException as e:  # noqa: BLE001 - always one record; an error is an invalid run
    rec.update(A=None, status=f"runner error: {type(e).__name__}: {str(e)[:200]}")
print(json.dumps(rec), flush=True)
