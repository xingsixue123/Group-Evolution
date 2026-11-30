"""Request/response with the harness through /opt/broker (req: written by the container; out: written by the harness).
Shared by the agent tools. Standard library only."""
import json, os, sys, time, uuid

BROKER = "/opt/broker"


def request(op, wait_s=600, quiet=False, **payload):
    rid = uuid.uuid4().hex[:12]
    os.makedirs(os.path.join(BROKER, "req"), exist_ok=True)
    tmp = os.path.join(BROKER, "req", f".{rid}.tmp")
    with open(tmp, "w") as o:
        json.dump(dict(payload, op=op, id=rid, t=time.time(), kind=os.environ.get("GEVO_KIND", ""),
                       task=os.environ.get("GEVO_TASK", "")), o)
    os.replace(tmp, os.path.join(BROKER, "req", f"{rid}.json"))
    return wait(rid, wait_s, quiet)


def wait(rid, wait_s, quiet=False):
    p = os.path.join(BROKER, "out", f"{rid}.json")
    t0, said = time.time(), False
    while wait_s is None or time.time() - t0 < wait_s:
        if os.path.exists(p):
            try:
                return json.load(open(p))
            except ValueError:
                pass
        if not quiet and not said and time.time() - t0 > 20:
            print("(waiting for the harness...)", file=sys.stderr, flush=True)
            said = True
        time.sleep(1.5)
    return {"pending": rid, "text": f"No answer yet (request id {rid}). Keep waiting with `pr wait {rid}`."}


def show(resp):
    if resp.get("error"):
        print("ERROR: " + resp["error"])
        return 1
    print(resp.get("text") or json.dumps(resp, indent=1))
    return 0
