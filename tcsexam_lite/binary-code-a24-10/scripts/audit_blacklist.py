#!/usr/bin/env python3
"""Operator-only audit of one run of a construction task: did any agent reach, or try
to reach, the blacklisted sources? No model is involved; nothing here is shown to agents.

usage: python3 -I audit_blacklist.py <run number>

Reads logs/proxy/proxy.jsonl (every request; blocked ones carry ok=false and the reason) and every session transcript
of the run (main, side and helper sessions; WebSearch results included), and greps them for the blacklist's
substrings (config network.blacklist). Prints the blocked requests and every transcript line that mentions a
blacklisted substring, with the agent and session. A hit in an allowed (ok=true) request or in a tool result means
the agent saw blacklisted material: void the task's result and record why.
"""
import glob, json, os, re, sys

C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CFG = json.load(open(os.path.join(C, "config.json")))
BL = CFG["network"].get("blacklist") or {}
TERMS = sorted({t.lower() for t in BL.get("url_substrings", []) + BL.get("hosts", []) + BL.get("body_substrings", [])})


def main(argv):
    if len(argv) != 1:
        print(__doc__)
        return 2
    rd = os.path.join(C, "smoke" if os.environ.get("GEVO_SMOKE") else "", "runs", f"r{argv[0]}")   # GEVO_SMOKE=1: a smoke run
    rx = re.compile("|".join(re.escape(t) for t in TERMS), re.I) if TERMS else None
    blocked, seen = [], []
    p = os.path.join(C, "logs", "proxy", "proxy.jsonl")
    if os.path.exists(p):
        for line in open(p, errors="replace"):
            try:
                j = json.loads(line)
            except ValueError:
                continue
            s = json.dumps(j).lower()
            if j.get("ok") is False and str(j.get("why", "")).startswith("blacklisted"):
                blocked.append(j)
            elif rx and j.get("ok") and rx.search(s):
                seen.append(("proxy", j))
    hits = []
    for f in glob.glob(os.path.join(rd, "agents", "*", "**", "*.jsonl"), recursive=True):
        agent = os.path.relpath(f, os.path.join(rd, "agents")).split(os.sep)[0]
        for n, line in enumerate(open(f, errors="replace"), 1):
            if rx and rx.search(line):
                m = rx.search(line)
                hits.append((agent, os.path.relpath(f, rd), n, line[max(0, m.start() - 160): m.end() + 160]))
    print(f"blacklist terms: {TERMS}")
    print(f"blocked requests: {len(blocked)}")
    for j in blocked[:200]:
        print(f"  {j.get('t')} {j.get('host')} {j.get('path', '')[:120]} ({j.get('why')})")
    print(f"allowed requests mentioning a term: {len(seen)}")
    for _, j in seen[:100]:
        print(f"  {j}")
    print(f"transcript lines mentioning a term: {len(hits)}")
    for a, f, n, ctx in hits[:300]:
        print(f"  {a} {f}:{n}: ...{ctx!r}...")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
