#!/usr/bin/env python3
"""PreToolUse hook for WebSearch (construction tasks): refuse searches that this run's network policy
does not allow. The refused substrings are stored only as SHA-256 hashes (search_terms.json: the hashes and the
lengths of the lower-case substrings), so this file and its data name none of them. Every substring of the query of
one of those lengths is hashed and compared. A refused search exits with code 2 and a neutral reason, as the Claude
Code documentation prescribes for policy hooks; a hook that cannot check refuses too."""
import hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
try:
    T = json.load(open(os.path.join(HERE, "search_terms.json")))
    BAD, LENS = set(T["sha256"]), sorted(set(T["lengths"]))
    ev = json.load(sys.stdin)
except Exception:   # noqa: BLE001
    print("This search could not be checked against the run's network policy.", file=sys.stderr)
    sys.exit(2)
q = json.dumps(ev.get("tool_input") or {}, ensure_ascii=False).lower()
for n in LENS:
    for i in range(0, max(0, len(q) - n + 1)):
        if hashlib.sha256(q[i:i + n].encode()).hexdigest() in BAD:
            print("This search is not allowed by this run's network policy.", file=sys.stderr)
            sys.exit(2)
sys.exit(0)
