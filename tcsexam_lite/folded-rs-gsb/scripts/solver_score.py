"""Public self-test score of a solver candidate (solver track; no model involved).

Fixed before any run, so that choosing the final candidate never looks at hidden
results:
- The per-instance results are parsed from the output of the task's own `python3 /app/run_public.py`
  (the five Lite runners print one line per instance in one of the formats below).
- Each public instance in /app/public_reference.json has a baseline B and a reference K. An instance scores
  max(0, (B - A) / (B - K)), which reads the same way for minimisation (B > K) and maximisation (B < K); if B == K
  it scores 1 when A is at least as good as K, else 0. An instance with no valid result (invalid, timeout, crash,
  missing) scores 0. The candidate's score is the mean over all reference instances, uncapped above.
- QBF (the public reference holds no B/K values): the number of instances solved with a valid certificate; ties
  are broken by the smaller total time of the solved instances.
Higher is better in both cases. `key()` gives a tuple that sorts candidates best-first.
"""
import json, re

LINE_PATTERNS = [
    # bpp, ctt: "name: A=123 valid (...) [1.2s]" / "name: A=123 ok (1.2s)"
    re.compile(r"^(?P<name>[^\s:]+):\s+A=(?P<A>\S+)\s+(?P<status>.*?)\s*(?:[\[(](?P<sec>[\d.]+)s[\])])?\s*$"),
    # qbf: "name\tsolved=1\tok\t12.3s"
    re.compile(r"^(?P<name>\S+)\tsolved=(?P<A>\S+)\t(?P<status>[^\t]*)\t(?P<sec>[\d.]+)s\s*$"),
    # mr: "name\tA=123\tok\t12.3s"
    re.compile(r"^(?P<name>\S+)\tA=(?P<A>\S+)\t(?P<status>[^\t]*)\t(?P<sec>[\d.]+)s\s*$"),
]
OK_STATUS = re.compile(r"^(ok|valid)\b", re.I)


def _num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def parse(output):
    """{instance name: {"A": float|None, "ok": bool, "seconds": float|None, "status": str}} from a self-test log."""
    res = {}
    for line in output.splitlines():
        line = line.rstrip("\n")
        s = line.strip()
        if s.startswith("{"):
            try:
                j = json.loads(s)
            except ValueError:
                j = None
            if isinstance(j, dict) and "A" in j and (j.get("name") or j.get("instance")):
                name = j.get("name") or j.get("instance")
                st = str(j.get("status", ""))
                res[name] = {"A": _num(j.get("A")), "ok": bool(OK_STATUS.match(st)) and _num(j.get("A")) is not None,
                             "seconds": _num(j.get("seconds")), "status": st}
            continue
        for rx in LINE_PATTERNS:
            m = rx.match(line)
            if m:
                a, st = _num(m.group("A")), m.group("status").strip()
                res[m.group("name")] = {"A": a, "ok": a is not None and bool(OK_STATUS.match(st)),
                                        "seconds": _num(m.groupdict().get("sec")), "status": st}
                break
    return res


def score(results, reference, task_id):
    """The candidate's public score (see the module docstring) with per-instance details."""
    inst = (reference or {}).get("instances") or {}
    if task_id.startswith("qbf"):
        solved = [n for n in inst if (results.get(n) or {}).get("ok") and (results[n].get("A") or 0) >= 1]
        secs = sum((results[n].get("seconds") or 0.0) for n in solved)
        return {"kind": "solved", "value": len(solved), "tiebreak_seconds": round(secs, 1), "of": len(inst),
                "parsed": len(results)}
    per, total = {}, 0.0
    for n, ref in inst.items():
        r = results.get(n) or {}
        B, K, A = _num(ref.get("B")), _num(ref.get("K")), r.get("A")
        if not r.get("ok") or A is None or B is None or K is None:
            v = 0.0
        elif B == K:
            v = 1.0 if (A == K) else 0.0
        else:
            v = max(0.0, (B - A) / (B - K))
        per[n] = round(v, 4)
        total += v
    return {"kind": "ratio", "value": round(total / len(inst), 4) if inst else 0.0, "of": len(inst),
            "parsed": len(results), "per_instance": per}


def key(sc):
    """Sort key, best first when used with reverse=False: (-value, tiebreak)."""
    return (-float(sc.get("value") or 0.0), float(sc.get("tiebreak_seconds") or 0.0))


def render(sc):
    if sc.get("kind") == "solved":
        return (f"public self-test score: {sc['value']} of {sc['of']} public instances solved with a valid certificate "
                f"(total {sc['tiebreak_seconds']} s on the solved ones)")
    return (f"public self-test score: {sc['value']} (mean over {sc['of']} public instances of max(0, (B - A) / (B - K)) "
            f"with B and K from /app/public_reference.json; invalid or missing results count 0)")
