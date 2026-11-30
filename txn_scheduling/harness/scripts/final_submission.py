#!/usr/bin/env python3
"""The run's final submission (operator only, after the run has stopped). No model is involved.

usage: python3 -I final_submission.py <run> [--no-grade] [--exclude P0042]...

Writes runs/r<run>/final/ (the submission, and final/summary.json) and prints a summary. The verifier's tests
directory is only ever mounted here and in the check queue, never in an agent container.
"""
import json, os, shutil, subprocess, sys
from datetime import datetime

HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.dirname(HERE)
sys.path.insert(0, HERE)
CFG = json.load(open(os.path.join(C, "config.json")))
TRACK = CFG["task"]["track"]


def L(msg):
    print(f"[{datetime.now().isoformat(timespec='seconds')}] {msg}", flush=True)


def submitted_claims(st):
    out = []
    for pid, p in sorted(st["prs"].items()):
        if p.get("type") != "claim" and not (p.get("status") == "gating" and p.get("attempts")):
            continue
        if not p.get("attempts"):
            continue
        out.append((pid, p))
    return out


def gate_now(rd, pid, p):
    """A claim still waiting for the gate when the run stopped: gate its latest attempt here (no model)."""
    import gate
    from pool import Pool
    pool = Pool(rd)
    files = p["attempts"][-1]["files"]
    work = os.path.join(rd, "final", "gate_work", pid)
    shutil.rmtree(work, ignore_errors=True)
    rep = gate.run(pid, files, pool, work, f"{CFG['tag']}-final-gate-{pid.lower()}", {}, prs=None, author=p["author"])
    return rep, files


def candidate_versions(rd, st):
    """[(pid, files, claims, rev, recorded_check)] for every candidate (see the module docstring)."""
    out = []
    for pid, p in submitted_claims(st):
        if p.get("revisions"):
            rv = p["revisions"][-1]
            ck = p.get("check") if (p.get("check") or {}).get("rev") == rv["r"] else None
            if p.get("type") != "claim":
                continue
            out.append({"pr": pid, "files": rv["files"], "claims": p.get("claims") or [], "rev": rv["r"],
                        "t": rv["t"], "check": ck, "merged": p.get("status") == "merged"})
        elif p.get("status") == "gating":
            L(f"{pid}: still waiting for the gate when the run stopped; gating it now")
            rep, files = gate_now(rd, pid, p)
            if rep.get("status") != "passed" or rep.get("type") != "claim":
                L(f"{pid}: gate {rep.get('status')} ({rep.get('type')}); not a candidate")
                continue
            out.append({"pr": pid, "files": files, "claims": rep.get("claims") or [], "rev": 0,
                        "t": p["attempts"][-1]["t"], "check": None, "merged": False, "gate_ws": rep.get("ws")})
    return out


# ---------------------------------------------------------------------------------------------------- Lean tracks
def lean_final(rd, st, args):
    import export_tcsexam as ex
    import gate
    fin = os.path.join(rd, "final")
    pool_repo = os.path.join(rd, "pool", "repo")
    cands = candidate_versions(rd, st)
    repo = ex.overlay_repo(pool_repo, {c["pr"]: c["files"] for c in cands if not c["merged"]},
                           os.path.join(fin, "repo"))
    rows = []
    for c in cands:
        recorded = {(r.get("decl"), r.get("slot")): r for r in ((c["check"] or {}).get("result") or {}).get("claims", [])}
        for cl in c["claims"]:
            out = os.path.join(fin, "graded", f"{c['pr']}_{cl['slot']}_{cl['decl'].replace('.', '_')}")
            rec = recorded.get((cl["decl"], cl["slot"]))
            row = {"pr": c["pr"], "rev": c["rev"], "decl": cl["decl"], "slot": cl["slot"], "args": cl.get("args"),
                   "merged": c["merged"], "dir": out}
            try:
                shutil.rmtree(out, ignore_errors=True)
                path, mods = ex.export(repo, cl["decl"], cl["slot"], out, args=cl.get("args"))
                row["modules"] = mods
                if rec and rec.get("reward") is not None:
                    row.update(reward=rec["reward"], source="recorded during the run (check queue)")
                elif args.get("no_grade"):
                    row.update(reward=None, source="not graded (--no-grade)")
                else:
                    L(f"grading {c['pr']} {cl['decl']} ({cl['slot']})")
                    reward, details, rc = ex.grade(out, name=f"{CFG['tag']}-final-{os.urandom(3).hex()}")
                    row.update(reward=reward, rc=rc, judge=details.get("judge_result.json"), source="graded now")
            except (SystemExit, Exception) as e:   # noqa: BLE001
                row.update(reward=None, error=str(e)[:500])
            rows.append(row)

    def val(r):
        try:
            return float(r["reward"])
        except (TypeError, ValueError):
            return None
    graded = [r for r in rows if val(r) is not None]
    res = {"track": TRACK, "claims": rows}
    if TRACK in ("theorem", "open"):   # open conjectures as theorems (any claim with reward 1; never
        # two slots combined: the official verifier scores a file proving both conj and refuted 0)
        solved = [r for r in graded if gate.reward_accepted(r["reward"])]
        res["solved"] = bool(solved)
        best = solved[0] if solved else max(graded, key=val, default=None)
        res["best"] = best
        if best:
            install(best["dir"], os.path.join(fin, "submission"))
        return res
    best_slot = {}
    for r in graded:
        if val(r) > 0 and (r["slot"] not in best_slot or val(r) > val(best_slot[r["slot"]])):
            best_slot[r["slot"]] = r
    single = max(best_slot.values(), key=val, default=None)
    res["best_per_slot"] = best_slot
    res["best_single"] = single
    chosen = single
    if len(best_slot) >= 2 and not args.get("no_grade"):
        items = [{"decl": r["decl"], "slot": r["slot"], "args": r.get("args")} for r in best_slot.values()]
        out = os.path.join(fin, "combined")
        try:
            shutil.rmtree(out, ignore_errors=True)
            path, mods = ex.export_multi(repo, items, out)
            L(f"grading the combined file ({', '.join(r['decl'] for r in best_slot.values())})")
            reward, details, rc = ex.grade(out, name=f"{CFG['tag']}-final-{os.urandom(3).hex()}")
            comb = {"dir": out, "items": items, "modules": mods, "reward": reward, "rc": rc,
                    "judge": details.get("judge_result.json")}
        except (SystemExit, Exception) as e:   # noqa: BLE001
            comb = {"dir": out, "items": items, "reward": None, "error": str(e)[:500]}
        res["combined"] = comb
        if val(comb) is not None and (single is None or val(comb) >= val(single)):
            chosen = comb
    res["best"] = chosen
    if chosen:
        install(chosen["dir"], os.path.join(fin, "submission"))
    return res


def install(src, dst):
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns("verifier_logs"))


# ---------------------------------------------------------------------------------------------------- solver track
SOLVER_OK_STATUS = ("merged",)   # only the merged champion line; in review = not a candidate


def solver_final(rd, st, args):
    import solver_gate
    import solver_score
    fin = os.path.join(rd, "final")
    os.makedirs(fin, exist_ok=True)
    rows = []
    for c in candidate_versions(rd, st):
        status = st["prs"][c["pr"]]["status"]
        if status not in SOLVER_OK_STATUS or c["pr"] in args.get("exclude", ()):
            L(f"{c['pr']}: {status}{' (excluded by the operator)' if c['pr'] in args.get('exclude', ()) else ''}; "
              "not a candidate")
            continue
        c["needs_human_review"] = status != "merged"
        ck = c["check"] or {}
        res = ck.get("result") if ck.get("status") in ("ok", "failed") else None
        if res is None:
            if args.get("no_grade"):
                rows.append(dict(c, score=None, why="no recorded self-test (--no-grade)"))
                continue
            ws = os.path.join(fin, "selftest_ws", c["pr"])
            shutil.rmtree(ws, ignore_errors=True)
            shutil.copytree(c["files"], os.path.join(ws, "Pool", c["pr"]), symlinks=False)
            L(f"public self-test of {c['pr']} (none recorded for its latest version)")
            res = solver_gate.selftest(ws, c["pr"], f"{CFG['tag']}-selftest-final-{c['pr'].lower()}-{os.urandom(3).hex()}")
        rows.append(dict(c, status=res.get("status"), score=res.get("score") if res.get("status") == "ok" else None))
    ok = [r for r in rows if r.get("score")]
    ok.sort(key=lambda r: (solver_score.key(r["score"]), -datetime.fromisoformat(r["t"]).timestamp()))
    res = {"track": "solver", "candidates": [{k: v for k, v in r.items() if k not in ("check",)} for r in rows]}
    if not ok:
        res.update(best=None, why="no candidate with a valid public self-test")
        return res
    best = ok[0]
    app = os.path.join(fin, "app")
    if os.path.exists(app):
        shutil.rmtree(app)
    cname = f"{CFG['tag']}-final-{os.urandom(3).hex()}"
    subprocess.run(["docker", "create", "--name", cname, CFG["task"]["dev_image"]], check=True, capture_output=True)
    try:
        subprocess.run(["docker", "cp", f"{cname}:/app", app], check=True)
    finally:
        subprocess.run(["docker", "rm", "-f", cname], capture_output=True)
    subprocess.run(["cp", "-a", os.path.join(best["files"], "app") + "/.", app + "/"], check=True)
    res["best"] = {"pr": best["pr"], "rev": best["rev"], "score": best["score"], "app": app,
                   "needs_human_review": best.get("needs_human_review", False)}
    if best.get("needs_human_review"):
        L(f"NOTE: the best candidate {best['pr']} was not merged when the run stopped: read its code (no stored answers, "
          "nothing keyed to particular instances) before submitting it; `--exclude` it otherwise")
    res["judge"] = (f"after reading the code if needed: python3 -I scripts/final_judge.py {os.path.basename(rd)[1:]} (the benchmark's own "
                    "offline final judging of final/app on the hidden instances)")
    return res


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    run = argv[0]
    args = {"no_grade": "--no-grade" in argv,
            "exclude": {argv[i + 1] for i, a in enumerate(argv) if a == "--exclude" and i + 1 < len(argv)}}
    rd = os.path.join(C, "smoke" if os.environ.get("GEVO_SMOKE") else "", "runs", f"r{run}")   # GEVO_SMOKE=1: a smoke run
    st = json.load(open(os.path.join(rd, "state.json")))
    res = solver_final(rd, st, args) if TRACK == "solver" else lean_final(rd, st, args)
    res["t"] = datetime.now().isoformat(timespec="seconds")
    os.makedirs(os.path.join(rd, "final"), exist_ok=True)
    with open(os.path.join(rd, "final", "summary.json"), "w") as f:
        json.dump(res, f, indent=1, default=str)
    print(json.dumps(res, indent=1, default=str)[:8000])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
