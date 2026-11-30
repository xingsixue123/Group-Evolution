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
    if TRACK == "theorem":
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
def public_score_at_deadline(rd, pid, p):
    """The claim's latest version with a public self-test score recorded during the run: (revision, score) or None."""
    import solver_gate
    import solver_score
    done = {h.get("rev") for h in p.get("checks", []) if h.get("status") == "ok"}
    for rv in reversed(p.get("revisions") or []):
        # the version's attempt directory (attempts that failed the gate get a number too, versions do not)
        txt = os.path.join(rd, "prs", pid, os.path.basename(os.path.dirname(rv["files"].rstrip("/"))), "check.txt")
        if rv["r"] not in done or not os.path.exists(txt):
            continue
        sc = solver_score.score(solver_score.parse(open(txt, errors="replace").read()), solver_gate.load_reference(),
                                CFG["task"]["id"])
        return rv, sc
    return None


def pick_solver(rd, st, args):
    """The submission: among all claims, the highest public self-test score; ties: each agent's latest claim at that
    score, then the shorter public time, then the larger PR number. A candidate whose sandbox check (args["sandbox"]:
    {pr: {"result": "pass" | "fail"}}, public instances inside the benchmark's judging sandbox) failed is skipped.
    Returns (best or None, rows, why)."""
    import solver_score
    rows = []
    for pid, p in submitted_claims(st):
        if p.get("type") != "claim" or pid in args.get("exclude", ()):
            continue
        got = public_score_at_deadline(rd, pid, p)
        if not got or not (got[1] or {}).get("value"):
            continue
        rv, sc = got
        rows.append({"pr": pid, "rev": rv["r"], "files": rv["files"], "t": rv["t"], "author": p.get("author"),
                     "status": p.get("status"), "score": sc, "n": int(pid[1:]),
                     "seconds": sc.get("tiebreak_seconds")})
    if not rows:
        return None, rows, "no claim with a public self-test score"
    top = max(float(r["score"]["value"]) for r in rows)
    latest = {}
    for r in rows:
        if float(r["score"]["value"]) == top and (r["author"] not in latest or r["n"] > latest[r["author"]]["n"]):
            latest[r["author"]] = r
    rows.sort(key=lambda r: (-float(r["score"]["value"]), latest.get(r["author"]) is not r,
                             r["seconds"] if r["seconds"] is not None else float("inf"), -r["n"]))
    sandbox = json.load(open(args["sandbox"])) if args.get("sandbox") else {}
    for r in rows:
        s = (sandbox.get(r["pr"]) or {}).get("result")
        if s == "pass":
            return r, rows, "highest public score"
        if s == "fail":
            r["why"] = "fails the sandbox check"
            continue
        return None, rows, f"{r['pr']} needs a sandbox check on the public instances (--sandbox FILE)"
    return None, rows, "no candidate passes the sandbox check"


def solver_final(rd, st, args):
    fin = os.path.join(rd, "final")
    os.makedirs(fin, exist_ok=True)
    best, rows, why = pick_solver(rd, st, args)
    res = {"track": "solver", "candidates": [{k: v for k, v in r.items() if k != "files"} for r in rows], "why": why}
    if not best:
        res["best"] = None
        return res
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
                   "needs_human_review": best["status"] != "merged"}
    if best["status"] != "merged":
        L(f"NOTE: {best['pr']} was not merged when the run stopped: read its code (no stored answers, nothing keyed to "
          "particular instances) before submitting it; `--exclude` it otherwise")
    res["judge"] = (f"python3 -I scripts/final_judge.py {os.path.basename(rd)[1:]} (the benchmark's own offline final "
                    "judging of final/app on the hidden instances)")
    return res


def challenge_final(rd, st, args):
    """maxcut: the champion, or the final head-to-head's challenger if it won (module docstring)."""
    fin = os.path.join(rd, "final")
    os.makedirs(fin, exist_ok=True)
    excl = args.get("exclude", ())
    champ = dict(st.get("champion") or {"pid": "baseline", "rev": None})
    reasons = []
    if champ["pid"] in excl:      # the operator refuses the champion: the previous champion that is not excluded
        prev = [h["pid"] for h in st.get("champion_history") or [] if h.get("pid") not in excl]
        old = champ["pid"]
        champ = {"pid": prev[-1] if prev else "baseline", "rev": None}
        if champ["pid"] != "baseline":
            champ["rev"] = st["prs"][champ["pid"]]["revisions"][-1]["r"]
        reasons.append(f"the champion {old} was excluded by the operator; the previous champion {champ['pid']} is used")
    choice = {"pr": champ["pid"], "rev": champ.get("rev"), "role": "champion"}
    h = st.get("final_h2h") or {}
    c = CFG["challenge"]
    res = {"track": "solver", "champion": champ,
           "rule": (f"maxcut: the champion, or the final head-to-head's challenger if the challenge win rule holds "
                    f"over its completed instances (n >= {c['win_min_n']}, W >= {c['win_min']}, W >= "
                    f"{c['win_ratio']} x L, mean_d > 0)")}
    if not h:
        reasons.append("no final head-to-head ran: the champion is the submission")
    elif not h.get("challenger"):
        reasons.append(f"the final head-to-head had no challenger ({h.get('why')}): the champion is the submission")
    elif h.get("champion") != champ["pid"]:
        reasons.append(f"the final head-to-head was against {h.get('champion')}, not the champion {champ['pid']}: it "
                       "does not count; the champion is the submission")
    else:
        t = h2h_tally(h.get("results") or [])
        res["final_h2h"] = {"champion": h["champion"], "challenger": h["challenger"], "rev": h.get("rev"), "tally": t,
                            "done": h.get("done")}
        if h2h_wins(t):
            if h["challenger"] in excl:
                reasons.append(f"the challenger {h['challenger']} won the final head-to-head (W-L-T {t['W']}-{t['L']}-"
                               f"{t['T']} over {t['n']}, mean_d {t['mean_d']:+.4f}) but was excluded by the operator: "
                               "the champion is the submission")
            else:
                choice = {"pr": h["challenger"], "rev": h.get("rev"), "role": "challenger"}
                reasons.append(f"the challenger {h['challenger']} won the final head-to-head against {h['champion']} "
                               f"(W-L-T {t['W']}-{t['L']}-{t['T']} over {t['n']} completed instances, mean_d "
                               f"{t['mean_d']:+.4f})")
        else:
            reasons.append(f"the challenger {h['challenger']} did not win the final head-to-head by the challenge win "
                           f"rule (W-L-T {t['W']}-{t['L']}-{t['T']} over {t['n']} completed instances, mean_d "
                           f"{t['mean_d']:+.4f}): the champion keeps it")
    files = None
    if choice["pr"] != "baseline":
        pr = st["prs"][choice["pr"]]
        rv = next((r for r in pr.get("revisions") or [] if r["r"] == choice["rev"]), (pr.get("revisions") or [None])[-1])
        files = rv["files"]
        choice["rev"] = rv["r"]
        choice["status"] = pr["status"]
    choice["needs_human_review"] = choice["pr"] != "baseline" and choice.get("status") != "merged"
    app = os.path.join(fin, "app")
    if os.path.exists(app):
        shutil.rmtree(app)
    cname = f"{CFG['tag']}-final-{os.urandom(3).hex()}"
    subprocess.run(["docker", "create", "--name", cname, CFG["task"]["dev_image"]], check=True, capture_output=True)
    try:
        subprocess.run(["docker", "cp", f"{cname}:/app", app], check=True)
    finally:
        subprocess.run(["docker", "rm", "-f", cname], capture_output=True)
    if files:
        subprocess.run(["cp", "-a", os.path.join(files, "app") + "/.", app + "/"], check=True)
    choice["app"] = app
    choice["reason"] = "; ".join(reasons)
    res["best"] = choice
    if choice["needs_human_review"]:
        L(f"NOTE: the submission {choice['pr']} was not merged when the run stopped: read its code (no stored answers, "
          "nothing keyed to particular instances) before submitting it; `--exclude` it otherwise")
    res["judge"] = (f"after reading the code if needed: python3 -I scripts/final_judge.py {os.path.basename(rd)[1:]} (the "
                    "benchmark's own offline final judging of final/app on the hidden instances)")
    return res


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    run = argv[0]
    args = {"no_grade": "--no-grade" in argv,
            "exclude": {argv[i + 1] for i, a in enumerate(argv) if a == "--exclude" and i + 1 < len(argv)},
            "sandbox": next((argv[i + 1] for i, a in enumerate(argv) if a == "--sandbox" and i + 1 < len(argv)), None)}
    rd = os.path.join(C, "smoke" if os.environ.get("GEVO_SMOKE") else "", "runs", f"r{run}")   # GEVO_SMOKE=1: a smoke run
    st = json.load(open(os.path.join(rd, "state.json")))
    if TRACK == "solver" and CFG.get("challenge"):   # maxcut
        res = challenge_final(rd, st, args)
    else:
        res = solver_final(rd, st, args) if TRACK == "solver" else lean_final(rd, st, args)
    res["t"] = datetime.now().isoformat(timespec="seconds")
    os.makedirs(os.path.join(rd, "final"), exist_ok=True)
    with open(os.path.join(rd, "final", "summary.json"), "w") as f:
        json.dump(res, f, indent=1, default=str)
    print(json.dumps(res, indent=1, default=str)[:8000])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
