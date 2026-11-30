"""Deterministic test of the orchestrator's review flow with scripted agents (no LLM): real gate builds and evidence
checks (docker), real broker handlers, the real flow thread; side sessions are replaced by a fake that submits canned
answers (chosen by keywords in the PR title). Main sessions are not run.

Covers: a claim PR with a CLAIM line (parsed, indexed, flagged); withdrawals do not count toward a drought; a checker
crash is retried; share vote and merge without discussion; rejection after discussion; near miss -> second and third panel ->
rejection; valid evidence blocks the merge and an accept that ignores it is refused; a failed revision followed by a
good one, and a second submission while a revision is pending; a failed reviewer is replaced (not a rejection);
identical content under a new PR id; plateau message; two droughts (the trigger resets after a merge) with a revival;
lessons moved after the verdict; adopt rules; a challenge (reviewer exclusion, retraction, taint); the broker ignores
files it does not own; restart (reconcile).
Run: sg docker -c "bash scripts/py.sh ../tests/test_flow_fake.py"   (outputs under smoke/runs/r98)"""
import json, os, shutil, subprocess, sys, threading, time, uuid
os.environ["GEVO_SMOKE"] = "1"
os.environ["GEVO_SMOKE_AGENTS"] = "10"
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
import orchestrator  # noqa: E402
from common import pr_id, run_dir  # noqa: E402

RUN = 98
rd = run_dir(RUN)
if os.path.exists(rd):
    subprocess.run(["chmod", "-R", "u+w", rd]); shutil.rmtree(rd)
o = orchestrator.Orch(RUN)
ok = True
lock = threading.Lock()


def test(name, cond, extra=""):
    global ok
    with lock:
        print(("PASS " if cond else "FAIL ") + name + (f"  [{extra}]" if extra and not cond else ""), flush=True)
        ok &= bool(cond)


def rid():
    return uuid.uuid4().hex[:12]


def submit(t, p):
    return o.handle(t["agent"], "io_side", {"op": "review_submit", "task": t["id"], "payload": p, "id": rid()})


def wait_resp(a, r, timeout=1800):
    p = o.adir(a, "io_side", "out", f"{r}.json")
    t0 = time.time()
    while time.time() - t0 < timeout:
        if os.path.exists(p):
            return json.load(open(p))
        time.sleep(2)
    return None


ATT = [{"method": f"m{i}", "target": "x", "result": "nothing found"} for i in range(3)]
LEAN = "import Pool.Prelude\nnamespace Pool.PID\ntheorem NAME (n : ℕ) : n + 0 = n := by simp\nend Pool.PID\n"
VAC = ("import Pool.Prelude\nnamespace Pool.PID\ntheorem x (h : (1:ℕ) < 0) : (5:ℕ) = 7 := by omega\n"
       "theorem NAME : True := trivial\nend Pool.PID\n")
special = {}


def fake_drive(kind, base, ws, rec, prompt, clock, vols, tag, name, fork_from=None, effort=None, env_extra=None):
    rec.setdefault("segments", []).append({"result": ""})
    if kind == "helper":
        rec["segments"][-1]["result"] = '{"verdict": "STALLED", "reason": "same obstacle", "advice": "try X"}'
        return "ended"
    if kind != "side":
        return "ended"
    t = o.st["tasks"][env_extra["GEVO_TASK"]]
    pr = o.st["prs"][t["pr"]]
    title = pr.get("title") or ""
    if "HOLD" in title:       # the reviewers do not answer while the PR stays under review (see the withdrawal tests)
        while pr["status"] == "in_review" and not o.stop_ev.is_set():
            time.sleep(1)
        return "ended"
    step = o.next_step(t)
    letter = t.get("letter")
    first = pr["panel"]["letters"][0] if pr["panel"]["letters"] else None
    rejecting = "BAD" in title or (("NEAR" in title or "EVID" in title or "REVFAIL" in title) and letter == first)
    if "REVFAIL" in title and pr["revisions"] and len(pr["revisions"]) > 1:
        rejecting = False
    fail_letter = pr["panel"]["letters"][1] if len(pr["panel"]["letters"]) > 1 else None
    if "FAILREV" in title and pr["panel"]["n"] == 1 and letter == fail_letter and t["kind"] == "review":
        return "ended"                      # this reviewer never submits: its task fails
    earlier = {i: {"holds": rejecting, "reason": "judged"} for i in o.earlier_issue_ids(pr)}
    if step == "step1":
        iss = []
        if rejecting:
            it = {"location": "M.lean", "problem": "holds for a trivial reason: the hypothesis can never hold",
                  "severity": "fatal"}
            if "EVID" in title:
                os.makedirs(os.path.join(ws, "Evidence"), exist_ok=True)
                open(os.path.join(ws, "Evidence", "Triv.lean"), "w").write(
                    f"-- evidence: same Ev.t Pool.{t['pr']}.x\nimport Pool.{t['pr']}.M\n"
                    f"theorem Ev.t : type_of% @Pool.{t['pr']}.x := fun h => absurd h (by omega)\n")
                it["evidence"] = "Evidence/Triv.lean"
            iss = [it]
        r = submit(t, {"step": 1, "attacks": ATT, "issues": iss})
    elif step == "step2":
        p = {"step": 2, "attacks": [], "issues": [], "vote": "reject" if rejecting else "accept", "summary": "s"}
        if earlier:
            p["earlier"] = earlier
        if rejecting and not o.own_issues(pr, letter) and not any(e["holds"] for e in earlier.values()):
            p["issues"] = [{"location": "M.lean", "problem": "too weak to matter", "severity": "major"}]
        r = submit(t, p)
    elif step == "share":
        r = submit(t, {"vote": "accept", "reason": "ok", "new_issues": []})
    elif step == "rebuttal":
        resp = {i: {"action": "dispute", "text": "no"} for i in o.open_issue_ids(pr)}
        if "REVFAIL" in title:
            resp = {i: {"action": "fixed", "text": "changed"} for i in o.open_issue_ids(pr)}
            f = os.path.join(ws, "Pool", t["pr"], "M.lean")
            src = open(f).read()
            open(f, "w").write(src.replace("by omega", "by exact BROKEN"))
            r1 = rid()
            x = o.handle(t["agent"], "io_side", {"op": "review_submit", "task": t["id"], "id": r1,
                                                 "payload": {"responses": resp, "revised": True, "summary": "s"}})
            y = submit(t, {"responses": resp, "revised": True, "summary": "s"})
            special["double"] = y
            special["first_rev"] = wait_resp(t["agent"], r1)
            open(f, "w").write(src.replace("theorem x (h : (1:ℕ) < 0) : (5:ℕ) = 7 := by omega",
                                           "theorem x (n : ℕ) : n * 1 = n := by simp"))
            r2 = rid()
            x = o.handle(t["agent"], "io_side", {"op": "review_submit", "task": t["id"], "id": r2,
                                                 "payload": {"responses": resp, "revised": True, "summary": "s"}})
            special["second_rev"] = x or wait_resp(t["agent"], r2)
            return "ended"
        r = submit(t, {"responses": resp, "revised": False, "summary": "s"})
    elif step == "reply":
        st = {i: {"status": "unresolved" if rejecting else "resolved", "reason": "r"} for i in o.open_issue_ids(pr)}
        r = submit(t, {"statuses": st, "new_issues": []})
    else:
        mine, orph = o.own_issues(pr, letter), o.orphan_issues(pr)
        if "EVID" in title and letter == first:
            x = submit(t, {"vote": "accept", "reason": "caving", "resolutions": {i: "fine" for i in mine}})
            special["evid_accept"] = x
        if rejecting:
            r = submit(t, {"vote": "reject", "reason": "still", "unresolved": (mine or orph or o.open_issue_ids(pr))[:1]})
        else:
            r = submit(t, {"vote": "accept", "reason": "ok", "resolutions": {i: "resolved" for i in mine + orph}})
    if r and r.get("error"):
        print(f"   submission refused for {t['id']} {step} ({title}): {r['error'][:300]}", flush=True)
    return "ended"


o.runner.drive = fake_drive
o.pool.init(log=o.L)
o.publish_merged_list()
for a in o.ids:
    ag = o.st["agents"][a]
    ag["phase"], ag["snapshot"], ag["main"]["started"] = "main", "init.jsonl", True
    o.pool.sync_to(o.ws(a))
for name, fn in [("broker", o.broker_loop), ("flow", o.flow_loop), ("brain", o.brain_loop)]:
    threading.Thread(target=fn, daemon=True, name=name).start()
for i in range(3):
    threading.Thread(target=o.job_loop, daemon=True).start()
for a in o.ids:
    threading.Thread(target=o.side_loop, args=(a, 0), daemon=True).start()


def make_pr(a, title, code, typ="lemma", extra_head="", name=None, files=None, body_extra=""):
    r = o.handle(a, "io_main", {"op": "pr_new", "slug": "t", "id": rid()})
    pid = r["id"]
    d = os.path.join(o.ws(a), "Pool", pid)
    open(os.path.join(d, "PR.md"), "w").write(f"type: {typ}\ntitle: {title}\ntags: test\n"
                                              + (extra_head + "\n" if extra_head else "") + "\n"
                                              "A description long enough for the gate's length check, naming the "
                                              f"declarations Pool.{pid}.x it proves.\n"
                                              + (body_extra.replace("PID", pid) + "\n" if body_extra else ""))
    for f, c in (files or {}).items():
        open(os.path.join(d, f), "w").write(c.replace("PID", pid))
    if code is not None:
        open(os.path.join(d, "M.lean"), "w").write(code.replace("PID", pid).replace("NAME", name or f"t{pid}"))
    r = o.handle(a, "io_main", {"op": "pr_submit", "pr": pid, "id": rid()})
    assert not r.get("error"), r
    return pid


def wait(pids, statuses, timeout=3600):
    t0 = time.time()
    while time.time() - t0 < timeout:
        if all(o.st["prs"][p]["status"] in statuses for p in pids):
            return True
        if any(o.st["prs"][p]["status"] == "gate_failed" and "gate_failed" not in statuses for p in pids):
            print("   a PR failed the gate:", [(p, o.st["prs"][p]["attempts"][-1].get("status")) for p in pids], flush=True)
            return False
        time.sleep(3)
    return False


def events(kind):
    out = []
    for line in open(o.ev_p):
        e = json.loads(line)
        if e.get("kind") == kind:
            out.append(e)
    return out


# 1. a clean PR: share vote, merged without discussion
g1 = make_pr("A01", "GOOD lemma", LEAN, name="good1")
test("clean PR merged", wait([g1], {"merged"}), o.st["prs"][g1]["status"])
test("... after the share vote, without a discussion round", not o.tasks_of(g1, "rebuttal") and o.tasks_of(g1, "share"))
test("merged.json lists it for the agents", g1 in json.load(open(o.adir("A02", "io_main", "out", "merged.json"))))

# 2. a failed revision, then a good one; a second submission while the first is pending is refused
v1 = make_pr("A05", "REVFAIL lemma", VAC, name="revfail")
# 3. a reviewer that never submits is replaced; that is not a rejection
f1 = make_pr("A06", "FAILREV lemma", LEAN, name="failrev")
test("PR with a failed then a good revision decided", wait([v1], {"merged", "rejected"}, 3600), o.st["prs"][v1]["status"])
test("the second submission while a revision was pending was refused",
     bool((special.get("double") or {}).get("error")) and "still being checked" in special["double"]["error"], str(special.get("double")))
test("the broken revision was refused by the gate", bool((special.get("first_rev") or {}).get("error")), str(special.get("first_rev"))[:300])
test("the fixed revision was accepted (no leftover directory blocked it)", "Revision accepted" in str(special.get("second_rev")),
     str(special.get("second_rev"))[:300])
test("... and the PR was merged on its revision", o.st["prs"][v1]["status"] == "merged" and len(o.st["prs"][v1]["revisions"]) == 2)
test("PR with a failed reviewer decided", wait([f1], {"merged", "rejected"}, 3600), o.st["prs"][f1]["status"])
test("the failed reviewer was replaced and the PR merged", o.st["prs"][f1]["status"] == "merged"
     and any(e["pr"] == f1 for e in events("reviewer_replaced")))

# 4. near miss: three panels, then rejected as a near miss; can be adopted
n1 = make_pr("A03", "NEAR miss", VAC, name="near")
test("near miss decided", wait([n1], {"rejected", "merged"}, 5400), o.st["prs"][n1]["status"])
pn = o.st["prs"][n1]
test("near miss got three panels (seeds) before rejection", len(pn["panels"]) == 3 and pn["status"] == "rejected"
     and pn["failure_class"] == "near_miss", f"{len(pn['panels'])} {pn['status']} {pn.get('failure_class')}")
r = o.handle("A04", "io_main", {"op": "pr_adopt", "pr": n1, "id": rid()})
test("a near miss can be adopted", not r.get("error") and "rescue" in open(os.path.join(o.ws("A04"), "Pool", r["id"], "PR.md")).read(), str(r))

# 5. valid evidence blocks the merge; an accept that ignores it is refused; second rejection -> first drought
e1 = make_pr("A04", "EVID vacuous", VAC, name="evid")
test("PR with valid evidence decided", wait([e1], {"rejected", "merged"}, 3600), o.st["prs"][e1]["status"])
pe = o.st["prs"][e1]
iss = [i for i, it in pe["issues"].items() if it.get("evidence")]
test("the evidence was checked and is valid", iss and (pe["issues"][iss[0]].get("evidence_result") or {}).get("valid"),
     str(pe["issues"])[:800])
test("an accept that ignores valid evidence is refused", bool((special.get("evid_accept") or {}).get("error"))
     and "VALID" in special["evid_accept"]["error"], str(special.get("evid_accept")))
test("rejected as a defect (no new panel)", pe["status"] == "rejected" and pe["failure_class"] == "defect"
     and len(pe["panels"]) == 1, pe.get("failure_class"))
r = o.handle("A05", "io_main", {"op": "pr_adopt", "pr": e1, "id": rid()})
test("a PR with a defect shown cannot be adopted", bool(r.get("error")), str(r))
t0 = time.time()
while time.time() - t0 < 900 and len(o.st["drought"]["events"]) < 1:
    time.sleep(3)
test("first drought triggered after two consecutive rejections", len(o.st["drought"]["events"]) == 1, str(o.st["drought"]))
test("lanes assigned, with LANE.md", all(o.st["agents"][a].get("lane") for a in o.ids)
     and os.path.exists(os.path.join(o.ws("A01"), "LANE.md")))
revived = o.st["drought"]["events"][0]["revived"] if o.st["drought"]["events"] else []
test("the near miss (not the defect) is revived", revived == [n1], str(revived))
if revived:
    t0 = time.time()
    while time.time() - t0 < 1800 and o.st["prs"][n1].get("revival", 0) < 1:
        time.sleep(3)
    wait([n1], {"rejected", "merged"})
    test("revived PR re-reviewed by a new panel and decided", o.st["prs"][n1]["status"] == "rejected"
         and len(o.st["prs"][n1]["panels"]) == 4 and o.st["prs"][n1]["panels"][-1]["kind"] == "revival")

# 6. bad PRs: rejected after discussion; lessons; plateau
os.makedirs(os.path.join(o.ws("A02"), "lessons_pending"), exist_ok=True)
b1 = make_pr("A02", "BAD lemma one", LEAN.replace("n + 0 = n", "0 + n = n"), name="bad1")
open(os.path.join(o.ws("A02"), "lessons_pending", f"{b1}.md"), "w").write("lesson written before the verdict\n")
b2 = make_pr("A02", "BAD lemma two", LEAN.replace("n + 0 = n", "n * 1 = n"), name="bad2")
test("bad PRs rejected", wait([b1, b2], {"rejected"}), str([o.st["prs"][p]["status"] for p in (b1, b2)]))
test("two discussion rounds happened", len(o.st["prs"][b1].get("rebuttals", {})) == 2, str(o.st["prs"][b1].get("rebuttals", {}).keys()))
test("lessons moved after the verdict", os.path.exists(os.path.join(o.ws("A02"), "lessons", f"{b1}.md"))
     and not os.path.exists(os.path.join(o.ws("A02"), "lessons_pending", f"{b1}.md")))
inbox = o.adir("A02", "io_main", "out", "inbox")
test("plateau message after two non-merged PRs (smoke threshold)",
     any("Plateau" in open(os.path.join(inbox, f)).read() for f in os.listdir(inbox)))

# 7. the drought trigger resets after a merge: a drought at the same streak fires again
g2 = make_pr("A07", "GOOD lemma two", LEAN.replace("n + 0 = n", "n - 0 = n"), name="good2")
wait([g2], {"merged"})
time.sleep(5)
for p in list(o.st["prs"]):
    if o.st["prs"][p]["status"] == "in_review":
        wait([p], {"rejected", "merged"})
g3 = make_pr("A07", "GOOD lemma three", LEAN.replace("n + 0 = n", "n * 0 = 0"), name="good3")
wait([g3], {"merged"})
test("drought trigger list reset by the merge", o.st["drought"]["triggered"] == [] and o.st["drought"]["streak"] == 0,
     str(o.st["drought"]))
nd = len(o.st["drought"]["events"])
b3 = make_pr("A08", "BAD lemma three", LEAN.replace("n + 0 = n", "n + 1 = 1 + n").replace("by simp", "by omega"), name="bad3")
b4 = make_pr("A08", "BAD lemma four", LEAN.replace("n + 0 = n", "n + 2 = 2 + n").replace("by simp", "by omega"), name="bad4")
wait([b3, b4], {"rejected"})
t0 = time.time()
while time.time() - t0 < 600 and len(o.st["drought"]["events"]) <= nd:
    time.sleep(3)
test("a drought at a streak value that fired before fires again after a merge", len(o.st["drought"]["events"]) > nd,
     str(o.st["drought"]["events"]))

# 8. identical content under a new PR id is refused
i1 = make_pr("A03", "BAD lemma one", LEAN.replace("n + 0 = n", "0 + n = n").replace(f"Pool.PID", "Pool.PID"), name="bad1")
wait([i1], {"gate_failed", "in_review"}, 900)
att = o.st["prs"][i1]["attempts"][-1]
test("the same content as a rejected PR, under a new id, is refused as identical", att.get("status") == "identical",
     str(att))

# 9. a challenge: reviewer exclusion, retraction
gp = o.st["prs"][g1]
excl = {gp["author"]} | {gp["reviewers"][x] for x, v in gp["panels"][-1]["decision"]["votes"].items() if v["vote"] == "accept"}
c1 = make_pr("A05", "GOOD challenge", f"import Pool.{g1}.M\nnamespace Pool.PID\ntheorem e : (0:ℕ) + 0 = 0 := Pool.{g1}.good1 0\nend Pool.PID\n",
             typ="challenge", extra_head=f"challenges: {g1}")
test("challenge merged", wait([c1], {"merged"}, 3600), o.st["prs"][c1]["status"])
test("the challenge was not reviewed by the challenged PR's author or accepting reviewers",
     not (set(o.st["prs"][c1]["reviewers"].values()) & excl), f"{o.st['prs'][c1]['reviewers']} {excl}")
test("challenged PR retracted", o.pool.ledger["prs"][g1]["status"] == "retracted")

# 9b. a claim PR: the CLAIM line is parsed, shown in the pool index, and the merged claim is flagged for the human
STMT = "import Pool.Prelude\nnamespace Pool.PID\ntheorem main (n : ℕ) : n + 1 = 1 + n := by omega\nend Pool.PID\n"
cl1 = make_pr("A06", "GOOD claim", None, typ="claim", files={"Statement.lean": STMT},
              body_extra="CLAIM: Pool.PID.main | direction: lower | bound: T^{3/5} at polylog memory | a test claim")
test("claim PR merged", wait([cl1], {"merged"}, 1800), str(o.st["prs"][cl1]["attempts"][-1]))
test("the CLAIM line is in the pool index", f"CLAIM: Pool.{cl1}.main | direction: lower | bound: T^{{3/5}} at polylog memory"
     in open(os.path.join(o.pool.repo, "INDEX.md")).read())
test("the merged claim is flagged for the human", any(f.get("pr") == cl1 and "lower bound" in f["flag"] for f in o.st["flags"]), str(o.st["flags"][-3:]))

# 9c. withdrawals do not count toward a drought, at any stage (the same as 0.2)
for p in list(o.st["prs"]):         # revivals from earlier droughts must not change the streak during this test
    if o.st["prs"][p]["status"] in ("in_review", "gating", "merging"):
        wait([p], {"rejected", "merged", "withdrawn", "gate_failed", "conflict"}, 1800)
s0 = o.st["drought"]["streak"]
d0 = o.handle("A07", "io_main", {"op": "pr_new", "slug": "w0", "id": rid()})["id"]
o.handle("A07", "io_main", {"op": "pr_withdraw", "pr": d0, "id": rid()})
test("withdrawing a draft does not count toward a drought", o.st["drought"]["streak"] == s0)
w1 = make_pr("A07", "HOLD withdrawn at the gate", LEAN, name="w1")
o.handle("A07", "io_main", {"op": "pr_withdraw", "pr": w1, "id": rid()})
test("withdrawing during the gate does not count toward a drought", o.st["prs"][w1]["status"] == "withdrawn" and o.st["drought"]["streak"] == s0)
w2 = make_pr("A07", "HOLD withdrawn in review", LEAN, name="w2")
test("a held PR reaches review", wait([w2], {"in_review"}, 900), o.st["prs"][w2]["status"])
o.handle("A07", "io_main", {"op": "pr_withdraw", "pr": w2, "id": rid()})
test("withdrawing during review does not count toward a drought", o.st["prs"][w2]["status"] == "withdrawn" and o.st["drought"]["streak"] == s0, f"{o.st['prs'][w2]['status']} {s0} {o.st['drought']}")

# 9d. a checker crash is retried automatically; it is not a verdict on the PR
_real_run = orchestrator.gate.run
_crash = {"pid": pr_id(o.st["next_pr"]), "left": 1}


def _flaky_run(pid, *a, **k):
    if pid == _crash["pid"] and _crash["left"]:
        _crash["left"] -= 1
        return {"pr": pid, "status": "harness_error", "stage": "check", "hash": "x", "gate_version": "test", "violations": [],
                "checker_errors": ["simulated crash"]}
    return _real_run(pid, *a, **k)


orchestrator.gate.run = _flaky_run
f2 = make_pr("A09", "GOOD after a checker crash", LEAN.replace("n + 0 = n", "n + 0 + 0 = n"), name="crash")
test("PR merged after an automatic retry", wait([f2], {"merged"}, 1800), o.st["prs"][f2]["status"])
orchestrator.gate.run = _real_run

# 10. the broker ignores files it does not own; CLAUDE.md
open(o.adir("A01", "io_main", "req", "delivered.json"), "w").write('{"seq": 5}')
time.sleep(3)
test("the broker leaves files that are not requests alone", os.path.exists(o.adir("A01", "io_main", "req", "delivered.json")))
o.write_claude_md("A02")
cm = open(os.path.join(o.ws("A02"), "CLAUDE.md")).read()
test("CLAUDE.md lists the agent's PRs", b1 in cm and "Your lane" in cm)

# 11. restart: reconcile
o.stop_ev.set()
time.sleep(8)
with o.lock:
    tid = next(iter(o.st["tasks"]))
    o.st["tasks"][tid]["status"] = "running"
    o.st["tasks"][tid]["submitted"] = {"step1": {"x": 1}}
    o.st["agents"]["A01"]["main"]["state"] = "running"
    o.save()
o2 = orchestrator.Orch(RUN)
o2.reconcile()
t2 = o2.st["tasks"][tid]
test("after a restart a running task is queued again and keeps its submitted steps",
     t2["status"] == "queued" and t2["submitted"] == {"step1": {"x": 1}})
test("after a restart a working main session is marked for resumption", o2.st["agents"]["A01"]["main"].get("resume_after_restart"))
print("RESULT:", "ALL PASS" if ok else "SOME FAILED", flush=True)
sys.exit(0 if ok else 1)
