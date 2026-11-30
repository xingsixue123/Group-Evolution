"""maxcut test scheduling (operator side): the champion, challenges, the agents' `lab` command and the
final head-to-head, on the shared test pool (testpool.py).

A mixin of orchestrator.Orch (it uses self.st, self.lock, self.send, self.L, self.save, self.rd, ...). Enabled when the
config has "testpool" and "challenge" and the task is a solver (enabled()).

Champion. st["champion"] = {pid: "baseline" | "Pnnnn", rev, image, since, app}. The baseline is the task's shipped
/app (an empty overlay). It changes only when a claim merges (champion_set), and it alone defines the champion.

Challenges. pr["check"] = {kind: "challenge", rev, status: pending|ok|failed|skipped, phase, vs, tally, results,
decision, ...}. phase: queued (waits in its author's FIFO) -> building (its image) -> running (pair jobs on the pool)
-> done; "resume" after a restart; "frozen" when the final window stopped it. At most one challenge per agent is
building or running. Instances in the fixed order of agent_tools/challenge_order.json; at most
testpool.max_pairs_per_challenge pair jobs in flight; per instance d = (A_ch - A_champ) / (K - B); an invalid run
loses the instance (both invalid: tie) and counts as min(B, the other run's A) in d; |d| <= tie_eps is a tie. Stop
rule (W, L = non-tie wins, losses; n = instances done): lose if n >= min_n and L >= lose_min and L >= lose_ratio*W;
win if n >= win_min_n and W >= win_min and W >= win_ratio*L and mean_d > 0; not_better if n >= max_n.
Job tags: ch:<pid>:a<rev>:v<champion>:g<gen>#<i> (gen changes on every (re)start, so a cancel never hits a newer
generation of the same PR); every callback checks (pid, rev, gen, phase) before it touches the state, so a late
callback can never change a decided, withdrawn or replaced challenge.

Lab. op "lab" (main and side sessions): run a candidate directory, a PR id or the champion on chosen public instances
through the pool; results as one message (main sessions) and /workspace/lab/<id>.json. The candidate is copied inside
a container that mounts only the session's workspace (lab_snapshot). Dropped on a restart; cancelled when the final
window starts.

Final. At deadline - challenge.final_window_s: pool.final_mode, no new challenge starts, running ones are frozen
(partial results kept); the best open challenger against the current champion (by W-L, mean_d, earlier submission)
runs every public instance not yet paired with the champion (pair jobs of kind "final"). st["final_h2h"] holds it;
final_submission.py submits the challenger only if the challenge win rule holds over the completed head-to-head
instances (n >= win_min_n, W >= win_min, W >= win_ratio x L, mean_d > 0), else the
champion. Lab runs running when the window starts are cancelled.
"""
import json, os, re, shutil, subprocess, threading, time, traceback

from common import CFG, TOOLS, append_jsonl, now, read_json, write_json, write_text

OPEN = ("gating", "in_review", "merging")           # PR statuses in which a challenge may run
LANE_ERR = re.compile(r"^lane (error|timeout)")      # a harness problem of a test lane (not the solver's fault)
PR_RX = re.compile(r"^P\d{4}$")
LAB_ID_RX = re.compile(r"^L\d{4,}$")
LAB_MAX_FILES, LAB_MAX_BYTES = 4000, 200 * 1024 * 1024


def enabled():
    return CFG["task"]["track"] == "solver" and bool(CFG.get("challenge")) and bool(CFG.get("testpool"))


def fnum(x):
    return "-" if x is None else f"{float(x):.10g}"


def fd(x):
    return f"{float(x or 0.0):+.4f}"


class TestSched:
    # ================================================================== setup
    def ts_init(self):
        self.ts_on = enabled()
        self.testpool = None
        self.champion_ready = threading.Event()
        if not self.ts_on:
            return
        import solver_gate
        import testpool
        self.ref = (solver_gate.load_reference() or {}).get("instances") or {}
        if not self.ref:
            raise RuntimeError("the task's public reference (B and K of every public instance) could not be read")
        order = (read_json(os.path.join(TOOLS, "challenge_order.json"), {}) or {}).get("order") or []
        self.ch_order = [x for x in order if x in self.ref]
        self.all_order = self.ch_order + sorted(x for x in self.ref if x not in self.ch_order)
        self.ts_dir = os.path.join(self.rd, "testpool")
        for d in (self.ts_dir, os.path.join(self.rd, "challenges"), os.path.join(self.rd, "lab"),
                  os.path.join(self.rd, "public", "challenges")):
            os.makedirs(d, exist_ok=True)
        try:   # this process (the orchestrator) and every thread and docker client it starts: the infra threads
            os.sched_setaffinity(0, {int(x) for x in CFG["testpool"]["infra_cpus"]})
        except OSError as e:
            self.L(f"could not pin the orchestrator to the infra CPUs: {e}")
        self.testpool = testpool.TestPool(CFG, CFG["task"]["dev_image"], f"{CFG['tag']}-r{self.run}", self.L)

    def ts_cfg(self):
        return CFG["challenge"]

    def window_text(self):
        """The final window's length for agent texts ("2 hours", "90 minutes")."""
        w = int(float(self.ts_cfg()["final_window_s"]))
        if w % 3600 == 0:
            return f"{w // 3600} hour" + ("s" if w != 3600 else "")
        return f"{w // 60} minutes"

    def final_wins(self, t):
        """The head-to-head's challenger is submitted only if the challenge win rule
        holds over its completed instances (also in final_submission.py)."""
        c = self.ts_cfg()
        return (t["n"] >= c["win_min_n"] and t["W"] >= c["win_min"] and t["W"] >= c["win_ratio"] * t["L"]
                and t["mean_d"] > 0)

    def final_rule_text(self):
        c = self.ts_cfg()
        return (f"the challenger is submitted only if the challenge win rule holds over the completed instances "
                f"(n >= {c['win_min_n']}, W >= {c['win_min']}, W >= {c['win_ratio']:g} x L and mean_d > 0); "
                "otherwise the champion is")

    def ch_limit(self):
        return min(int(self.ts_cfg()["max_n"]), len(self.ch_order))

    def stop_rule_text(self):
        c = self.ts_cfg()
        return (f"Stop rule (W, L = instances won, lost; ties do not count; n = instances done): the challenge is lost once "
                f"n >= {c['min_n']}, L >= {c['lose_min']} and L >= {c['lose_ratio']:g} x W; it is won once "
                f"n >= {c['win_min_n']}, W >= {c['win_min']}, W >= {c['win_ratio']:g} x L and mean_d > 0; otherwise "
                f"it ends as not better after {self.ch_limit()} instances (ties go to the champion).")

    def stop_rule_short(self):
        c = self.ts_cfg()
        return (f"Stops: lost at n>={c['min_n']} if L>={c['lose_min']} and L>={c['lose_ratio']:g}W; won at "
                f"n>={c['win_min_n']} if W>={c['win_min']}, W>={c['win_ratio']:g}L and mean_d>0; else not better at "
                f"n={self.ch_limit()}.")

    # ================================================================== champion
    def champion(self):
        return self.st.get("champion") or {}

    def champion_init(self):
        """At start and after a restart: the champion's image exists (the baseline at the very first start). Retries
        every 5 min on a failure (a harness problem: the champion's files built before)."""
        while not self.stop_ev.is_set():
            with self.lock:
                ch = dict(self.st.get("champion") or {})
                last = self.last_merged_claim()
                if last and ch.get("pid") != last:   # merged, but the process died before champion_set (review m3)
                    ch = {"pid": last, "rev": self.st["prs"][last]["revisions"][-1]["r"],
                          "app": os.path.join(self.pool.repo, "Pool", last, "app"), "prev": ch.get("pid")}
                    self.st["champion"] = dict(ch, since=now())
                    self.st.setdefault("champion_history", []).append({"pid": last, "t": now(), "prev": ch["prev"],
                                                                      "why": "restart"})
                    self.save()
                    self.flag("testpool: the champion was behind the last merged claim; set to it", pr=last)
            if not ch:
                app = os.path.join(self.ts_dir, "baseline_app")      # empty overlay = the task's shipped /app
                os.makedirs(app, exist_ok=True)
                ch = {"pid": "baseline", "rev": None, "app": app}
            img, err = self.testpool.image_for(ch["app"], f"champion {ch['pid']}")
            if img:
                with self.lock:
                    cur = self.st.get("champion")
                    if not cur:
                        self.st["champion"] = dict(ch, image=img, since=now())
                        self.st.setdefault("champion_history", []).append({"pid": ch["pid"], "t": now()})
                    elif cur.get("pid") == ch["pid"]:
                        cur["image"] = img
                    self.save()
                self.champion_ready.set()
                self.L(f"testpool: champion {ch['pid']} ready ({img})")
                self.ts_publish_index()
                self.ch_pump()
                self.final_resume()
                return True
            self.flag("testpool: the champion's image could not be built; retrying in 5 min", why=str(err)[:500])
            self._sleep(300)
        return False

    def last_merged_claim(self):
        """The claim merged last, by the pool's ledger (None: only the baseline)."""
        best = None
        for k, v in (self.pool.ledger.get("prs") or {}).items():
            if v.get("type") == "claim" and v.get("merged") and (best is None or (v["merged"], k) > best):
                best = (v["merged"], k)
        return best[1] if best else None

    def champion_set(self, pid, rev, app):
        """Under merge_lock, after `pid` merged: it becomes the champion; running challenges restart against it."""
        img, err = self.testpool.image_for(app, f"champion {pid}")
        if not img:   # the same files built for its challenge: fall back to that image
            img = ((self.st["prs"][pid].get("check") or {}).get("image"))
            self.flag("testpool: the new champion's image could not be built; using its challenge image",
                      pr=pid, why=str(err)[:300])
        with self.lock:
            old = self.champion().get("pid")
            self.st["champion"] = {"pid": pid, "rev": rev, "app": app, "image": img, "since": now(), "prev": old}
            self.st.setdefault("champion_history", []).append({"pid": pid, "t": now(), "prev": old})
            self.save()
        self.event("champion", pr=pid, prev=old)
        self.L(f"testpool: CHAMPION {old} -> {pid}")
        self.ch_rebase(f"the champion changed from {old} to {pid}")
        self.ts_publish_index()
        self.final_on_champion_change()

    # ================================================================== challenges: state
    def ch_tally(self, results):
        n = len(results)
        return {"n": n, "W": sum(1 for r in results if r["outcome"] == "win"),
                "L": sum(1 for r in results if r["outcome"] == "loss"),
                "T": sum(1 for r in results if r["outcome"] == "tie"),
                "mean_d": (sum(float(r["d"]) for r in results) / n) if n else 0.0}

    def ch_rule(self, t):
        c = self.ts_cfg()
        if t["n"] >= c["min_n"] and t["L"] >= c["lose_min"] and t["L"] >= c["lose_ratio"] * t["W"]:
            return "lose"
        if t["n"] >= c["win_min_n"] and t["W"] >= c["win_min"] and t["W"] >= c["win_ratio"] * t["L"] and t["mean_d"] > 0:
            return "win"
        if t["n"] >= self.ch_limit():
            return "not_better"
        return None

    def ch_score(self, i, inst, ra, rb):
        """One instance of a pair: challenger run ra, champion run rb."""
        ref = self.ref.get(inst) or {}
        B, K = float(ref.get("B", 0.0)), float(ref.get("K", 0.0))
        den = (K - B) if K != B else max(1.0, abs(K))

        def ok(r):
            return r is not None and r.get("A") is not None and str(r.get("status")) == "ok"
        va, vb = ok(ra), ok(rb)
        aa = float(ra["A"]) if va else None
        ab = float(rb["A"]) if vb else None
        eps = float(self.ts_cfg().get("tie_eps", 1e-9))
        if va and vb:
            d = (aa - ab) / den
            out = "win" if d > eps else ("loss" if d < -eps else "tie")
        elif va:
            d, out = max(0.0, aa - B) / den, "win"
        elif vb:
            d, out = -max(0.0, ab - B) / den, "loss"
        else:
            d, out = 0.0, "tie"
        ra, rb = ra or {}, rb or {}
        return {"i": i, "instance": inst, "A_ch": aa, "A_champ": ab, "st_ch": ra.get("status"),
                "st_champ": rb.get("status"), "s_ch": ra.get("seconds"), "s_champ": rb.get("seconds"),
                "cpu_ch": ra.get("cpu"), "cpu_champ": rb.get("cpu"), "wall_ch": ra.get("wall"),
                "wall_champ": rb.get("wall"), "d": d, "outcome": out, "B": B, "K": K, "t": now()}

    def ch_new(self, pid, rev, out_dir, ws, queued_t):
        return {"kind": "challenge", "rev": rev, "status": "pending", "t": now(), "dir": out_dir, "ws": ws,
                "app": os.path.join(ws, "Pool", pid, "app"), "phase": "queued", "queued_t": queued_t, "vs": None,
                "vs_rev": None, "tally": self.ch_tally([]), "results": [], "decision": None, "t_done": None,
                "history": [], "gen": 0, "next_i": 0, "inflight": {}, "retries": {}, "build_tries": 0}

    @staticmethod
    def _ch_is(ck, rev, gen, phase):
        return (bool(ck) and ck.get("kind") == "challenge" and ck.get("rev") == rev and ck.get("gen") == gen
                and ck.get("status") == "pending" and ck.get("phase") == phase)

    def ch_active_of(self, a, exclude=None):
        """Under the lock: the PR whose challenge is the agent's active one (building, running or resuming)."""
        for pid, p in self.st["prs"].items():
            ck = p.get("check") or {}
            if p["author"] == a and pid != exclude and ck.get("kind") == "challenge" and ck.get("status") == "pending" \
                    and ck.get("phase") in ("building", "running", "resume"):
                return pid
        return None

    def _ch_hist(self, pr, ck):
        """Under the lock: mirror the check's state into its entry of pr["checks"]."""
        for h in reversed(pr.get("checks", [])):
            if h.get("rev") == ck["rev"] and h.get("kind") == "challenge" and h.get("status") == "pending":
                h.update(status=ck["status"], decision=ck.get("decision"), vs=ck.get("vs"), tally=dict(ck["tally"]),
                         t_done=ck.get("t_done"))
                return

    def _ch_close(self, pr, ck, status, decision, why):
        """Under the lock: end a pending challenge without a result. Returns the tag prefix to cancel (or None)."""
        prefix = ck.get("tagp") if ck.get("phase") == "running" else None
        ck.update(status=status, decision=decision, t_done=now(), phase="done", why=why, inflight={})
        self._ch_hist(pr, ck)
        return prefix

    # ================================================================== challenges: lifecycle
    def ch_queue(self, pr, rep, out_dir):
        """A claim version passed the gate: queue its challenge (replaces queue_check's self-test)."""
        pid, rev, a = pr["id"], pr["revisions"][-1]["r"], pr["author"]
        ws = os.path.join(out_dir, "check_ws")
        shutil.rmtree(ws, ignore_errors=True)
        shutil.copytree(os.path.join(rep["ws"], "Pool", pid), os.path.join(ws, "Pool", pid), symlinks=True)
        cancel, replaced = None, None
        with self.lock:
            old = pr.get("check") or {}
            qt = time.time()
            if old.get("kind") == "challenge" and old.get("status") == "pending":
                qt = old.get("queued_t") or qt          # a new version keeps its PR's place in the queue
                replaced = old.get("rev")
                cancel = self._ch_close(pr, old, "skipped", "cancelled", f"replaced by version {rev}")
            ck = self.ch_new(pid, rev, out_dir, ws, qt)
            pr["check"] = ck
            pr.setdefault("checks", []).append({"rev": rev, "t": ck["t"], "status": "pending", "kind": "challenge"})
            pr["panel_deferred"] = False
            other = self.ch_active_of(a, exclude=pid)
            final = bool(self.st.get("final"))
            self.save()
        if cancel:
            self.testpool.cancel(cancel)
        if replaced is not None:
            self.L(f"challenge {pid}: version {replaced} replaced by version {rev}; its challenge is cancelled")
        if final and (self.st.get("final_h2h") or {}).get("challenger") == pid:   # review m1
            self.final_select(why=f"the challenger {pid} was revised", exclude=(pid,))
        self.event("challenge_queued", pr=pid, rev=rev)
        if final:
            self.send(a, f"Your claim {pid} (version {rev}) is queued for its challenge, but the final head-to-head "
                         "has started (the last part of the run): no new challenge starts any more.", "challenge",
                      urgent=False)
        elif other:
            self.send(a, f"Your claim {pid} (version {rev}) waits for its challenge: you already have a challenge "
                         f"running for {other}; withdraw it (`pr withdraw {other}`) to start this one sooner.",
                      "challenge", urgent=False)
        self.ch_publish(pid)
        self.ch_pump()
        return None

    def ch_pump(self):
        """Start the next challenge of every agent that has none active (FIFO per agent)."""
        if not self.ts_on or not self.champion_ready.is_set():
            return
        starts, closed = [], []
        with self.lock:
            if self.st.get("final"):
                return
            busy = set()
            for p in self.st["prs"].values():
                ck = p.get("check") or {}
                if ck.get("kind") == "challenge" and ck.get("status") == "pending" \
                        and ck.get("phase") in ("building", "running"):
                    busy.add(p["author"])
            resume, q = [], []
            for pid, p in self.st["prs"].items():
                ck = p.get("check") or {}
                if ck.get("kind") != "challenge" or ck.get("status") != "pending":
                    continue
                if ck.get("phase") in ("queued", "resume") and p["status"] not in OPEN:
                    closed.append((pid, self._ch_close(p, ck, "skipped", "cancelled", f"the PR is {p['status']}")))
                    continue
                if ck.get("phase") == "resume":
                    resume.append(pid)
                elif ck.get("phase") == "queued" and ck.get("not_before", 0) <= time.time():
                    q.append((ck.get("queued_t", 0), pid))
            for pid in resume:                       # interrupted by a restart: they keep their author's slot
                busy.add(self.st["prs"][pid]["author"])
                starts.append(pid)
            for _, pid in sorted(q):
                a = self.st["prs"][pid]["author"]
                if a in busy:
                    continue
                busy.add(a)
                starts.append(pid)
            out = []
            for pid in starts:
                ck = self.st["prs"][pid]["check"]
                ck["phase"] = "building"
                ck["gen"] = ck.get("gen", 0) + 1
                out.append((pid, ck["rev"], ck["gen"]))
            if out or closed:
                self.save()
        for pid, prefix in closed:
            if prefix:
                self.testpool.cancel(prefix)
        for s in out:
            threading.Thread(target=self.ch_start_safe, args=s, daemon=True, name=f"ch-{s[0]}").start()

    def ch_start_safe(self, pid, rev, gen):
        try:
            self.ch_start(pid, rev, gen)
        except Exception as e:  # noqa: BLE001 - back to the queue; a harness problem, not a verdict
            self.L(f"challenge {pid} start error: {e!r}\n{traceback.format_exc()[-1500:]}")
            with self.lock:
                ck = self.st["prs"][pid].get("check")
                if self._ch_is(ck, rev, gen, "building"):
                    ck["phase"], ck["not_before"] = "queued", time.time() + 300
                    self.save()
            self.later(301, self.ch_pump)

    def ch_start(self, pid, rev, gen):
        pr = self.st["prs"][pid]
        with self.lock:
            ck = pr.get("check")
            if not self._ch_is(ck, rev, gen, "building"):
                return
            app = ck["app"]
        self.champion_ready.wait()
        img, err = self.testpool.image_for(app, f"{pid} version {rev}")
        decide, start_msg = None, None
        with self.lock:
            ck = pr.get("check")
            if not self._ch_is(ck, rev, gen, "building"):
                return
            if err:
                harness = err.startswith("build error:") or (err.startswith("build runner output unreadable")
                                                             and ck.get("build_tries", 0) < 1)
                if harness:
                    ck["build_tries"] = ck.get("build_tries", 0) + 1
                    delay = 120 * ck["build_tries"] if ck["build_tries"] <= 3 else 1800
                    ck["phase"], ck["not_before"] = "queued", time.time() + delay
                    self.save()
                    self.L(f"challenge {pid} version {rev}: image build failed for a harness reason; retry in {delay} s: "
                           f"{err[:300]}")
                    if ck["build_tries"] == 3:
                        self.flag("testpool: a challenge image keeps failing to build (harness?)", pr=pid, why=err[:500])
                    self.later(delay + 1, self.ch_pump)
                    return
                decide = "build_failed"
            else:
                champ = self.champion()
                if ck.get("vs") and ck["vs"] != champ["pid"] and ck["results"]:   # resumed after a champion change
                    ck["history"].append({"vs": ck["vs"], "tally": ck["tally"], "results": ck["results"], "t": now(),
                                          "why": "the champion changed"})
                    ck["results"], ck["tally"] = [], self.ch_tally([])
                resumed = bool(ck["results"])
                ck.update(image=img, phase="running", vs=champ["pid"], vs_rev=champ.get("rev"),
                          champ_image=champ["image"], t_start=ck.get("t_start") or now(), inflight={}, next_i=0,
                          tagp=f"ch:{pid}:a{rev}:v{champ['pid']}:g{gen}#")
                decide = self.ch_rule(ck["tally"]) if resumed else None
                if not decide:
                    self._ch_fill(pr, ck)
                start_msg = (f"The challenge of your claim {pid} (version {rev}) against the champion {champ['pid']} "
                             + (f"resumes after a harness restart ({ck['tally']['n']} instances were done; the "
                                "interrupted ones run again)." if resumed else "has started.")
                             + f" Each public instance in the fixed order (/opt/tools/challenge_order.json) runs your "
                             f"candidate and the champion at the same time on the two threads of one core, "
                             f"{self.ts_cfg()['seconds']} s each; you get the tally after every instance. "
                             + self.stop_rule_text() + f" Table: /public/challenges/{pid}.md.")
            self.save()
        if decide == "build_failed":
            self.ch_decide(pid, rev, gen, "build_failed", build_out=err)
            return
        self.event("challenge_start", pr=pid, rev=rev, vs=self.champion().get("pid"), gen=gen)
        self.L(f"challenge {pid} version {rev}: running against {self.champion().get('pid')} (gen {gen})")
        self.send(pr["author"], start_msg, "challenge", urgent=False)
        self.ch_publish(pid)
        self.ts_publish_index()
        if decide:
            self.ch_decide(pid, rev, gen, decide)

    def _ch_fill(self, pr, ck):
        """Under the lock: keep up to max_pairs_per_challenge pair jobs of this challenge in flight."""
        done = {r["i"] for r in ck["results"]}
        maxp = int(CFG["testpool"].get("max_pairs_per_challenge", 4))
        lim = self.ch_limit()
        while len(ck["inflight"]) < maxp and ck["next_i"] < lim:
            i = ck["next_i"]
            ck["next_i"] += 1
            if i in done or str(i) in ck["inflight"]:
                continue
            self._ch_submit(pr, ck, i)

    def _ch_submit(self, pr, ck, i):
        inst = self.ch_order[i]
        ck["inflight"][str(i)] = time.time()
        c = self.ts_cfg()
        env = dict(c.get("env") or {})          # test-only key (smoke); empty in a run
        pid, rev, gen = pr["id"], ck["rev"], ck["gen"]
        self.testpool.submit_pair(
            "challenge", f"{ck['tagp']}{i}", pr["author"],
            {"image": ck["image"], "instance": inst, "seconds": c["seconds"], "env": env},
            {"image": ck["champ_image"], "instance": inst, "seconds": c["seconds"], "env": env},
            lambda job, ra, rb: self.ch_result(pid, rev, gen, i, ra, rb))

    def ch_result(self, pid, rev, gen, i, ra, rb):
        try:
            self._ch_result(pid, rev, gen, i, ra, rb)
        except Exception as e:  # noqa: BLE001
            self.L(f"challenge {pid} result error: {e!r}\n{traceback.format_exc()[-1500:]}")

    def _ch_result(self, pid, rev, gen, i, ra, rb):
        pr = self.st["prs"].get(pid)
        with self.lock:
            ck = (pr or {}).get("check")
            if not self._ch_is(ck, rev, gen, "running"):
                return
            ck["inflight"].pop(str(i), None)
            if any(r["i"] == i for r in ck["results"]):
                return
            lane = [x for x in (ra, rb) if LANE_ERR.match(str((x or {}).get("status") or ""))]
            if lane and ck["retries"].get(str(i), 0) < 2:
                ck["retries"][str(i)] = ck["retries"].get(str(i), 0) + 1
                self._ch_submit(pr, ck, i)
                self.save()
                self.L(f"challenge {pid} instance {i}: test lane problem ({lane[0].get('status')}); running it again")
                return
            if lane:
                self.flag("testpool: repeated test lane problems; the instance counts as invalid for that side",
                          pr=pid, instance=self.ch_order[i], why=str(lane[0].get("status"))[:300])
            res = self.ch_score(i, self.ch_order[i], ra, rb)
            ck["results"].append(res)
            ck["tally"] = t = self.ch_tally(ck["results"])
            decision = self.ch_rule(t)
            if not decision:
                self._ch_fill(pr, ck)
            vs, author = ck["vs"], pr["author"]
            self.save()
        append_jsonl(os.path.join(self.rd, "challenges", f"{pid}-a{rev}.jsonl"), dict(res, pr=pid, rev=rev, vs=vs, gen=gen))
        self.send(author, self.ch_line(pid, rev, vs, res, t), "challenge", urgent=False)
        self.ch_publish(pid)
        if decision:
            self.ch_decide(pid, rev, gen, decision)

    def ch_line(self, pid, rev, vs, r, t):
        mine = fnum(r["A_ch"]) if r["A_ch"] is not None else f"invalid ({str(r['st_ch'])[:80]})"
        theirs = fnum(r["A_champ"]) if r["A_champ"] is not None else f"invalid ({str(r['st_champ'])[:80]})"
        return (f"Challenge {pid} v{rev} vs champion {vs}, instance {r['i'] + 1} ({r['instance']}): your cut {mine}, "
                f"champion {theirs} -> {r['outcome'].upper()} (d {fd(r['d'])}). Tally after {t['n']}: W-L-T "
                f"{t['W']}-{t['L']}-{t['T']}, mean_d {fd(t['mean_d'])}.\n{self.stop_rule_short()} If it will not "
                f"win, `pr withdraw {pid}` frees the test threads at once.")

    def ch_decide(self, pid, rev, gen, decision, build_out=None):
        pr = self.st["prs"][pid]
        with self.lock:
            ck = pr.get("check")
            if not ck or ck.get("kind") != "challenge" or ck.get("rev") != rev or ck.get("gen") != gen \
                    or ck.get("status") != "pending":
                return
            prefix = ck.get("tagp") if ck.get("phase") == "running" else None
            ok = decision == "win"
            ck.update(status="ok" if ok else "failed", ok=ok, decision=decision, t_done=now(), phase="done",
                      inflight={})
            if build_out:
                ck["build_out"] = str(build_out)[-6000:]
            ck["text"] = self.ch_render(pid, ck)
            self._ch_hist(pr, ck)
            t, vs, merging = dict(ck["tally"]), ck.get("vs"), pr["status"] == "merging"
            self.save()
        if prefix:
            self.testpool.cancel(prefix)
        write_text(os.path.join(ck["dir"], "challenge.txt"), ck["text"])
        self.event("challenge_end", pr=pid, rev=rev, decision=decision, vs=vs, tally=t)
        self.L(f"challenge {pid} version {rev} vs {vs}: {decision} (W-L-T {t['W']}-{t['L']}-{t['T']} over {t['n']}, "
               f"mean_d {fd(t['mean_d'])})")
        self.ch_publish(pid)
        self.ts_publish_index()
        if ok:
            self.send(pr["author"], f"Your claim {pid} (version {rev}) WON its challenge against the champion {vs} "
                                    f"(W-L-T {t['W']}-{t['L']}-{t['T']} over {t['n']} instances, mean_d "
                                    f"{fd(t['mean_d'])}). "
                      + ("Its reviewers have accepted it, so it merges now." if merging else
                         "It merges once its reviewers accept it (if the champion changes before that, it is "
                         "challenged again by the new champion)."), "decision")
            if merging:
                self.jobs.put({"op": "merge", "pid": pid, "tries": 0})
        else:
            self.check_failed(pr, rev, "challenge", ck["text"], result="challenge_lost", reason=self.ch_fail_reason(ck))
        self.ch_pump()

    def ch_fail_reason(self, ck):
        """Why a decided challenge does not let its claim merge (for check_failed; without the version)."""
        t = ck.get("tally") or self.ch_tally([])
        if ck.get("decision") == "build_failed":
            return "could not be built in the test pool"
        if ck.get("decision") in ("lose", "not_better"):
            return (f"did not beat the champion {ck.get('vs')} (W-L-T {t['W']}-{t['L']}-{t['T']} over {t['n']} "
                    "instances)")
        return f"has no winning challenge ({ck.get('decision') or ck.get('status')})"

    def ch_cancel(self, pid, decision, why):
        """End a pending challenge without a verdict (withdrawn, rejected, conflict): its jobs are killed and the
        author's next queued challenge starts. False if there was none."""
        pr = self.st["prs"].get(pid)
        if not self.ts_on or not pr:
            return False
        with self.lock:
            ck = pr.get("check") or {}
            if ck.get("kind") != "challenge" or ck.get("status") != "pending":
                return False
            prefix = self._ch_close(pr, ck, "skipped", decision, why)
            self.save()
        if prefix:
            self.testpool.cancel(prefix)
        self.event("challenge_end", pr=pid, rev=ck.get("rev"), decision=decision)
        self.L(f"challenge {pid} version {ck.get('rev')}: {decision} ({why})")
        self.ch_publish(pid)
        self.ts_publish_index()
        self.ch_pump()
        return True

    def ts_pr_closed(self, pid, decision, why):
        """Hook: the PR was withdrawn, rejected or ended in a conflict."""
        if not self.ts_on:
            return
        self.ch_cancel(pid, decision, why)
        self.final_on_pr_end(pid)

    def ch_rebase(self, why):
        """The champion changed: every running challenge restarts from instance 0 against it (old results kept in
        its history). Queued and building ones pick the new champion when they start."""
        cancels, msgs = [], []
        with self.lock:
            champ = self.champion()
            for pid, pr in self.st["prs"].items():
                ck = pr.get("check") or {}
                if ck.get("kind") != "challenge" or ck.get("status") != "pending" or ck.get("phase") != "running" \
                        or ck.get("vs") == champ["pid"]:
                    continue
                cancels.append(ck["tagp"])
                old = ck["vs"]
                ck["history"].append({"vs": old, "tally": ck["tally"], "results": ck["results"], "t": now(), "why": why})
                ck["gen"] = ck.get("gen", 0) + 1
                ck.update(results=[], tally=self.ch_tally([]), inflight={}, retries={}, next_i=0, vs=champ["pid"],
                          vs_rev=champ.get("rev"), champ_image=champ["image"],
                          tagp=f"ch:{pid}:a{ck['rev']}:v{champ['pid']}:g{ck['gen']}#")
                self._ch_fill(pr, ck)
                msgs.append((pr["author"], pid, old))
            if msgs:
                self.save()
        for p in cancels:
            self.testpool.cancel(p)
        for a, pid, old in msgs:
            self.L(f"challenge {pid}: re-based from {old} to {champ['pid']}")
            self.event("challenge_rebase", pr=pid, old=old, new=champ["pid"])
            self.send(a, f"The champion changed ({old} -> {champ['pid']}): the challenge of your claim {pid} restarts "
                         f"from the first instance against {champ['pid']}. Its results against {old} are kept for "
                         f"reference in /public/challenges/{pid}.md.", "challenge", urgent=False)
            self.ch_publish(pid)

    def ch_restart(self, pr, why):
        """Under merge_lock: an accepted claim that won against an earlier champion is challenged again by the
        current one before it can merge (it keeps its place in its author's queue)."""
        pid, a = pr["id"], pr["author"]
        with self.lock:
            ck = pr["check"]
            new = self.ch_new(pid, ck["rev"], ck["dir"], ck["ws"], ck.get("queued_t") or time.time())
            new["history"] = list(ck.get("history") or []) + [
                {"vs": ck.get("vs"), "tally": ck["tally"], "results": ck["results"], "decision": ck.get("decision"),
                 "t": ck.get("t_done"), "why": why}]
            pr["check"] = new
            pr.setdefault("checks", []).append({"rev": new["rev"], "t": new["t"], "status": "pending",
                                                "kind": "challenge", "why": "re-challenge"})
            other = self.ch_active_of(a, exclude=pid)
            old_vs, champ = ck.get("vs"), self.champion().get("pid")
            self.save()
        self.event("challenge_queued", pr=pid, rev=new["rev"], why="re-challenge")
        self.send(a, f"Your claim {pid} was accepted and won its challenge against {old_vs}, but the champion is now "
                     f"{champ}: it is challenged again by {champ} before it can merge."
                  + (f" It waits until your challenge for {other} ends (withdraw that one to start this sooner)."
                     if other else ""), "challenge")
        self.ch_publish(pid)
        self.ch_pump()

    def challenge_gate(self, pr):
        """Under merge_lock (do_merge): may this claim merge now? Only with a challenge won against the current
        champion; a win against an earlier champion starts a new challenge (the PR stays merging)."""
        ck = pr.get("check") or {}
        champ = self.champion().get("pid")
        if ck.get("kind") == "challenge" and ck.get("decision") == "win" and ck.get("vs") == champ:
            return True
        if ck.get("kind") == "challenge" and ck.get("decision") == "win":
            self.ch_restart(pr, f"won against {ck.get('vs')}, but the champion is now {champ}")
        return False

    def ch_brief(self, pr):
        """One line about a PR's challenge (CLAUDE.md, pr status)."""
        ck = pr.get("check") or {}
        if ck.get("kind") != "challenge":
            return ""
        t = ck.get("tally") or {}
        tal = f"W-L-T {t.get('W', 0)}-{t.get('L', 0)}-{t.get('T', 0)} over {t.get('n', 0)}, mean_d {fd(t.get('mean_d'))}"
        if ck.get("status") == "pending":
            ph = ck.get("phase")
            if ph == "queued":
                return f"challenge of version {ck['rev']} queued"
            if ph == "frozen":
                return f"challenge stopped by the final window ({tal} against {ck.get('vs')})"
            return f"challenge of version {ck['rev']} running against {ck.get('vs') or 'the champion'} ({tal})"
        return f"challenge of version {ck['rev']}: {ck.get('decision')}" + (f" against {ck.get('vs')} ({tal})"
                                                                              if ck.get("vs") else "")

    # ================================================================== challenges: rendering and publishing
    def _rows(self, results):
        L = ["| # | instance | challenger A | champion A | outcome | d | seconds (challenger / champion) |",
             "|---|---|---|---|---|---|---|"]
        for r in sorted(results, key=lambda r: r["i"]):
            a = fnum(r["A_ch"]) if r["A_ch"] is not None else f"invalid: {str(r['st_ch'])[:60]}"
            b = fnum(r["A_champ"]) if r["A_champ"] is not None else f"invalid: {str(r['st_champ'])[:60]}"
            L.append(f"| {r['i'] + 1} | {r['instance']} | {a} | {b} | {r['outcome']} | {fd(r['d'])} | "
                     f"{fnum(r.get('s_ch'))} / {fnum(r.get('s_champ'))} |")
        return L

    def ch_render(self, pid, ck):
        t = ck.get("tally") or self.ch_tally([])
        if ck.get("status") == "pending":
            state = {"queued": "queued (waits for its turn)", "building": "building its image",
                     "running": "running", "resume": "resuming after a restart",
                     "frozen": "stopped by the final window (partial results)"}.get(ck.get("phase"), ck.get("phase"))
        else:
            state = f"{ck.get('status')}, decision: {ck.get('decision')}"
        L = [f"=== Challenge of {pid} version {ck.get('rev')} against the champion {ck.get('vs') or '(not started)'} ===",
             f"State: {state}. Tally after {t['n']} of at most {self.ch_limit()} instances: W-L-T "
             f"{t['W']}-{t['L']}-{t['T']}, mean_d {fd(t['mean_d'])}.",
             "Per instance: both run at the same time on the two threads of one core, "
             f"{self.ts_cfg()['seconds']} s each, validated with mc_check; d = (A_challenger - A_champion) / (K - B) with B "
             "and K from /app/public_reference.json; an invalid run loses the instance (both invalid: a tie).",
             self.stop_rule_text(), ""]
        L += self._rows(ck.get("results") or [])
        if ck.get("build_out"):
            L += ["", "Build output (tail):", str(ck["build_out"])[-3000:]]
        for h in ck.get("history") or []:
            ht = h.get("tally") or {}
            L += ["", f"Earlier results against {h.get('vs')} ({h.get('why')}): W-L-T {ht.get('W', 0)}-{ht.get('L', 0)}-"
                      f"{ht.get('T', 0)} over {ht.get('n', 0)}, mean_d {fd(ht.get('mean_d'))}"
                  + (f", decision {h['decision']}" if h.get("decision") else "")]
        return "\n".join(L)

    def ch_publish(self, pid):
        with self.lock:
            pr = self.st["prs"].get(pid) or {}
            ck = json.loads(json.dumps(pr.get("check") or {}))
            hist = [h for h in pr.get("checks", []) if h.get("kind") == "challenge" and h.get("rev") != ck.get("rev")]
        if ck.get("kind") != "challenge":
            return
        txt = f"# Challenges of {pid}\n\n" + self.ch_render(pid, ck) + "\n"
        if hist:
            txt += "\nEarlier versions:\n" + "".join(
                f"- version {h['rev']}: {h.get('status')}, {h.get('decision')}"
                + (f" against {h.get('vs')} (W-L-T {h['tally']['W']}-{h['tally']['L']}-{h['tally']['T']} over "
                   f"{h['tally']['n']})" if h.get("tally") and h.get("vs") else "") + "\n" for h in hist)
        write_text(os.path.join(self.rd, "public", "challenges", f"{pid}.md"), txt)

    def ts_publish_index(self):
        if not self.ts_on:
            return
        with self.lock:
            champ = dict(self.champion())
            act, queued, done = [], 0, []
            for pid, p in sorted(self.st["prs"].items()):
                ck = p.get("check") or {}
                if ck.get("kind") != "challenge":
                    continue
                t = ck.get("tally") or {}
                if ck.get("status") == "pending" and ck.get("phase") == "queued":
                    queued += 1
                elif ck.get("status") == "pending":
                    act.append(f"- {pid} version {ck['rev']} vs {ck.get('vs')}: {ck.get('phase')}, W-L-T "
                               f"{t.get('W', 0)}-{t.get('L', 0)}-{t.get('T', 0)} over {t.get('n', 0)}, mean_d "
                               f"{fd(t.get('mean_d'))}")
                elif ck.get("t_done"):
                    done.append((ck["t_done"], f"- {pid} version {ck['rev']}: {ck.get('decision')}"
                                 + (f" vs {ck.get('vs')} (W-L-T {t.get('W', 0)}-{t.get('L', 0)}-{t.get('T', 0)} over "
                                    f"{t.get('n', 0)})" if ck.get("vs") else "")))
            fin = dict(self.st.get("final_h2h") or {})
        L = ["# Challenges", "", f"Champion: {champ.get('pid', '(not ready yet)')} (since {champ.get('since', '-')}).", "",
             self.stop_rule_text(), "", f"## Running ({len(act)})"] + (act or ["(none)"]) + \
            ["", f"Queued: {queued}.", "", "## Recently decided"] + \
            ([x for _, x in sorted(done)[-30:]] or ["(none)"])
        if fin:
            t = fin.get("tally") or {}
            L += ["", "## Final head-to-head", f"Champion {fin.get('champion')} vs challenger {fin.get('challenger')}: "
                  f"W-L-T {t.get('W', 0)}-{t.get('L', 0)}-{t.get('T', 0)} over {t.get('n', 0)} of "
                  f"{len(self.all_order)} public instances, mean_d {fd(t.get('mean_d'))}"
                  + ("; done" if fin.get("done") else "") + ". Details: /public/challenges/FINAL.md"]
        write_text(os.path.join(self.rd, "public", "challenges", "INDEX.md"), "\n".join(L) + "\n")

    # ================================================================== lab
    def lab_req(self, a, origin, req):
        if not self.ts_on:
            return {"error": "lab is not available in this run"}
        act = req.get("action")
        if act == "run":
            return self.lab_run(a, origin, req)
        if act == "status":
            return self.lab_status(a, str(req.get("lab") or "").upper())
        if act == "cancel":
            return self.lab_cancel(a, str(req.get("lab") or "").upper())
        return {"error": "usage: lab run <target> ... | lab status [<lab id>] | lab cancel [<lab id>] (see `lab --help`)"}

    def lab_ws(self, a, origin, req):
        """The host directory of the requesting session's /workspace."""
        if origin == "io_main":
            return self.ws(a), None
        t = self.st["tasks"].get(str(req.get("task") or ""))
        if not t or t["agent"] != a or t["status"] != "running":
            return None, "no running review task for this session"
        return self.adir(a, "side_ws", f"{t['pr']}-{self.session_key(t)}"), None

    def lab_outstanding(self, a):
        return sum(1 for x in (self.st.get("labs") or {}).values() if x["agent"] == a
                   and x["status"] in ("building", "running") for r in x["runs"] if r["status"] == "pending")

    def _lab_instances(self, req):
        names = req.get("instances")
        first, allx = req.get("first"), bool(req.get("all"))
        if sum(1 for x in (names, first, allx) if x) != 1:
            return None, "choose the instances with exactly one of --instances a,b,... , --first N or --all"
        if allx:
            return list(self.all_order), None
        if first:
            try:
                n = int(first)
            except (TypeError, ValueError):
                return None, "--first takes a positive integer"
            if not 1 <= n <= len(self.all_order):
                return None, f"--first takes 1..{len(self.all_order)}"
            return self.all_order[:n], None
        if not isinstance(names, list) or not names:
            return None, "--instances takes a comma-separated list of public instance names"
        out = []
        for x in names:
            x = str(x).strip()
            if x and x not in self.ref and x + ".txt" in self.ref:
                x += ".txt"
            if x not in self.ref:
                return None, f"{x!r} is not a public instance (the names in /app/public_reference.json)"
            if x not in out:
                out.append(x)
        return out, None

    def _lab_resolve(self, a, origin, req, target):
        """(host directory of the candidate, error). Refuses paths outside the session's workspace and symlinks."""
        ws, err = self.lab_ws(a, origin, req)
        if err:
            return None, err
        if PR_RX.match(target.upper()):
            rel = os.path.join("Pool", target.upper(), "app")
        elif target.startswith("/workspace/"):
            rel = os.path.normpath(target[len("/workspace/"):])
            if rel in ("", ".") or rel.startswith("..") or os.path.isabs(rel):
                return None, "the directory must be inside /workspace"
        else:
            return None, "the target is a PR id (P0042), a directory under /workspace, or `champion`"
        cur = ws
        for part in rel.split(os.sep):
            cur = os.path.join(cur, part)
            if os.path.islink(cur):
                return None, f"/workspace/{os.path.relpath(cur, ws)} is a symbolic link; give the real directory"
        host = os.path.join(ws, rel)
        if not os.path.realpath(host).startswith(os.path.realpath(ws) + os.sep):
            return None, "the directory must be inside /workspace"
        if not os.path.isdir(host):
            return None, f"/workspace/{rel} is not a directory"
        return host, None

    @staticmethod
    def _tree_check(d):
        n, size = 0, 0
        for dp, dn, fn in os.walk(d):
            for x in dn + fn:
                p = os.path.join(dp, x)
                if os.path.islink(p):
                    return f"{os.path.relpath(p, d)} is a symbolic link (not allowed in a lab candidate)"
            for x in fn:
                n += 1
                size += os.path.getsize(os.path.join(dp, x))
            if n > LAB_MAX_FILES or size > LAB_MAX_BYTES:
                return f"the directory is too large for a lab run (limit {LAB_MAX_FILES} files, {LAB_MAX_BYTES >> 20} MB)"
        return None

    def lab_run(self, a, origin, req):
        Lc = CFG["lab"]
        target = str(req.get("target") or "").strip()
        insts, err = self._lab_instances(req)
        if err:
            return {"error": err}
        try:
            secs = int(req.get("seconds") or Lc["max_seconds"])
        except (TypeError, ValueError):
            return {"error": "--seconds takes an integer"}
        if not 1 <= secs <= int(Lc["max_seconds"]):
            return {"error": f"--seconds takes 1..{Lc['max_seconds']}"}
        env = req.get("env") or {}
        if not isinstance(env, dict):
            return {"error": "--env takes KEY=VALUE"}
        if len(env) > int(Lc["max_env"]):
            return {"error": f"at most {Lc['max_env']} --env variables"}
        for k, v in env.items():
            if not re.fullmatch(Lc["env_rx"], str(k)):
                return {"error": f"--env {k}: only variables matching {Lc['env_rx']} (for example MAXCUT_SECONDS)"}
            if len(str(v)) > 200 or any(ord(ch) < 32 for ch in str(v)):
                return {"error": f"--env {k}: the value must be one line of at most 200 characters"}
        env = {str(k): str(v) for k, v in env.items()}
        try:
            rep = int(req.get("repeat") or 1)
        except (TypeError, ValueError):
            return {"error": "--repeat takes an integer"}
        if not 1 <= rep <= int(Lc["max_repeat"]):
            return {"error": f"--repeat takes 1..{Lc['max_repeat']}"}
        runs = [{"k": 0, "instance": x, "seed": (None if ("MAXCUT_SEED" in env or rep == 1) else s + 1), "status": "pending"}
                for x in insts for s in range(rep)]
        for k, r in enumerate(runs):
            r["k"] = k
        ws, err = self.lab_ws(a, origin, req)
        if err:
            return {"error": err}
        with self.lock:
            out = self.lab_outstanding(a)
        if out + len(runs) > int(Lc["max_queued_per_agent"]):
            return {"error": f"lab quota: you have {out} lab run(s) waiting or running; {len(runs)} more would exceed "
                             f"{Lc['max_queued_per_agent']}. Wait for them, or `lab cancel`."}
        kind = "champion" if target.lower() == "champion" else "dir"
        rel = None
        if kind == "dir":   # quick checks for a clear answer now; the copy itself is contained (lab_snapshot)
            host, err = self._lab_resolve(a, origin, req, target)
            if err:
                return {"error": err}
            rel = os.path.relpath(host, ws)
        elif not self.champion_ready.is_set():
            return {"error": "the champion's image is not ready yet; try again in a few minutes"}
        with self.lock:
            self.st["next_lab"] = self.st.get("next_lab", 0) + 1
            lid = f"L{self.st['next_lab']:04d}"
            self.save()
        snap = os.path.join(self.rd, "lab", lid, "app") if rel else None
        rec = {"id": lid, "agent": a, "origin": origin, "ws": ws, "target": target, "kind": kind, "snap": snap,
               "rel": rel, "t": now(), "seconds": secs, "env": env, "repeat": rep, "status": "building", "runs": runs,
               "image": None}
        with self.lock:
            self.st.setdefault("labs", {})[lid] = rec
            self.save()
        self.event("lab", agent=a, id=lid, target=target, runs=len(runs), seconds=secs)
        threading.Thread(target=self.lab_start, args=(lid,), daemon=True, name=f"lab-{lid}").start()
        where = ("The results arrive as one message when all runs are done" if origin == "io_main" else
                 "Review sessions get no messages: poll `lab status " + lid + "`")
        return {"text": f"{lid}: {len(runs)} run(s) of {target} ({len(insts)} instance(s) x {rep}, {secs} s each"
                        + (", env " + " ".join(f"{k}={v}" for k, v in env.items()) if env else "") + ") queued on the "
                        f"shared test threads (challenges first; lab threads are shared fairly). {where}; they are also "
                        f"written to /workspace/lab/{lid}.json. `lab status {lid}` shows progress, `lab cancel {lid}` "
                        "stops it."}

    def lab_start(self, lid):
        try:
            with self.lock:
                rec = self.st["labs"][lid]
                if rec["status"] != "building":
                    return
            if rec["kind"] == "champion":
                img, err = self.champion().get("image"), None
            else:
                err = self.lab_snapshot(rec)
                img = None
                if not err:
                    img, err = self.testpool.image_for(rec["snap"], f"lab {lid}")
                # the image is keyed by the files, so the snapshot is no longer needed (bounded disk over 12 h)
                shutil.rmtree(os.path.dirname(rec["snap"]), ignore_errors=True)
            fin = False
            with self.lock:
                if rec["status"] != "building":
                    return
                if err:
                    rec.update(status="failed", error=str(err)[-4000:])
                    for r in rec["runs"]:
                        r["status"] = "cancelled"
                    fin = True
                else:
                    rec.update(status="running", image=img)
                    for r in rec["runs"]:
                        env = dict(rec["env"])
                        if r["seed"] is not None:
                            env["MAXCUT_SEED"] = str(r["seed"])
                        k = r["k"]
                        self.testpool.submit_single(f"lab:{rec['agent']}:{lid}#{k}", rec["agent"],
                                                    {"image": img, "instance": r["instance"], "seconds": rec["seconds"],
                                                     "env": env},
                                                    lambda job, x, k=k: self.lab_result(lid, k, x))
                self.save()
            if fin:
                self.lab_finish(lid)
        except Exception as e:  # noqa: BLE001
            self.L(f"lab {lid} start error: {e!r}\n{traceback.format_exc()[-1500:]}")
            with self.lock:
                rec = self.st["labs"][lid]
                if rec["status"] in ("building", "running"):
                    rec.update(status="failed", error=f"harness error (not a verdict on your code): {e}")
                    for r in rec["runs"]:
                        if r["status"] == "pending":
                            r["status"] = "cancelled"
                self.save()
            if rec.get("snap"):
                shutil.rmtree(os.path.dirname(rec["snap"]), ignore_errors=True)
            self.testpool.cancel(f"lab:{rec['agent']}:{lid}#")
            self.lab_finish(lid)

    SNAP_SH = (
        'src="/w/$1"; [ -d "$src" ] || { echo "NOTDIR"; exit 3; }; '
        'n=$(find "$src" 2>/dev/null | head -n %d | wc -l); [ "$n" -le %d ] || { echo "TOOMANY"; exit 4; }; '
        'b=$(du -sb "$src" 2>/dev/null | cut -f1); [ "${b:-0}" -le %d ] || { echo "TOOBIG"; exit 5; }; '
        'cp -a --no-dereference "$src/." /out/ || { echo "CPFAIL"; exit 6; }; echo SNAPOK'
        % (LAB_MAX_FILES + 2, LAB_MAX_FILES + 1, LAB_MAX_BYTES))

    def lab_snapshot(self, rec):
        """Copy the lab candidate (rel under the session's workspace) into the run directory INSIDE a container that
        mounts only that workspace, read-only: a symbolic link the agent puts anywhere on the path, even
        after the checks of lab_run, resolves inside the container, never on the host. Then the copy itself is checked
        (no symbolic links, at most LAB_MAX_FILES files and LAB_MAX_BYTES bytes). Returns an error text or None."""
        snap = rec["snap"]
        shutil.rmtree(os.path.dirname(snap), ignore_errors=True)
        os.makedirs(snap)
        name = f"{CFG['tag']}-r{self.run}-labsnap-{rec['id'].lower()}"
        argv = ["docker", "run", "--rm", "--name", name, "--network", "none",
                "--cpuset-cpus", ",".join(map(str, CFG["testpool"]["infra_cpus"])), "--memory", "1g",
                "--pids-limit", "256", "--user", f"{os.getuid()}:{os.getgid()}", "--cap-drop", "ALL",
                "--security-opt", "no-new-privileges:true", "--ulimit", f"fsize={LAB_MAX_BYTES}:{LAB_MAX_BYTES}",
                "-v", f"{rec['ws']}:/w:ro", "-v", f"{snap}:/out:rw", "--entrypoint", "sh", CFG["task"]["dev_image"],
                "-c", self.SNAP_SH, "sh", rec["rel"]]
        try:
            p = subprocess.run(argv, capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired:
            subprocess.run(["docker", "rm", "-f", name], capture_output=True)
            return "copying the directory took too long (more than 300 s)"
        out = (p.stdout or "").strip()
        if "SNAPOK" not in out:
            why = {"NOTDIR": f"/workspace/{rec['rel']} is not a directory (inside your workspace)",
                   "TOOMANY": f"the directory is too large for a lab run (limit {LAB_MAX_FILES} files)",
                   "TOOBIG": f"the directory is too large for a lab run (limit {LAB_MAX_BYTES >> 20} MB)",
                   "CPFAIL": "the directory could not be copied"}
            code = out.split()[-1] if out else ""
            if code in why:
                return why[code]
            raise RuntimeError(f"lab copy container failed (rc {p.returncode}): {(p.stderr or '')[-300:]}")
        return self._tree_check(snap)

    def lab_result(self, lid, k, x):
        fin = False
        with self.lock:
            rec = (self.st.get("labs") or {}).get(lid)
            if not rec or rec["status"] != "running":
                return
            r = rec["runs"][k]
            if r["status"] != "pending":
                return
            x = x or {}
            r.update(status="done", A=x.get("A"), run_status=x.get("status"), seconds=x.get("seconds"),
                     cpu=x.get("cpu"), wall=x.get("wall"))
            if all(y["status"] != "pending" for y in rec["runs"]):
                rec["status"], fin = "done", True
            self.save()
        if fin:
            self.lab_finish(lid)

    def lab_table(self, rec, limit=60):
        L = [f"{'instance':<20} {'seed':>4} {'A':>16} {'status':<14} {'s':>7} {'B':>16} {'K':>16} {'(A-B)/(K-B)':>12}"]
        vals, invalid, rows = [], 0, 0
        for r in rec["runs"]:
            if r["status"] != "done":
                continue
            ref = self.ref.get(r["instance"]) or {}
            B, K = ref.get("B"), ref.get("K")
            ok = r.get("A") is not None and r.get("run_status") == "ok"
            v = (float(r["A"]) - float(B)) / (float(K) - float(B)) if ok and B is not None and K != B else None
            if v is not None:
                vals.append(v)
            if not ok:
                invalid += 1
            rows += 1
            if rows <= limit:
                L.append(f"{r['instance']:<20} {r['seed'] if r['seed'] is not None else '-':>4} {fnum(r.get('A')):>16} "
                         f"{str(r.get('run_status'))[:14]:<14} {fnum(r.get('seconds')):>7} {fnum(B):>16} {fnum(K):>16} "
                         f"{(fd(v) if v is not None else '-'):>12}")
        if rows > limit:
            L.append(f"... {rows - limit} more row(s) in /workspace/lab/{rec['id']}.json")
        L.append(f"valid runs {len(vals)} of {rows}; invalid {invalid}"
                 + (f"; mean (A-B)/(K-B) over valid runs {fd(sum(vals) / len(vals))}" if vals else ""))
        return "\n".join(L)

    def lab_head(self, rec):
        n = len(rec["runs"])
        done = sum(1 for r in rec["runs"] if r["status"] == "done")
        canc = sum(1 for r in rec["runs"] if r["status"] in ("cancelled", "dropped"))
        return (f"lab {rec['id']} of {rec['target']} ({rec['seconds']} s per run"
                + (", env " + " ".join(f"{k}={v}" for k, v in rec["env"].items()) if rec["env"] else "")
                + f"): {rec['status']}; {done} of {n} run(s) done" + (f", {canc} cancelled" if canc else ""))

    def lab_finish(self, lid):
        with self.lock:
            rec = json.loads(json.dumps(self.st["labs"][lid]))
        if rec.get("finished_sent"):
            return
        out = {k: rec.get(k) for k in ("id", "target", "t", "seconds", "env", "repeat", "status", "error")}
        out["runs"] = [dict(r, B=(self.ref.get(r["instance"]) or {}).get("B"), K=(self.ref.get(r["instance"]) or {}).get("K"))
                       for r in rec["runs"]]
        try:
            if os.path.isdir(rec["ws"]):
                os.makedirs(os.path.join(rec["ws"], "lab"), exist_ok=True)
                write_json(os.path.join(rec["ws"], "lab", f"{lid}.json"), out)
        except OSError as e:
            self.L(f"lab {lid}: could not write its result file: {e}")
        with self.lock:
            self.st["labs"][lid]["finished_sent"] = True
            self.save()
        self.event("lab_done", agent=rec["agent"], id=lid, status=rec["status"])
        if rec["origin"] == "io_main":
            body = self.lab_head(rec)
            if rec.get("error") and rec["status"] == "failed":
                body += "\nThe candidate could not be copied or built (or the run could not start):\n" + str(rec["error"])[-2500:]
            else:
                body += ("\n" + str(rec["error"]) if rec.get("error") else "") + "\n" + self.lab_table(rec)
            self.send(rec["agent"], body, "lab", urgent=False)

    def lab_status(self, a, lid):
        with self.lock:
            labs = {k: v for k, v in (self.st.get("labs") or {}).items() if v["agent"] == a}
            if lid:
                rec = labs.get(lid)
                if not rec:
                    return {"error": f"{lid} is not one of your lab runs"}
                rec = json.loads(json.dumps(rec))
            else:
                recs = [json.loads(json.dumps(v)) for _, v in sorted(labs.items())[-10:]]
            out = self.lab_outstanding(a)
        if lid:
            return {"text": self.lab_head(rec) + ("\n" + str(rec["error"])[-2500:] if rec.get("error") else "")
                    + "\n" + self.lab_table(rec, limit=200)}
        if not recs:
            return {"text": "You have no lab runs."}
        return {"text": "\n".join(self.lab_head(r) for r in recs) + f"\nYour runs waiting or running: {out} (quota "
                                                                     f"{CFG['lab']['max_queued_per_agent']})."}

    def lab_cancel_all(self, why):
        """Cancel every lab run that is building or running (the final window); each agent gets its results so far."""
        with self.lock:
            labs = [k for k, v in (self.st.get("labs") or {}).items() if v["status"] in ("building", "running")]
            for k in labs:
                rec = self.st["labs"][k]
                rec["status"], rec["error"] = "cancelled", f"cancelled by the harness: {why}"
                for r in rec["runs"]:
                    if r["status"] == "pending":
                        r["status"] = "cancelled"
            self.save()
        self.testpool.cancel("lab:")
        for k in labs:
            self.lab_finish(k)
        if labs:
            self.L(f"lab runs cancelled ({why}): {', '.join(labs)}")

    def lab_cancel(self, a, lid):
        with self.lock:
            labs = [k for k, v in (self.st.get("labs") or {}).items() if v["agent"] == a
                    and v["status"] in ("building", "running") and (not lid or k == lid)]
            if lid and lid not in labs:
                rec = (self.st.get("labs") or {}).get(lid)
                if not rec or rec["agent"] != a:
                    return {"error": f"{lid} is not one of your lab runs"}
                return {"text": f"{lid} is already {rec['status']}."}
            for k in labs:
                rec = self.st["labs"][k]
                rec["status"] = "cancelled"
                for r in rec["runs"]:
                    if r["status"] == "pending":
                        r["status"] = "cancelled"
            self.save()
        for k in labs:
            self.testpool.cancel(f"lab:{a}:{k}#")
            self.lab_finish(k)
        return {"text": (f"Cancelled: {', '.join(labs)} (results so far: `lab status <id>` and /workspace/lab/<id>.json)."
                         if labs else "You have no lab runs waiting or running.")}

    # ================================================================== final head-to-head
    def final_tick(self):
        if not self.ts_on or self.st.get("final"):
            return
        d = self.deadline()
        if d and time.time() >= d - float(self.ts_cfg()["final_window_s"]):
            self.final_start()

    def final_start(self):
        cancels = []
        with self.lock:
            if self.st.get("final"):
                return
            champ = self.champion()
            self.st["final"] = {"started": now(), "t": time.time(), "champion": champ.get("pid")}
            self.testpool.final_mode = True
            cands = []
            for pid, pr in self.st["prs"].items():
                ck = pr.get("check") or {}
                if ck.get("kind") != "challenge":
                    continue
                if ck.get("status") == "pending" and ck.get("phase") in ("running", "building", "resume"):
                    if ck.get("phase") == "running":
                        cancels.append(ck["tagp"])
                    ck.update(phase="frozen", inflight={}, frozen_t=now())
                if pr["status"] not in OPEN or ck.get("vs") != champ.get("pid") or pid == champ.get("pid"):
                    continue
                if (ck.get("status") == "pending" and ck.get("phase") == "frozen") or \
                        (ck.get("status") == "ok" and ck.get("decision") == "win"):
                    t = ck["tally"]
                    cands.append((-(t["W"] - t["L"]), -t["mean_d"], ck.get("t") or "", pid))
            cands.sort()
            self.st["final"]["candidates"] = [c[-1] for c in cands]
            self.save()
        for p in cancels:
            self.testpool.cancel(p)
        self.lab_cancel_all("the final head-to-head started")
        self.L(f"FINAL: the final window starts; champion {champ.get('pid')}; candidates {self.st['final']['candidates']}")
        self.event("final_start", champion=champ.get("pid"), candidates=self.st["final"]["candidates"])
        self.final_select(why="start")

    def final_select(self, why, exclude=()):
        """(Re)start the head-to-head: the best eligible candidate against the current champion."""
        if not self.ts_on:
            return
        with self.lock:
            f = self.st.get("final")
            if not f:
                return
            champ = self.champion()
            old = self.st.get("final_h2h") or {}
            pick = None
            for pid in f.get("candidates", []):
                pr = self.st["prs"].get(pid) or {}
                ck = pr.get("check") or {}
                if pid in exclude or pid == champ.get("pid") or pr.get("status") not in OPEN \
                        or ck.get("kind") != "challenge" or ck.get("status") not in ("pending", "ok") \
                        or not ck.get("image"):
                    continue
                pick = pid
                break
            if why == "champion" and old.get("challenger") == pick and old.get("champion") == champ.get("pid"):
                return
            gen = int(old.get("gen", 0)) + 1
            prefix = old.get("tagp") if not old.get("done") else None
            if not pick:
                h = {"champion": champ.get("pid"), "challenger": None, "results": [], "tally": self.ch_tally([]),
                     "done": True, "gen": gen, "t_start": now(), "why": "no open challenger against the champion"}
            else:
                ck = self.st["prs"][pick]["check"]
                prior = [dict(r, src="challenge") for r in ck.get("results") or []] \
                    if ck.get("vs") == champ.get("pid") else []
                seen = {r["instance"] for r in prior}
                for r in prior:
                    r["i"] = self.all_order.index(r["instance"])
                h = {"champion": champ.get("pid"), "champion_rev": champ.get("rev"), "champ_image": champ.get("image"),
                     "challenger": pick, "rev": ck["rev"], "image": ck.get("image"), "results": prior,
                     "tally": self.ch_tally(prior), "gen": gen, "tagp": f"final:{pick}:v{champ.get('pid')}:g{gen}#",
                     "done": False, "t_start": now(), "why": why, "inflight": {}, "retries": {}}
                todo = [i for i, x in enumerate(self.all_order) if x not in seen]
                h["todo"] = len(todo)
                if not todo:
                    h["done"] = True
                self.st["final_h2h"] = h
                for i in todo:
                    self._final_submit(h, i)
            if not pick:
                self.st["final_h2h"] = h
            if old:
                self.st.setdefault("final_h2h_history", []).append({k: v for k, v in old.items() if k != "inflight"})
            self.save()
        if prefix:
            self.testpool.cancel(prefix)
        self.L(f"FINAL head-to-head ({why}): champion {h['champion']} vs challenger {h.get('challenger')}; "
               f"{h.get('todo', 0)} instance(s) to run")
        self.event("final_h2h", why=why, champion=h["champion"], challenger=h.get("challenger"), todo=h.get("todo", 0))
        self.final_publish()
        self.ts_publish_index()
        if why == "start":
            head = (f"The final head-to-head has started (the last {self.window_text()} of the run). No new challenge "
                    "starts from now on: queued claims stay queued and will not be tested, running challenges were "
                    "stopped (their partial results are kept), and running lab runs were cancelled. ")
        else:
            head = f"The final head-to-head was restarted ({why}). "
        if h.get("challenger"):
            body = (f"The champion {h['champion']} and the best open challenger {h['challenger']} now run every public "
                    f"instance not yet compared between them ({h['todo']} left); {self.final_rule_text()} (ties go to "
                    "the champion). Tally: /public/challenges/FINAL.md.")
        else:
            body = f"There is no open challenger against the champion {h['champion']}, so the champion is the submission."
        self.broadcast(head + body + " Reviews and merges continue; new lab runs start only when no head-to-head "
                                     "instance is waiting for a core.", "final", urgent=False)

    def _final_submit(self, h, i):
        """Under the lock."""
        inst = self.all_order[i]
        c = self.ts_cfg()
        env = dict(c.get("env") or {})
        gen = h["gen"]
        h["inflight"][str(i)] = time.time()
        self.testpool.submit_pair(
            "final", f"{h['tagp']}{i}", "final",
            {"image": h["image"], "instance": inst, "seconds": c["seconds"], "env": env},
            {"image": h["champ_image"], "instance": inst, "seconds": c["seconds"], "env": env},
            lambda job, ra, rb: self.final_result(gen, i, ra, rb))

    def final_result(self, gen, i, ra, rb):
        try:
            done = False
            with self.lock:
                h = self.st.get("final_h2h") or {}
                if h.get("gen") != gen or h.get("done") or not h.get("challenger"):
                    return
                h["inflight"].pop(str(i), None)
                if any(r["i"] == i for r in h["results"]):
                    return
                lane = [x for x in (ra, rb) if LANE_ERR.match(str((x or {}).get("status") or ""))]
                if lane and h["retries"].get(str(i), 0) < 2:
                    h["retries"][str(i)] = h["retries"].get(str(i), 0) + 1
                    self._final_submit(h, i)
                    self.save()
                    return
                res = self.ch_score(i, self.all_order[i], ra, rb)
                h["results"].append(res)
                h["tally"] = t = self.ch_tally(h["results"])
                if len(h["results"]) >= len(self.all_order):
                    h["done"], h["t_done"], done = True, now(), True
                self.save()
            append_jsonl(os.path.join(self.rd, "challenges", "final.jsonl"),
                         dict(res, challenger=h["challenger"], champion=h["champion"], gen=gen))
            self.final_publish()
            if done:
                self.ts_publish_index()
                win = self.final_wins(t)
                self.L(f"FINAL head-to-head done: {h['challenger']} vs {h['champion']}: W-L-T {t['W']}-{t['L']}-{t['T']}, "
                       f"mean_d {fd(t['mean_d'])} -> {'challenger' if win else 'champion'}")
                self.event("final_done", tally=t, winner=h["challenger"] if win else h["champion"])
                self.broadcast(f"The final head-to-head is complete: challenger {h['challenger']} vs champion "
                               f"{h['champion']}: W-L-T {t['W']}-{t['L']}-{t['T']} over {t['n']} public instances, "
                               f"mean_d {fd(t['mean_d'])}. The submission is "
                               f"{h['challenger'] if win else h['champion']}.", "final", urgent=False)
        except Exception as e:  # noqa: BLE001
            self.L(f"final result error: {e!r}\n{traceback.format_exc()[-1500:]}")

    def final_publish(self):
        with self.lock:
            h = json.loads(json.dumps(self.st.get("final_h2h") or {}))
        if not h:
            return
        t = h.get("tally") or self.ch_tally([])
        L = ["# Final head-to-head", "",
             f"Champion {h.get('champion')} vs challenger {h.get('challenger')}"
             + (f" (version {h.get('rev')})" if h.get("challenger") else "") + f"; started {h.get('t_start')} "
             f"({h.get('why')}).",
             f"Tally after {t['n']} of {len(self.all_order)} public instances: W-L-T {t['W']}-{t['L']}-{t['T']}, "
             f"mean_d {fd(t['mean_d'])}" + ("; done." if h.get("done") else "."),
             self.final_rule_text()[0].upper() + self.final_rule_text()[1:] + ".", ""] + self._rows(h.get("results") or [])
        write_text(os.path.join(self.rd, "public", "challenges", "FINAL.md"), "\n".join(L) + "\n")

    def final_on_champion_change(self):
        if self.ts_on and self.st.get("final"):
            self.final_select(why="champion")

    def final_on_pr_end(self, pid):
        if self.ts_on and self.st.get("final") and (self.st.get("final_h2h") or {}).get("challenger") == pid:
            self.final_select(why=f"the challenger {pid} is no longer open", exclude=(pid,))

    def final_resume(self):
        """After a restart (once the champion is ready): an unfinished head-to-head continues (in-flight instances
        run again)."""
        if not self.ts_on or not self.st.get("final"):
            return
        self.testpool.final_mode = True
        with self.lock:
            h = self.st.get("final_h2h") or {}
            if not h or h.get("done") or not h.get("challenger"):
                return
            h["gen"] = int(h.get("gen", 0)) + 1
            h["tagp"] = f"final:{h['challenger']}:v{h['champion']}:g{h['gen']}#"
            h["inflight"], h["retries"] = {}, {}
            seen = {r["instance"] for r in h["results"]}
            todo = [i for i, x in enumerate(self.all_order) if x not in seen]
            for i in todo:
                self._final_submit(h, i)
            self.save()
        self.L(f"FINAL head-to-head resumed: {len(todo)} instance(s) to run")

    # ================================================================== restart, status
    def ts_reconcile(self):
        """After a restart (before any thread runs): lab runs are dropped (their agents are told); interrupted
        challenges resume (completed instances are kept, the ones in flight run again)."""
        if not self.ts_on:
            return
        dropped = []
        with self.lock:
            for lid, rec in (self.st.get("labs") or {}).items():
                if rec["status"] in ("building", "running"):
                    rec["status"] = "dropped"
                    for r in rec["runs"]:
                        if r["status"] == "pending":
                            r["status"] = "dropped"
                    dropped.append(lid)
            for pid, pr in self.st["prs"].items():
                ck = pr.get("check") or {}
                if ck.get("kind") == "challenge" and ck.get("status") == "pending" \
                        and ck.get("phase") in ("building", "running", "resume"):
                    ck.update(phase="resume", inflight={})
            if self.st.get("final"):
                self.testpool.final_mode = True
            self.save()
        for delay in (10, 30, 90):   # orphans whose `docker run` was issued just before the old process died
            self.later(delay, self.ts_sweep)
        for lid in dropped:
            rec = self.st["labs"][lid]
            self.lab_finish(lid)
            if rec["origin"] == "io_main":
                self.send(rec["agent"], f"Your lab run {lid} was dropped by a harness restart (lab runs do not survive "
                                        "one); its finished runs are in the message before this one and in "
                                        f"/workspace/lab/{lid}.json. Run it again if you still need it.", "lab",
                          urgent=False)

    def ts_sweep(self):
        """After a restart: remove this run's test containers that the current pool does not know (orphans of the
        previous process; one whose `docker run` was issued just before it died can appear after reconcile() listed the
        containers). The listing comes first, so a current job's container is always known by then."""
        if not self.ts_on:
            return
        pre = f"{CFG['tag']}-r{self.run}-test-"
        r = subprocess.run(["docker", "ps", "-a", "--format", "{{.Names}}"], capture_output=True, text=True)
        with self.testpool.cv:
            known = {c for j in set(self.testpool.busy.values()) for c in j.containers}
        for name in r.stdout.split():
            if name.startswith(pre) and name not in known:
                subprocess.run(["docker", "rm", "-f", name], capture_output=True)
                self.L(f"testpool: removed the orphan test container {name} (left from before the restart)")

    def ts_busy(self):
        if not self.ts_on:
            return False
        s = self.testpool.snapshot()
        return s["busy_threads"] > 0 or s["pending"] > 0

    def ts_live(self):
        if not self.ts_on:
            return {}
        with self.lock:
            ch = []
            for pid, p in sorted(self.st["prs"].items()):
                ck = p.get("check") or {}
                if ck.get("kind") == "challenge" and ck.get("status") == "pending":
                    ch.append({"pr": pid, "author": p["author"], "rev": ck.get("rev"), "phase": ck.get("phase"),
                               "vs": ck.get("vs"), "tally": ck.get("tally"), "inflight": len(ck.get("inflight") or {})})
            labs = {}
            for rec in (self.st.get("labs") or {}).values():
                x = labs.setdefault(rec["agent"], {"active": 0, "pending_runs": 0, "done_runs": 0})
                if rec["status"] in ("building", "running"):
                    x["active"] += 1
                x["pending_runs"] += sum(1 for r in rec["runs"] if r["status"] == "pending" and
                                         rec["status"] in ("building", "running"))
                x["done_runs"] += sum(1 for r in rec["runs"] if r["status"] == "done")
            h = self.st.get("final_h2h") or {}
            fin = {"final": self.st.get("final"), "h2h": {k: h.get(k) for k in ("champion", "challenger", "tally", "done")}
                   if h else None}
            champ = {k: self.champion().get(k) for k in ("pid", "rev", "since", "image")}
        snap = self.testpool.snapshot()
        for a, n in (snap.get("lab_threads") or {}).items():
            labs.setdefault(a, {"active": 0, "pending_runs": 0, "done_runs": 0})["threads"] = n
        return {"champion": champ, "challenges": ch, "labs": labs, "testpool": snap, **fin}
