#!/usr/bin/env python3
"""Orchestrator of a group run: N Claude Code
agents on the problem of materials/BRIEF.md, a shared Lean pool changed only through peer-red-teamed PRs. No rounds
or iterations: every agent works in one long-running main session and submits PRs whenever it wants; a side session
(a fork of its main session) does its reviews and its rebuttals. Resumable: state.json is the single source of truth;
restart with the same run number.

usage: orchestrator.py <run>

Threads: one main loop and one side loop per agent; job workers (gate, evidence, merge); the broker (tool requests
from the containers); the flow thread, which alone moves PRs through the review process (one PR at a time, so a
transition never runs twice); the brain (droughts, quiet periods, expiries, safety re-checks).

Modes (config "mode"): "group" (N peers); "s1" (one agent, the gate only: a PR that passes the gate is merged);
"s2" (one researcher; reviewer-only agents review its PRs with the same discussion).

maxcut : the solver claims' public self-test
is replaced by challenges against the champion on the shared test pool, the agents' `lab` command and the final
head-to-head (testsched.py, a mixin of this class; testpool.py). No check threads run in that mode.
"""
import contextlib, glob, gzip, hashlib, json, os, queue, random, re, shutil, subprocess, sys, threading, time, traceback, uuid
from datetime import datetime

import gate
from common import (CFG, append_jsonl, fmt_s, log, now, pr_id, prune_lake_setup_cache, read_json, run_dir, write_json,
                    write_text)
from pool import MergeError, Pool
from sessions import Clock, P, Runner, context_tokens, session_file
from testsched import TestSched   # maxcut: champion, challenges, lab, final head-to-head

KIND_PRIO = {"rebuttal": 0, "reply": 1, "vote": 1, "share": 1, "review": 2}
LANES = ["revival", "exploration", "exploitation", "understanding", "strategy"]
REQ_RX = re.compile(r"^[0-9a-f]{12}\.json$")
ISSUE_RX = re.compile(r"^([A-Z]+)(\d+)$")
R = CFG["review"]
MODE = CFG.get("mode", "group")
TAG = CFG["tag"]


def letters():
    for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
        yield c
    for c1 in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
        for c2 in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
            yield c1 + c2


def agent_id(i):
    return f"A{i + 1:02d}"


def role_of(i):
    if MODE == "s2":
        return "researcher" if i == 0 else "reviewer"
    return "researcher" if MODE == "s1" else "peer"


def n_agents():
    return {"s1": 1, "s2": 1 + R["reviewers"]}.get(MODE, CFG["n_agents"])


def reviewers_needed():
    return 0 if MODE == "s1" else R["reviewers"]


def issue_letter(iid):
    m = ISSUE_RX.match(iid)
    return m.group(1) if m else ""


def new_agent(a, role):
    return {"id": a, "role": role, "phase": "init", "init": {"sid": str(uuid.uuid4()), "tries": 0},
            "main": {"sid": None, "history": [], "state": "new", "started": False, "runs": 0, "rotate": None},
            "inbox_seq": 0, "delivered": 0, "urgent_seq": 0, "info_since": None, "snapshot": None, "exited": False,
            "side_queue": [], "side_running": None, "lane": None, "crash": [], "paused_until": 0,
            "stats": {"nonmerge": 0, "merged": 0, "rejected": 0, "gate_failed": 0, "reviews": 0, "stall_reviews": 0,
                      "stalled": 0, "plateau_sent": 0, "pr_count": 0, "stall_hashes": []}}


class Orch(TestSched):
    def __init__(self, run):
        self.run = int(run)
        self.rd = run_dir(self.run)
        for d in ("agents", "prs", "public/prs", "gate_work", "cli", "helpers", "faults"):
            os.makedirs(os.path.join(self.rd, d), exist_ok=True)
        self.sp = os.path.join(self.rd, "state.json")
        self.ev_p = os.path.join(self.rd, "events.jsonl")
        self.stopped_gap_s = max(0.0, time.time() - os.path.getmtime(self.sp)) if os.path.exists(self.sp) else 0.0
        self.st = read_json(self.sp, None) or {
            "run": self.run, "created": now(), "mode": MODE, "next_pr": 1, "next_task": 1, "agents": {}, "prs": {},
            "tasks": {}, "drought": {"streak": 0, "triggered": [], "events": []}, "hashes": {}, "quiet_sent": False,
            "flags": [], "served": {}, "pairs": {}, "tags_recent": [], "herding": {"last": -999, "submits": 0},
            "merged": [], "config": CFG}
        self.lock = threading.RLock()
        self.stop_ev = threading.Event()
        self.pool = Pool(self.rd)
        self.runner = Runner(self.rd, self.stop_ev, on_segment=self.on_segment)
        self.ids = [agent_id(i) for i in range(n_agents())]
        for i, a in enumerate(self.ids):
            self.st["agents"].setdefault(a, new_agent(a, role_of(i)))
            for d in ("workspace", "io_main/req", "io_main/out/inbox", "io_main/mark", "io_side/req", "io_side/out",
                      "home_main", "home_side", "fork_base", "side_ws", "notes_archive"):
                os.makedirs(self.adir(a, d), exist_ok=True)
        self.wake = {a: threading.Event() for a in self.ids}
        self.side_wake = {a: threading.Event() for a in self.ids}
        self.jobs = queue.Queue()
        self.cjobs = self.KeyQueue(self.check_priority)   # the check queue (verifier, self-test); claims the reviewers accepted go first
        self.djobs = queue.Queue()   # draft checks (official-check)
        self.flowq = queue.Queue()
        self.merge_lock = threading.Lock()
        self.pending = {}                  # broker request id -> (agent, origin)
        self.slot_grants, self.slot_wait = {}, []
        # the single large-memory lease (config "big_memory"): who holds it, and who waits (first in, first out)
        self.big_grant, self.big_wait = None, []
        gate.big_memory = self.big_memory   # the gate retries an out-of-memory build under this lease
        self.live = {}                     # container name -> (agent, kind, since)
        self.last_activity = time.time()
        self.last_brain_tick = time.time()
        self.in_quota_wait = False
        self.last_kick_all = 0.0
        self.last_prune = 0.0
        self.ts_init()                     # maxcut: the shared test pool (testsched.py); no-op for other tasks

    # ================================================================== basics
    def adir(self, a, *p):
        return os.path.join(self.rd, "agents", a, *p)

    def ws(self, a):
        return self.adir(a, "workspace")

    def save(self):
        with self.lock:
            tmp = f"{self.sp}.tmp{threading.get_ident()}"
            with open(tmp, "w") as o:
                json.dump(self.st, o, separators=(",", ":"))
            os.replace(tmp, self.sp)

    def event(self, kind, **kw):
        append_jsonl(self.ev_p, dict(kw, t=now(), kind=kind))
        if kind in ("pr_submit", "decision", "merged", "rejected", "gate"):
            with self.lock:
                self.st["quiet_sent"] = False

    def L(self, msg):
        log(self.rd, msg)

    def flag(self, text, **kw):
        with self.lock:
            self.st["flags"].append(dict(kw, t=now(), flag=text))
            self.save()
        self.L(f"ATTENTION: {text} {kw if kw else ''}")

    def on_segment(self, tag, seg):
        self.event("segment", tag=tag, sid=seg.get("sid"), cost=seg.get("total_cost_usd"), wall_s=seg.get("wall_s"),
                   turns=seg.get("num_turns"), is_error=seg.get("is_error"))

    def cname(self, a, kind):
        return f"{TAG}-r{self.run}-{a}-{kind}".lower()

    def later(self, s, fn, *args):
        t = threading.Timer(s, lambda: None if self.stop_ev.is_set() else fn(*args))
        t.daemon = True
        t.start()

    def kick(self, pid):
        self.flowq.put(("advance", pid))

    def merged_set(self):
        with self.lock:
            return set(self.st.get("merged", []))

    def publish_merged_list(self):
        active = [k for k, v in self.pool.ledger["prs"].items() if v.get("merged") and v.get("status") == "active"]
        with self.lock:
            self.st["merged"] = sorted(self.pool.ledger["prs"].keys())
            self.save()
        for a in self.ids:
            write_json(self.adir(a, "io_main", "out", "merged.json"), sorted(active))

    # ================================================================== messages (inbox of the main session)
    def delivered_mark(self, a):
        mark = read_json(self.adir(a, "io_main", "mark", "delivered.json"), {}) or {}
        return max(int(mark.get("seq", 0) or 0), self.st["agents"][a]["delivered"])

    def send(self, a, text, kind="info", urgent=True):
        """Messages reach a working main session through its PostToolUse hook. An idle main session (it ended its
        turn) is resumed at once for urgent messages, and after config "info_wake_s" for informational ones."""
        with self.lock:
            ag = self.st["agents"][a]
            if ag["inbox_seq"] <= self.delivered_mark(a):
                ag["info_since"] = None
            ag["inbox_seq"] += 1
            seq = ag["inbox_seq"]
            if urgent:
                ag["urgent_seq"] = seq
            elif not ag.get("info_since"):
                ag["info_since"] = time.time()
            write_text(self.adir(a, "io_main", "out", "inbox", f"{seq:06d}.md"), f"[{now()}] ({kind})\n{text.strip()}\n")
            self.save()
        self.event("message", agent=a, msg_kind=kind, seq=seq, urgent=urgent)
        self.wake[a].set()

    def broadcast(self, text, kind="info", exclude=(), urgent=True):
        for a in self.ids:
            if a not in exclude and self.st["agents"][a]["role"] != "reviewer":
                self.send(a, text, kind, urgent)

    def take_undelivered(self, a):
        with self.lock:
            ag = self.st["agents"][a]
            done = self.delivered_mark(a)
            msgs = []
            for s in range(done + 1, ag["inbox_seq"] + 1):
                p = self.adir(a, "io_main", "out", "inbox", f"{s:06d}.md")
                if os.path.exists(p):
                    msgs.append(open(p, errors="replace").read())
            ag["delivered"] = ag["inbox_seq"]
            ag["info_since"] = None
            write_json(self.adir(a, "io_main", "mark", "delivered.json"), {"seq": ag["inbox_seq"]})
            self.save()
        return msgs

    def pending_messages(self, a):
        ag = self.st["agents"][a]
        done = self.delivered_mark(a)
        if ag["inbox_seq"] <= done:
            return False
        if ag.get("urgent_seq", 0) > done:
            return True
        return bool(ag.get("info_since")) and time.time() - ag["info_since"] >= CFG["info_wake_s"]

    # ================================================================== volumes
    def main_vols(self, a, public=True):
        v = [(self.adir(a, "io_main", "req"), "/opt/broker/req", "rw"),
             (self.adir(a, "io_main", "out"), "/opt/broker/out", "ro"),
             (self.adir(a, "io_main", "mark"), "/opt/broker/mark", "rw")]
        if public:
            v.append((os.path.join(self.rd, "public"), "/public", "ro"))
        return v

    def side_vols(self, a):
        return [(self.adir(a, "io_side", "req"), "/opt/broker/req", "rw"),
                (self.adir(a, "io_side", "out"), "/opt/broker/out", "ro"),
                (os.path.join(self.rd, "public"), "/public", "ro"),
                (self.adir(a, "fork_base"), "/fork_base", "ro")]

    def sync_empty(self, ws):
        """The pool template only (no merged PR): the study session forms its view independently (maturity
        isolation, Station `constants.py:173`)."""
        os.makedirs(ws, exist_ok=True)
        with self.pool.lock:   # as in Pool.sync_to: a merge or its cache cleanup never runs during the copy
            subprocess.run(["rsync", "-a", "--exclude", ".git", "--exclude", ".lake/packages", "--exclude",
                            ".lake/config", "--exclude", "Pool/P*", "--exclude", "INDEX.md", "--exclude", "Pool.lean",
                            self.pool.repo + "/", ws + "/"], check=True)
        # the exclude "Pool/P*" (meant for merged PRs) also matched Pool/Prelude.lean, the problem's definitions,
        # so study sessions did not see it. Copy it explicitly.
        os.makedirs(os.path.join(ws, "Pool"), exist_ok=True)
        if os.path.exists(os.path.join(self.pool.repo, "Pool", "Prelude.lean")):   # Lean pools only
            shutil.copy2(os.path.join(self.pool.repo, "Pool", "Prelude.lean"), os.path.join(ws, "Pool", "Prelude.lean"))
        write_text(os.path.join(ws, "INDEX.md"), "# Pool index\n\nNot available during your study session.\n")

    # ================================================================== main sessions
    def run_init(self, a):
        ag = self.st["agents"][a]
        ws = self.ws(a)
        self.sync_empty(ws)
        os.makedirs(os.path.join(ws, "Scratch"), exist_ok=True)
        rec = ag["init"]
        clock = Clock(CFG["budgets"]["init_s"], rec.get("agent_s", 0.0))
        self.L(f"{a}: study session starts")
        prompt = P("init_reviewer.txt" if ag["role"] == "reviewer" else "init.txt")
        u = rec.setdefault("u", round(random.random(), 4))   # private random number for sampling a route
        prompt = prompt.replace("{u}", f"{u:.4f}")
        name = self.cname(a, "main")
        with self.lock:
            self.live[name] = (a, "init", time.time())
            if not self.st.get("t_start"):     # the 12 h clock starts with the first session
                self.st["t_start"] = time.time()
                self.save()
        try:
            out = self.runner.drive("main", self.adir(a, "home_main"), ws, rec, prompt, clock,
                                    self.main_vols(a, public=False), f"{a}-init{rec.get('tries', 0)}", name)
        finally:
            self.release_slots(name)
            with self.lock:
                self.live.pop(name, None)
        if out == "stopped":
            return False
        f = session_file(self.adir(a, "home_main"), rec["sid"])
        with self.lock:
            if not f:
                rec["tries"] = rec.get("tries", 0) + 1
                self.L(f"{a}: study session left no transcript ({out}); attempt {rec['tries']}")
                if rec["tries"] >= 3:
                    ag["phase"] = "failed"
                    self.save()
                    self.flag("study session failed three times", agent=a)
                    return False
                rec["sid"], rec["segments"], rec["agent_s"] = str(uuid.uuid4()), [], 0.0
                self.save()
                return True
            rec["outcome"], ag["phase"] = out, "main"
            shutil.copy2(f, self.adir(a, "fork_base", "init.jsonl"))
            ag["snapshot"] = "init.jsonl"
            self.save()
        if ag["role"] != "reviewer":
            self.pool.sync_to(ws)
        self.L(f"{a}: study session ended ({out})")
        return True

    def main_loop(self, a, delay):
        self._sleep(delay)
        ag = self.st["agents"][a]
        while not self.stop_ev.is_set():
            try:
                if ag["phase"] == "init":
                    if not self.run_init(a):
                        return
                    continue
                if ag["phase"] == "failed" or ag["role"] == "reviewer" or ag["exited"]:
                    return
                if time.time() < ag.get("paused_until", 0):
                    self._sleep(30)
                    continue
                m = ag["main"]
                if m.get("switch_blocked"):
                    if m.get("state") != "switch_blocked":
                        m["state"] = "switch_blocked"
                        self.L(f"{a}: main session halted after a failed account-switch check "
                               f"({m['switch_blocked'].get('why')}); see auth_backups/, clear switch_blocked to resume")
                        self.save()
                        self.flag("account-switch check failed; main session halted", agent=a)
                    self._sleep(30)
                    continue
                if m["started"] and not m.get("rotate") and not session_file(self.adir(a, "home_main"), m["sid"]):
                    if not any(s.get("num_turns") for s in m.get("segments") or []):
                        # Created (first start or rotation) but ended before Claude wrote a transcript: it has no
                        # context to lose, so redo that start (a rotation forks from the study session, not from the
                        # previous main session) instead of waiting for a file that never existed.
                        with self.lock:
                            lost = m["sid"]
                            if m["history"]:
                                m["rotate"] = m.get("started_by") or "size"
                            else:
                                m["sid"], m["started"] = None, False
                            m["segments"], m["state"] = [], "waiting"
                            self.save()
                        self.L(f"{a}: main session {lost} ended before it wrote a transcript; starting it again")
                        continue
                    if m.get("state") != "missing_session":
                        m["state"] = "missing_session"
                        self.L(f"{a}: main session file missing; waiting for recovery rather than losing context")
                        self.save()
                    self._sleep(30)
                    continue
                if not m["started"] or m.get("rotate"):
                    rot = m.get("rotate")
                    if rot == "fresh":
                        p = os.path.join(self.ws(a), "NOTES.md")
                        if os.path.exists(p):
                            shutil.move(p, self.adir(a, "notes_archive", f"NOTES-{now().replace(':', '')}.md"))
                    msgs = self.take_undelivered(a)
                    if not m["started"]:
                        prompt = P("start_main.txt")
                        if os.environ.get("GEVO_SMOKE") and os.environ.get("GEVO_SMOKE_SCRIPTED", "1") != "0":
                            prompt += "\n\n" + P("smoke_note.txt")   # off for a behaviour smoke
                    elif rot == "fresh":
                        prompt = P("fresh.txt")
                    else:
                        prompt = P("rotate.txt")
                    if msgs:
                        prompt += "\n\n" + P("resume.txt").format(messages="\n\n---\n\n".join(msgs))
                    with self.lock:
                        if m["sid"] and session_file(self.adir(a, "home_main"), m["sid"]):
                            m["history"].append(m["sid"])
                        m["sid"], m["started"], m["rotate"] = str(uuid.uuid4()), True, None
                        m["started_by"] = rot
                        # Per-session fields of Runner.drive belong to the old session. A stale transcript_started
                        # made the new session look like one whose transcript had disappeared.
                        for key in ("transcript_started", "pending_checkpoint", "sids", "verified_account"):
                            m.pop(key, None)
                        m["segments"], m["resume_after_restart"] = [], False
                        self.save()
                    self.run_main(a, prompt, fork_from=ag["init"]["sid"])
                    continue
                if m.get("resume_after_restart"):
                    msgs = self.take_undelivered(a)
                    prompt = P("after_restart.txt") + (("\n\n" + P("resume.txt").format(
                        messages="\n\n---\n\n".join(msgs))) if msgs else "")
                    self.run_main(a, prompt)
                    continue
                self.idle_nudge(a)      # no idling until the main problem is settled (queues the notice)
                if self.pending_messages(a):
                    msgs = self.take_undelivered(a)
                    if msgs:
                        self.run_main(a, P("resume.txt").format(messages="\n\n---\n\n".join(msgs)))
                    continue
                self.wake[a].wait(20)
                self.wake[a].clear()
            except Exception as e:
                self.L(f"{a}: main loop error: {e!r}\n{traceback.format_exc()[-2000:]}")
                self._sleep(120)

    def write_claude_md(self, a):
        """The harness-maintained context of a main session (/workspace/CLAUDE.md, re-read by Claude Code at the
        start of every segment and kept through auto-compaction)."""
        ag = self.st["agents"][a]
        with self.lock:
            mine = sorted((k, v) for k, v in self.st["prs"].items() if v["author"] == a)
            rev = [self.st["tasks"][t] for t in ag["side_queue"] if self.st["tasks"][t]["status"] in ("queued", "running")]
        L = ["# Context maintained by the harness",
             "",
             "This file is rewritten by the harness before each of your sessions; your edits here are lost. Your own "
             "memory is /workspace/NOTES.md.",
             "",
             f"- You are one of {len(self.ids)} agents working on /materials/BRIEF.md. Rules: "
             "/materials/GROUP_PROTOCOL.md and /materials/PUBLIC_RULES.md.",
             f"- NOTES.md: at most {CFG['notes_cap_bytes']} bytes; entries follow 'Notes format' in GROUP_PROTOCOL.md.",
             self.time_line(),
             "- Lessons from one of your PRs go to /workspace/lessons_pending/<PR id>.md until the PR is decided; the "
             "harness then moves them to /workspace/lessons/ together with the verdict.",
             ""]
        lane = ag.get("lane")
        L.append("## Your lane")
        L.append(f"{lane['name'].upper()} (assigned {lane['t']}; holds until the group's next merge). Its full "
                 f"text: /workspace/LANE.md." if lane else "None. You choose your own direction.")
        if self.ts_on:   # maxcut
            ch = self.champion()
            L += ["", "## Champion and challenges",
                  f"Champion: {ch.get('pid', '(being set up)')}"
                  + (" (the task's shipped baseline)" if ch.get("pid") == "baseline" else "")
                  + ". Every challenge table and the queue: /public/challenges/INDEX.md. Your lab results: "
                    "/workspace/lab/."]
        L += ["", "## Your pull requests"]
        for k, v in mine[-20:]:
            d = v.get("decision") or {}
            extra = (f"; phase {v.get('phase')}, discussion round {v.get('round', 0) - v.get('round_base', 0)}"
                     if v["status"] == "in_review" else (f"; {d.get('result')}" if d.get("result") else ""))
            if self.ts_on and self.ch_brief(v):
                extra += f"; {self.ch_brief(v)}"
            L.append(f"- {k} ({v.get('type') or 'draft'}): {v['status']}{extra} — {str(v.get('title') or v.get('slug'))[:80]}")
        if not mine:
            L.append("None yet.")
        L += ["", "## Your side session",
              f"{len(rev)} review task(s) queued or running (reviews of others' PRs and answers to your reviewers)."]
        write_text(os.path.join(self.ws(a), "CLAUDE.md"), "\n".join(L) + "\n")

    def main_settled(self):
        """the main problem is settled once a claim PR is merged (the gate graded it with the official
        verifier before the review). Until then exits are closed and idle main sessions are resumed (idle_nudge)."""
        if CFG["task"]["track"] != "theorem":
            return False   # constructions and solvers keep improving until the deadline
        # settled as soon as the official verifier accepts a claim (the check queue), merged or not
        return any(p.get("type") == "claim" and (p["status"] == "merged" or (p.get("check") or {}).get("ok"))
                   for p in self.st["prs"].values())

    def idle_nudge(self, a):
        """until the main problem is settled, a main session that ended its turn is sent the urgent
        prompts/keep_working.txt once it has been idle long enough; it is then resumed with it and with anything
        else waiting in its inbox (so a backlog of old messages never reaches it without the notice).
        Idleness counts from the agent's last real work: a main run of at least "nudge_short_s" ("last_work") or a
        PR submission. Short runs that only read news do not reset it (run 2: A10 was woken by news every 15–45 min,
        so a wait counted from its last run never elapsed and it got no notice for 6.5 h). It also counts from the
        last notice ("last_nudge"), so a notice is never repeated before the wait has passed.
        The wait is config "idle_nudge_s", doubled after each nudge the agent did not work on (no real work and no
        new PR before its next run ended), up to "idle_nudge_max_s"; it resets once the agent works.
        Each nudge of a long-idle session costs a full prefill of its context, hence the backoff."""
        with self.lock:
            m = self.st["agents"][a]["main"]
            if self.main_settled() or m.get("state") != "waiting" or not m.get("last_end"):
                return False
            last_end = datetime.fromisoformat(m["last_end"]).timestamp()
            mine = sum(1 for p in self.st["prs"].values() if p.get("author") == a)
            if m.get("nudged_at") and last_end >= m["nudged_at"]:     # it ran after the last nudge: score it once
                worked = (m.get("last_work") or 0) >= m["nudged_at"] or mine > m.get("nudge_prs", 0)
                m["nudges"] = 0 if worked else m.get("nudges", 0) + 1
                m["nudged_at"] = None
                self.save()
            subs = [datetime.fromisoformat(x["t"]).timestamp() for p in self.st["prs"].values()
                    if p.get("author") == a for x in p.get("attempts") or [] if x.get("t")]
            ref = max([m.get("last_work") or 0] + subs) or last_end
            ref = max(ref, m.get("last_nudge") or 0)
            wait = min(CFG["idle_nudge_max_s"], CFG["idle_nudge_s"] * 2 ** m.get("nudges", 0))
            if time.time() - ref < wait or m.get("nudged_at"):
                return False
            m["nudged_at"], m["nudge_prs"] = time.time(), mine
            m["last_nudge"] = m["nudged_at"]
            # a fresh private random number with each notice, for sampling the next route from the agent's own
            # route map when its current route is finished or dead (as in the study session, section 6.4)
            u = round(random.random(), 4)
            m.setdefault("nudge_u", []).append(u)
            self.save()
        if self.ts_on and self.st.get("final"):   # maxcut: no new challenge starts any more
            self.send(a, P("keep_working_final.txt"), "keep_working")
        else:
            self.send(a, P("keep_working.txt").replace("{u}", f"{u:.4f}"), "keep_working")
        return True

    def check_exit(self, a):
        p = os.path.join(self.ws(a), "EXIT.md")
        if not os.path.exists(p):
            return False
        text = open(p, errors="replace").read()
        ag = self.st["agents"][a]
        if not self.main_settled():
            # exits are closed until a claim is merged; the agent is told once per EXIT.md version.
            h = hashlib.sha256(text.encode()).hexdigest()
            if ag.get("exit_rejected") != h:
                ag["exit_rejected"] = h
                self.send(a, P("exit_closed.txt"), "exit")
            return False
        need = ["why i stopped", "routes tried", "progress", "strongest result", "next route"]
        reason = re.search(r"no concrete untried route|blocked on|false or ill-posed", text, re.I)
        missing = [x for x in need if x not in text.lower()]
        if not missing and reason:
            return True
        h = hashlib.sha256(text.encode()).hexdigest()
        if ag.get("exit_rejected") != h:
            ag["exit_rejected"] = h
            self.send(a, "Your /workspace/EXIT.md does not follow the format of 'Honest exit' in "
                         "/materials/PUBLIC_RULES.md (missing: " + ", ".join(missing + ([] if reason else
                                                                                          ["one of the three reasons"]))
                      + "). It is ignored: you have not exited. Fix it, or delete it and continue.", "exit")
        return False

    def run_main(self, a, prompt, fork_from=None):
        ag = self.st["agents"][a]
        m = ag["main"]
        name = self.cname(a, "main")
        self.write_claude_md(a)
        with self.lock:
            m["state"], m["runs"] = "running", m.get("runs", 0) + 1
            m["resume_after_restart"] = False
            m["last_start"] = time.time()          # idle_nudge counts idleness from the last real work
            self.live[name] = (a, "main", time.time())
            self.save()
        clock = Clock(CFG["budgets"]["main_s"])
        try:
            out = self.runner.drive("main", self.adir(a, "home_main"), self.ws(a), m, prompt, clock, self.main_vols(a),
                                    f"{a}-main{m['runs']}", name, fork_from=fork_from)
        finally:
            self.release_slots(name)
            with self.lock:
                self.live.pop(name, None)
        with self.lock:
            m["state"], m["last_end"], m["last_outcome"] = "waiting", now(), out
            if time.time() - m.get("last_start", time.time()) >= CFG["nudge_short_s"]:   # a real work run
                m["last_work"] = time.time()
            if out == "stopped":
                m["resume_after_restart"] = True
            self.last_activity = time.time()
            f = session_file(self.adir(a, "home_main"), m["sid"])
            if f:
                snap = f"main-{m['sid'][:8]}-{m['runs']}.jsonl"
                shutil.copy2(f, self.adir(a, "fork_base", snap))
                old = sorted(glob.glob(self.adir(a, "fork_base", "main-*.jsonl")), key=os.path.getmtime)
                for o in old[:-3]:
                    os.remove(o)
                ag["snapshot"] = snap
                tok = context_tokens(f)
                m["context_tokens"] = tok
                if tok > CFG["rotate_context_tokens"] and not m.get("rotate"):
                    m["rotate"] = "size"
                    self.L(f"{a}: main session context is {tok} tokens; rotating")
            self.save()
        if out == "error":
            self.record_crash(a, m)
        elif out == "ended":
            with self.lock:
                ag["crash"] = []
        if self.check_exit(a):
            with self.lock:
                ag["exited"] = True
                self.save()
            self.L(f"{a}: wrote a valid EXIT.md; its main session stops (its side session keeps reviewing)")
            self.event("exit", agent=a)

    def record_crash(self, a, m):
        """CORAL's circuit breaker (`coral/agent/manager.py` _record_crash / _should_pause_for_burst / _enter_paused,
        Apache-2.0): `threshold` failed segments within `window_s` pause the agent for `pause_s` and write a fault
        dump; on expiry the history is cleared and the agent resumes."""
        cb = CFG["crash_breaker"]
        ag = self.st["agents"][a]
        with self.lock:
            t = time.time()
            ag["crash"] = [x for x in ag.get("crash", []) if x > t - cb["window_s"]] + [t]
            burst = len(ag["crash"]) >= cb["threshold"]
            if burst:
                ag["paused_until"] = t + cb["pause_s"]
                ag["crash"] = []
            self.save()
        if burst:
            segs = (m.get("segments") or [])[-5:]
            write_text(os.path.join(self.rd, "faults", f"{a}-{now().replace(':', '')}.json"),
                       json.dumps({"agent": a, "sid": m.get("sid"), "segments": segs}, indent=1))
            self.flag(f"{a} paused for {fmt_s(cb['pause_s'])} after {cb['threshold']} failed segments", agent=a)

    # ================================================================== side sessions
    def new_task(self, a, kind, pid, letter=None, rnd=0, attempt=0):
        with self.lock:
            pr = self.st["prs"][pid]
            tid = f"T{self.st['next_task']:05d}"
            self.st["next_task"] += 1
            self.st["tasks"][tid] = {"id": tid, "agent": a, "kind": kind, "pr": pid, "letter": letter, "round": rnd,
                                     "panel": pr["panel"]["n"], "status": "queued", "created": now(),
                                     "created_ts": time.time(), "submitted": {}, "nudges": 0, "attempt": attempt}
            self.st["agents"][a]["side_queue"].append(tid)
            self.save()
        self.side_wake[a].set()
        return tid

    def next_task(self, a):
        """Priority by kind (an author's rebuttal first, then replies and votes, then new reviews); new reviews
        round-robin over PR authors: an author who submits many PRs waits longer, nobody else."""
        with self.lock:
            ag = self.st["agents"][a]
            if ag["phase"] != "main" or not ag.get("snapshot"):
                return None
            q = [t for t in ag["side_queue"] if self.st["tasks"][t]["status"] == "queued"]
            if not q:
                return None
            served = self.st["served"]

            def key(t):
                x = self.st["tasks"][t]
                return (KIND_PRIO[x["kind"]], served.get(self.st["prs"][x["pr"]]["author"], 0) if x["kind"] == "review"
                        else 0, t)
            q.sort(key=key)
            return q[0]

    def side_loop(self, a, delay):
        self._sleep(delay)
        while not self.stop_ev.is_set():
            tid = self.next_task(a)
            if not tid:
                self.side_wake[a].wait(15)
                self.side_wake[a].clear()
                continue
            try:
                self.run_task(tid)
            except Exception as e:
                self.L(f"{a}: side task {tid} error: {e!r}\n{traceback.format_exc()[-2000:]}")
                with self.lock:
                    t = self.st["tasks"][tid]
                    t["status"], t["error"] = "failed", repr(e)[:500]
                    self.st["agents"][a]["side_running"] = None
                    self.live.pop(self.cname(a, "side"), None)
                    self.save()
                self.kick(self.st["tasks"][tid]["pr"])

    def session_key(self, t):
        return "author" if t["kind"] == "rebuttal" else t["letter"]

    def prepare_side_ws(self, t):
        pr = self.st["prs"][t["pr"]]
        dst = self.adir(t["agent"], "side_ws", f"{t['pr']}-{self.session_key(t)}")
        ev_keep = None
        if os.path.isdir(os.path.join(dst, "Evidence")) and not os.path.islink(os.path.join(dst, "Evidence")):
            ev_keep = os.path.join(self.rd, "gate_work", f".ev-{uuid.uuid4().hex[:6]}")
            shutil.move(os.path.join(dst, "Evidence"), ev_keep)
        gate.copy_tree(pr["gate_ws"], dst)
        if t["kind"] != "rebuttal":     # reviewers get the description in step 2, never as a file
            d = os.path.join(dst, "Pool", t["pr"])
            for f in glob.glob(os.path.join(d, "**", "*.md"), recursive=True):
                os.remove(f)
        if ev_keep:
            shutil.move(ev_keep, os.path.join(dst, "Evidence"))
        else:
            os.makedirs(os.path.join(dst, "Evidence"), exist_ok=True)
        shutil.copy2(os.path.join(self.pool.repo, "INDEX.md"), os.path.join(dst, "INDEX.md"))
        for src, name in ((self.adir(t["agent"], "reviews.md"), "MY_REVIEWS.md"),
                          (os.path.join(self.ws(t["agent"]), "NOTES.md"), "MY_NOTES.md")):
            if os.path.isfile(src) and not os.path.islink(src):
                shutil.copyfile(src, os.path.join(dst, name))
                os.chmod(os.path.join(dst, name), 0o444)
        return dst

    def steps_of(self, t):
        return ["step1", "step2"] if t["kind"] == "review" else [t["kind"]]

    def next_step(self, t):
        for s in self.steps_of(t):
            if s not in t["submitted"]:
                return s
        return None

    def wait_revision(self, t):
        while t.get("revision_pending") and not self.stop_ev.is_set():
            time.sleep(10)

    def run_task(self, tid):
        t = self.st["tasks"][tid]
        a = t["agent"]
        ag = self.st["agents"][a]
        pr = self.st["prs"][t["pr"]]
        if pr["status"] != "in_review" or t.get("canceled") or t["panel"] != pr["panel"]["n"]:
            with self.lock:
                t["status"] = "skipped"
                self.save()
            self.kick(t["pr"])
            return
        key = self.session_key(t)
        ws = self.prepare_side_ws(t)
        name = self.cname(a, "side")
        with self.lock:
            sess = pr.setdefault("sessions", {}).setdefault(key if key == "author" else f"{key}",
                                                            {"sid": str(uuid.uuid4()), "agent": a})
            t["status"], t["started"], ag["side_running"] = "running", now(), tid
            self.live[name] = (a, "side", time.time())
            if t["kind"] == "review" and not t["submitted"]:
                self.st["served"][pr["author"]] = self.st["served"].get(pr["author"], 0) + 1
            self.save()
        fork_from = None if session_file(self.adir(a, "home_side"), sess["sid"]) else f"/fork_base/{ag['snapshot']}"
        budget = CFG["budgets"][{"review": "review_s", "rebuttal": "rebuttal_s", "reply": "reply_s", "vote": "vote_s",
                                 "share": "vote_s"}[t["kind"]]]
        clock = Clock(budget)
        try:
            while not self.stop_ev.is_set():
                step = self.next_step(t)
                if step is None:
                    break
                prompt = self.task_prompt(t, step)
                tries = 0
                while not self.stop_ev.is_set():
                    out = self.runner.drive("side", self.adir(a, "home_side"), ws, sess, prompt, clock,
                                            self.side_vols(a), f"{a}-{tid}-{step}", name, fork_from=fork_from,
                                            env_extra={"GEVO_TASK": tid})
                    fork_from = None
                    self.release_slots(name)
                    self.wait_revision(t)
                    if step in t["submitted"] or out in ("timeout", "error", "stopped") or tries >= 2:
                        break
                    tries += 1
                    prompt = P("side_nudge.txt").format(step=step)
                if step not in t["submitted"]:
                    break
        finally:
            with self.lock:
                self.live.pop(name, None)
                ag["side_running"] = None
        with self.lock:
            done = self.next_step(t) is None
            if self.stop_ev.is_set() and not done:
                t["status"] = "queued"     # resume after a restart
                self.save()
                return
            t["status"] = "done" if done else "failed"
            t["ended"] = now()
            self.last_activity = time.time()
            self.save()
        self.kick(t["pr"])
        self.task_summary_to_main(t)

    def task_summary_to_main(self, t):
        if t["status"] != "done":
            return
        pr = self.st["prs"][t["pr"]]
        sub = t["submitted"]
        note = ""
        for s in sub.values():
            if isinstance(s, dict) and str(s.get("note_to_main", "")).strip():
                note = "\nIts note to you: " + str(s["note_to_main"])[:1000]
        if t["kind"] == "review":
            iss = (sub.get("step1", {}).get("issues") or []) + (sub.get("step2", {}).get("issues") or [])
            lst = "".join(f"\n- [{x.get('severity')}] {str(x.get('location'))[:120]}: {str(x.get('problem'))[:300]}"
                          for x in iss[:10])
            txt = (f"Your side session reviewed {t['pr']} ({pr.get('type')}: {pr.get('title')}) as reviewer "
                   f"{t['letter']}: {len(iss)} issue(s) raised, provisional vote {sub.get('step2', {}).get('vote')}."
                   f"{lst}{note}")
            self.log_review(t, txt)
        elif t["kind"] in ("vote", "share"):
            v = sub.get(t["kind"], {})
            txt = (f"Your side session cast its final vote on {t['pr']} ({pr.get('title')}) as reviewer {t['letter']}: "
                   f"{v.get('vote')}. Reason: {str(v.get('reason', ''))[:500]}{note}")
            self.log_review(t, txt)
        elif t["kind"] == "rebuttal":
            r = sub.get("rebuttal", {})
            acts = ", ".join(f"{k}: {v.get('action')}" for k, v in (r.get("responses") or {}).items())
            txt = (f"Your side session answered the reviewers of your PR {t['pr']} (round "
                   f"{t['round'] - pr.get('round_base', 0)})" + (" and revised it" if r.get("revised") else "")
                   + f". Answers: {acts or 'none'}.{note}")
        else:
            return
        self.send(t["agent"], txt, "side-session", urgent=False)

    def log_review(self, t, txt):
        with open(self.adir(t["agent"], "reviews.md"), "a") as o:
            o.write(f"\n## {now()} {t['pr']} reviewer {t['letter']} ({t['kind']})\n{txt}\n")

    # ================================================================== prompts for side tasks
    def gate_report(self, pr):
        rv = pr["revisions"][-1]
        p = rv.get("report")
        txt = open(p, errors="replace").read() if p and os.path.exists(p) else ""
        ck = pr.get("check") or {}   # the check of this version (verifier or public self-test)
        if ck.get("rev") == rv["r"] and ck.get("kind") == "challenge":   # maxcut: the live challenge tally
            with self.lock:
                txt += ("\n\n" + self.ch_render(pr["id"], ck) + "\n(The challenge decides whether this candidate is "
                        "better than the champion; reviewers judge legitimacy, limits, validity and the description.)")
        elif ck.get("rev") == rv["r"] and ck.get("text"):
            txt += "\n\n" + ck["text"]
        elif ck.get("rev") == rv["r"] and ck.get("status") == "pending":
            txt += ("\n\n(The " + ("public self-test" if ck.get("kind") == "selftest" else "official verification")
                    + " of this version is still running; it is added here when done.)")
        return txt

    def earlier_issue_ids(self, pr):
        """Open issues raised by reviewers of earlier panels (they must be judged by the current panel)."""
        cur = set(pr["active"]) | set(pr["panel"].get("dropped", []))
        return [i for i in self.open_issue_ids(pr) if issue_letter(i) not in cur
                and pr["issues"][i].get("panel", 0) < pr["panel"]["n"]]

    def task_prompt(self, t, step):
        pr = self.st["prs"][t["pr"]]
        ctx = {"pr": t["pr"], "type": pr.get("type"), "title": pr.get("title"), "letter": t.get("letter") or "",
               "round": t.get("round", 0) - pr.get("round_base", 0), "rounds": R["rounds"],
               "gate_report": self.gate_report(pr), "description": pr.get("description", ""),
               "issues": self.render_issues(t["pr"]), "panel": pr["panel"]["n"], "max_seeds": R["max_seeds"]}
        kind = pr["panel"]["kind"]
        if t["kind"] == "review" and step == "step1":
            return P("review_step1.txt").format(**ctx) + ("\n\n" + P("rereview_note.txt").format(**ctx)
                                                           if kind != "first" else "")
        if t["kind"] == "review" and step == "step2":
            s = P("review_step2.txt").format(**ctx)
            ids = self.earlier_issue_ids(pr)
            if ids:
                s += "\n\n" + P("earlier_issues.txt").format(issues=self.render_issues(t["pr"], only=ids),
                                                             ids=", ".join(ids))
            return s
        if t["kind"] == "share":
            ctx["reviews"] = self.render_reviews(pr)
            return P("share_vote.txt").format(**ctx)
        if t["kind"] == "rebuttal":
            return P("rebuttal.txt").format(**ctx)
        if t["kind"] == "reply":
            return P("reply.txt").format(**ctx)
        if t["kind"] == "vote":
            return P("vote.txt").format(**ctx)
        raise ValueError(t["kind"])

    def render_reviews(self, pr):
        L = []
        for letter in pr["active"]:
            rv = (pr.get("reviews") or {}).get(letter) or {}
            L.append(f"### Reviewer {letter}")
            for s in ("step1", "step2"):
                for x in (rv.get(s) or {}).get("attacks") or []:
                    L.append(f"- attack: {str(x.get('method'))[:300]} on {str(x.get('target'))[:200]} -> "
                             f"{str(x.get('result'))[:600]}")
            L.append(f"Summary: {str((rv.get('step2') or {}).get('summary', ''))[:1500]}")
            L.append("")
        return "\n".join(L)

    def render_issues(self, pid, only=None):
        pr = self.st["prs"][pid]
        L = []
        cur = len(pr.get("revisions", []))
        for iid, it in sorted(pr.get("issues", {}).items(), key=lambda x: (len(issue_letter(x[0])), x[0])):
            if only is not None and iid not in only:
                continue
            panel_note = "" if it.get("panel", 1) == pr["panel"]["n"] else f", earlier panel {it.get('panel', 1)}"
            L.append(f"### Issue {iid} (reviewer {issue_letter(iid)}{panel_note}, severity {it['severity']})"
                     + (f" — WITHDRAWN: {str(it['withdrawn'])[:600]}" if it.get("withdrawn") else ""))
            L.append(f"Location: {it.get('location', '')}")
            L.append(f"Problem: {it.get('problem', '')}")
            if it.get("evidence"):
                er = it.get("evidence_result") or {}
                state = gate.render_evidence(er) if er.get("rev") == cur else "not yet checked on the current revision"
                L.append(f"Evidence {it['evidence']}: {state}\n```lean\n{self.evidence_text(pid, iid)[:4000]}\n```")
            for r, resp in sorted((pr.get("rebuttals") or {}).items(), key=lambda x: int(x[0])):
                x = (resp.get("responses") or {}).get(iid)
                if x:
                    L.append(f"Author (round {int(r) - pr.get('round_base', 0)}): [{x.get('action')}] "
                             f"{str(x.get('text', ''))[:3000]}")
                    ae = (pr.get("author_evidence") or {}).get(f"{r}:{iid}")
                    if ae:
                        st = gate.render_evidence(ae.get("result")) if (ae.get("result") or {}).get("rev") == cur \
                            else "not yet checked on the current revision"
                        L.append(f"Author's evidence {ae['file']}: {st}\n```lean\n{ae.get('text', '')[:3000]}\n```")
            for r, reps in sorted((pr.get("replies") or {}).items(), key=lambda x: int(x[0])):
                for letter, rep in sorted(reps.items()):
                    s = (rep.get("statuses") or {}).get(iid)
                    if s:
                        L.append(f"Reviewer {letter} (round {int(r) - pr.get('round_base', 0)}): {s.get('status')} — "
                                 f"{str(s.get('reason', ''))[:1500]}")
            for letter, rv in sorted((pr.get("reviews") or {}).items()):
                e = ((rv.get("step2") or {}).get("earlier") or {}).get(iid)
                if e:
                    L.append(f"Reviewer {letter} (re-review): {'holds' if e.get('holds') else 'does not hold'} — "
                             f"{str(e.get('reason', ''))[:1500]}")
            L.append("")
        return "\n".join(L) if L else "(no issues)"

    def evidence_text(self, pid, iid):
        p = os.path.join(self.rd, "prs", pid, "evidence", f"{iid}.lean")
        return open(p, errors="replace").read() if os.path.exists(p) else ""

    def render_thread(self, pid, public):
        pr = self.st["prs"][pid]
        L = [f"# {pid}: {pr.get('type')} — {pr.get('title')}", "",
             f"Status: {pr['status']}; review panels: {len(pr.get('panels', []))}; revisions: "
             f"{len(pr.get('revisions', []))}", ""]
        if pr.get("description"):
            L += ["## Description (PR.md)", pr["description"][:20000], ""]
        L += ["## Issues and discussion", self.render_issues(pid), ""]
        if public:
            for pnl in pr.get("panels", []):
                d = pnl.get("decision")
                if not d:
                    continue
                L += [f"## Panel {pnl['n']} ({pnl['kind']}): final votes"]
                for letter, v in sorted((d.get("votes") or {}).items()):
                    L.append(f"- Reviewer {letter}: {v.get('vote')} — {str(v.get('reason', ''))[:2000]}")
                L += [f"Panel decision: {d.get('result')}", ""]
            if pr.get("decision"):
                L += [f"## Decision: {pr['decision'].get('result')} — {pr['decision'].get('reason', '')}"]
        return "\n".join(L)

    # ================================================================== broker
    def broker_loop(self):
        while not self.stop_ev.is_set():
            for a in self.ids:
                for origin in ("io_main", "io_side"):
                    d = self.adir(a, origin, "req")
                    try:
                        names = sorted(os.listdir(d))
                    except OSError:
                        continue
                    for f in names:
                        if not REQ_RX.match(f):
                            continue
                        p = os.path.join(d, f)
                        try:
                            req = json.load(open(p))
                        except ValueError:
                            continue
                        except OSError:
                            continue
                        os.remove(p)
                        if not isinstance(req, dict):
                            continue
                        rid = req.get("id")
                        try:
                            resp = self.handle(a, origin, req)
                        except Exception as e:
                            resp = {"error": f"harness error: {type(e).__name__}: {e}"}
                            self.L(f"broker error ({a}, {req.get('op')}): {e!r}\n{traceback.format_exc()[-1500:]}")
                        append_jsonl(os.path.join(self.rd, "broker.jsonl"),
                                     {"t": now(), "agent": a, "origin": origin,
                                      "req": {k: str(v)[:300] for k, v in req.items()},
                                      "resp": resp if resp is None else {k: str(v)[:300] for k, v in resp.items()}})
                        if resp is not None:
                            self.respond(a, origin, rid, resp)
            time.sleep(0.5)

    def respond(self, a, origin, rid, resp):
        if not rid or not re.match(r"^[0-9a-f]{12}$", str(rid)):
            return
        d = self.adir(a, origin, "out")
        tmp = os.path.join(d, f".{rid}.tmp")
        json.dump(resp, open(tmp, "w"))
        os.replace(tmp, os.path.join(d, f"{rid}.json"))

    def respond_pending(self, rid, resp):
        x = self.pending.pop(rid, None)
        if x:
            self.respond(x[0], x[1], rid, resp)

    def handle(self, a, origin, req):
        op = req.get("op")
        ag = self.st["agents"][a]
        if op == "slot_acquire":
            return self.slot_acquire(a, origin, req)
        if op == "slot_release":
            return self.slot_release(req.get("grant"))
        if op == "big_acquire":
            return self.big_acquire(a, origin, req)
        if op == "big_release":
            return self.big_release(req.get("grant"))
        if ag["phase"] != "main":
            return {"error": "not available during your study session: study the problem and write your plan"}
        if op == "review_submit":
            if origin != "io_side":
                return {"error": "review-submit is only for review tasks (your side session runs them)"}
            return self.review_submit(a, req)
        if op == "pr_status":
            return self.pr_status(a, req.get("pr", ""))
        if op == "pr_show":
            return self.pr_show(a, req.get("pr", ""))
        if op == "pr_list":
            return self.pr_list(a)
        if op == "lab":            # maxcut: main and review sessions; charged to the agent
            return self.lab_req(a, origin, req)
        if origin != "io_main":
            return {"error": f"`{op}` is not available in a review session"}
        if op == "pr_new":
            return self.pr_new(a, req.get("slug", ""))
        if op == "pr_submit":
            return self.pr_submit(a, req.get("pr", ""))
        if op == "pr_withdraw":
            return self.pr_withdraw(a, req.get("pr", ""))
        if op == "pr_adopt":
            return self.pr_adopt(a, req.get("pr", ""))
        if op == "pool_update":
            self.pending[req.get("id")] = (a, origin)
            threading.Thread(target=self.pool_update, args=(a, req.get("id")), daemon=True).start()
            return None
        if op == "draft_check":   # official-check (Lean tasks)
            return self.draft_check_req(a, req)
        return {"error": f"unknown request {op!r}"}

    def pool_update(self, a, rid):
        try:
            head = self.pool.sync_to(self.ws(a))
            merged = self.pool.merged_ids()
            with self.lock:
                seen = set(self.st["agents"][a].get("pool_seen", []))
                self.st["agents"][a]["pool_seen"] = merged
                self.save()
            new = [x for x in merged if x not in seen]
            self.respond_pending(rid, {"text": f"Pool updated to {head[:10]}. Merged PRs: {len(merged)}"
                                               + (f"; new since your last update: {', '.join(new)}" if new else "")
                                               + ". See /workspace/INDEX.md."})
        except Exception as e:
            self.respond_pending(rid, {"error": f"harness error during pool-update: {e}"})

    # ------------------------------------------------------------------ build slots (leases)
    def slot_acquire(self, a, origin, req):
        with self.lock:
            name = self.cname(a, "main" if origin == "io_main" else "side")
            if len(self.slot_grants) < CFG["build_slots"] and not self.slot_wait:
                g = uuid.uuid4().hex[:10]
                self.slot_grants[g] = (name, time.time())
                return {"grant": g, "text": "slot granted"}
            self.slot_wait.append((req.get("id"), name, a, origin))
            self.pending[req.get("id")] = (a, origin)
            return None

    def slot_release(self, g):
        with self.lock:
            self.slot_grants.pop(g, None)
            self._grant_waiting()
        return {"text": "released"}

    def release_slots(self, name):
        with self.lock:
            for g in [g for g, (n, _) in self.slot_grants.items() if n == name]:
                self.slot_grants.pop(g)
            for w in [w for w in self.slot_wait if w[1] == name]:
                self.pending.pop(w[0], None)
            self.slot_wait = [w for w in self.slot_wait if w[1] != name]
            self._grant_waiting()
        self.big_drop(name)   # the container ended; its large-memory lease or place in the queue goes too

    def _grant_waiting(self):
        while self.slot_wait and len(self.slot_grants) < CFG["build_slots"]:
            rid, name, a, origin = self.slot_wait.pop(0)
            if name not in self.live:       # its container ended meanwhile
                self.pending.pop(rid, None)
                continue
            g = uuid.uuid4().hex[:10]
            self.slot_grants[g] = (name, time.time())
            self.pending.pop(rid, None)
            self.respond(a, origin, rid, {"grant": g, "text": "slot granted"})

    def expire_slots(self):
        with self.lock:
            t = time.time()
            old = [g for g, (n, t0) in self.slot_grants.items() if t - t0 > CFG["slot_lease_s"] or n not in self.live]
            for g in old:
                self.L(f"build slot {g} of {self.slot_grants[g][0]} expired")
                self.slot_grants.pop(g)
            if old:
                self._grant_waiting()
            b = self.big_grant
        # a large-memory lease of an agent's container expires like a build slot
        if b and b["kind"] == "agent" and (time.time() - b["t"] > CFG["big_memory"]["lease_s"] or b["name"] not in self.live):
            self.L(f"large-memory lease {b['g']} of {b['name']} expired")
            self.big_release(b["g"])

    # ------------------------------------------------------------------ the large-memory lease
    # A Lean build that is killed for lack of memory is retried once with config "big_memory"."memory" (32 GB), by the
    # agents' `lake` wrapper (broker ops big_acquire / big_release) and by the gate (gate.big_memory). One such build
    # runs at a time in the whole run; others wait in a queue (first in, first out). For an agent, the harness raises
    # the memory limit of its running container with `docker update` while the lease is held and restores it after.
    def _docker_mem(self, name, memory, swap):
        p = subprocess.run(["docker", "update", "--memory", str(memory), "--memory-swap", str(swap), name],
                           capture_output=True, text=True)
        return p.returncode == 0, (p.stdout + p.stderr).strip()[:300]

    def _big_raise(self, entry):
        p = subprocess.run(["docker", "inspect", "-f", "{{.HostConfig.Memory}} {{.HostConfig.MemorySwap}}",
                            entry["name"]], capture_output=True, text=True)
        try:
            entry["orig"] = tuple(int(x) for x in p.stdout.split())
        except ValueError:
            return False, (p.stdout + p.stderr).strip()[:300]
        big = CFG["big_memory"]["memory"]
        return self._docker_mem(entry["name"], big, big)

    def _big_lower(self, entry):
        """Restore the container's own limits; retried while its memory use is still above them."""
        mem, swap = entry.get("orig") or (0, 0)
        if not mem:
            return
        for i in range(40):
            if entry["name"] not in self.live:
                return
            ok, why = self._docker_mem(entry["name"], mem, swap)
            if ok:
                return
            time.sleep(15)
        self.flag("large-memory lease: could not restore a container's memory limit", name=entry["name"], why=why)

    def big_acquire(self, a, origin, req):
        name = self.cname(a, "main" if origin == "io_main" else "side")
        entry = {"g": uuid.uuid4().hex[:10], "kind": "agent", "name": name, "a": a, "origin": origin,
                 "rid": req.get("id"), "t": time.time()}
        with self.lock:
            if self.big_grant or self.big_wait:
                self.big_wait.append(entry)
                self.pending[req.get("id")] = (a, origin)
                self.L(f"large-memory lease: {name} waits ({len(self.big_wait)} in the queue)")
                return None
            self.big_grant = entry
        return self._big_start(entry, respond=False)

    def _big_start(self, entry, respond=True):
        """The lease goes to `entry`: raise its container's limit (agents) or wake its thread (gate)."""
        if entry["kind"] == "gate":
            entry["ev"].set()
            return None
        ok, why = self._big_raise(entry)
        if not ok:
            self.L(f"large-memory lease: docker update of {entry['name']} failed: {why}")
            resp = {"error": "the harness could not raise your memory limit (not a verdict on your build): " + why}
            with self.lock:
                if self.big_grant is entry:
                    self.big_grant = None
            self._big_next()
        else:
            entry["t"] = time.time()
            self.L(f"large-memory lease {entry['g']} granted to {entry['name']} ({CFG['big_memory']['memory']})")
            resp = {"grant": entry["g"], "text": f"large-memory lease granted: up to {CFG['big_memory']['memory']}"}
        if respond:
            self.pending.pop(entry["rid"], None)
            self.respond(entry["a"], entry["origin"], entry["rid"], resp)
            return None
        return resp

    def _big_next(self):
        with self.lock:
            if self.big_grant:
                return
            while self.big_wait:
                e = self.big_wait.pop(0)
                if e["kind"] == "agent" and e["name"] not in self.live:
                    self.pending.pop(e["rid"], None)
                    continue
                self.big_grant = e
                break
            else:
                return
        threading.Thread(target=self._big_start, args=(e,), daemon=True).start()

    def big_release(self, g):
        with self.lock:
            e = self.big_grant
            if not e or e["g"] != g:
                return {"text": "released"}
            self.big_grant = None
        if e["kind"] == "agent":
            threading.Thread(target=self._big_lower, args=(e,), daemon=True).start()
        self.L(f"large-memory lease {g} of {e['name']} released after {time.time() - e['t']:.0f} s")
        self._big_next()
        return {"text": "released"}

    def big_drop(self, name):
        with self.lock:
            for e in [e for e in self.big_wait if e.get("name") == name]:
                self.pending.pop(e.get("rid"), None)
            self.big_wait = [e for e in self.big_wait if e.get("name") != name]
            g = self.big_grant["g"] if self.big_grant and self.big_grant["name"] == name else None
            if g:
                self.big_grant["orig"] = None   # the container is gone: nothing to restore
        if g:
            self.big_release(g)

    @contextlib.contextmanager
    def big_memory(self, label):
        """For the gate: wait for the lease (blocking this job thread), hold it during the retry, release it."""
        e = {"g": uuid.uuid4().hex[:10], "kind": "gate", "name": label, "t": time.time(), "ev": threading.Event()}
        with self.lock:
            if not self.big_grant and not self.big_wait:
                self.big_grant = e
                e["ev"].set()
            else:
                self.big_wait.append(e)
        self.L(f"large-memory lease: {label} {'granted' if e['ev'].is_set() else 'waits'}")
        while not e["ev"].wait(30):
            if self.stop_ev.is_set():
                with self.lock:
                    self.big_wait = [x for x in self.big_wait if x is not e]
                raise RuntimeError("stopping while waiting for the large-memory lease")
        e["t"] = time.time()
        try:
            yield CFG["big_memory"]["memory"]
        finally:
            self.big_release(e["g"])

    # ------------------------------------------------------------------ PR requests (main sessions)
    def own_pr_dir(self, a, pid):
        d = os.path.join(self.ws(a), "Pool", pid)
        base = os.path.realpath(os.path.join(self.ws(a), "Pool"))
        if os.path.islink(d) or os.path.islink(os.path.join(self.ws(a), "Pool")) \
                or not os.path.realpath(d).startswith(base + os.sep):
            return None
        return d

    def pr_new(self, a, slug):
        if not re.match(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,40}$", slug or ""):
            return {"error": "slug: letters, digits, - and _ (a short name for your own reference)"}
        with self.lock:
            pid = pr_id(self.st["next_pr"])
            self.st["next_pr"] += 1
            self.st["prs"][pid] = {"id": pid, "author": a, "slug": slug, "status": "draft", "created": now(),
                                   "attempts": [], "revisions": [], "issues": {}, "reviewers": {}, "active": [],
                                   "panels": [], "panel": {"n": 0, "kind": "none"}, "seed": 0, "revival": 0}
            self.st["agents"][a]["stats"]["pr_count"] += 1
            self.save()
        d = self.own_pr_dir(a, pid)
        if d is None:
            return {"error": "your /workspace/Pool directory must not contain symbolic links"}
        os.makedirs(d, exist_ok=True)
        if not os.path.exists(os.path.join(d, "PR.md")):
            write_text(os.path.join(d, "PR.md"), P("pr_template.md").replace("{pr}", pid))
        return {"id": pid, "text": f"{pid} allocated. Put the candidate's files in /workspace/Pool/{pid}/app/ "
                                   f"(they are copied over the pristine /app; app/build.sh is required for a "
                                   f"claim) and fill in /workspace/Pool/{pid}/PR.md; check that it builds with "
                                   f"`cand-test {pid}`, measure it with `lab run {pid} ...`; submit with "
                                   f"`pr submit {pid}`."}

    def new_attempt(self, pr, src, purpose, tid=None):
        """Copy a submission (symbolic links kept as links, so the gate can refuse them)."""
        n = len(pr["attempts"]) + 1
        dst = os.path.join(self.rd, "prs", pr["id"], f"a{n}", "files")
        if os.path.exists(os.path.dirname(dst)):
            shutil.rmtree(os.path.dirname(dst))
        os.makedirs(os.path.dirname(dst))
        shutil.copytree(src, dst, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        pr["attempts"].append({"n": n, "t": now(), "files": dst, "purpose": purpose, "status": "gating", "tid": tid})
        return n

    def pr_submit(self, a, pid):
        with self.lock:
            pr = self.st["prs"].get(pid)
            if not pr or pr["author"] != a:
                return {"error": f"{pid} is not one of your PRs (allocate one with `pr new <slug>`)"}
            if pr["status"] not in ("draft", "gate_failed"):
                return {"error": f"{pid} is {pr['status']}; only a draft or a PR that failed the gate can be submitted. "
                                 "To change a PR under review, answer the reviewers (your side session does that); "
                                 "after a rejection, start a new PR with `revises: " + pid + "` in its PR.md."}
            src = self.own_pr_dir(a, pid)
            if src is None or not os.path.isdir(src):
                return {"error": f"/workspace/Pool/{pid}/ does not exist (or is a symbolic link)"}
            n = self.new_attempt(pr, src, "submit")
            pr["status"] = "gating"
            self.save()
        self.jobs.put({"op": "gate", "pid": pid, "attempt": n, "purpose": "submit", "tries": 0})
        self.event("pr_submit", pr=pid, agent=a, attempt=n)
        return {"text": f"{pid} submitted (attempt {n}). The gate runs first (minutes); then a claim is reviewed and "
                        "challenged against the champion at the same time. The gate report, the challenge tally and "
                        "the review results arrive as messages. You can keep working meanwhile."}

    def pr_withdraw(self, a, pid):
        with self.lock:
            pr = self.st["prs"].get(pid)
            if not pr or pr["author"] != a:
                return {"error": f"{pid} is not one of your PRs"}
            status = pr["status"]
        # maxcut: an accepted claim (merging) whose challenge is still undecided may be withdrawn too; merge_lock
        # keeps it from being merged at the same moment
        merging = status == "merging" and self.ts_on \
            and ((pr.get("check") or {}).get("kind") == "challenge") and pr["check"].get("status") == "pending"
        if merging and not self.merge_lock.acquire(timeout=60):
            return {"error": f"{pid} is being merged right now; try again in a minute"}
        try:
            with self.lock:
                ok_merging = merging and pr["status"] == "merging" and (pr.get("check") or {}).get("status") == "pending"
                if pr["status"] in ("merged", "rejected", "withdrawn", "conflict") \
                        or (pr["status"] == "merging" and not ok_merging):
                    return {"error": f"{pid} is already {pr['status']}"}
                running = (pr.get("check") or {}).get("kind") == "challenge" and pr["check"].get("status") == "pending"
                # maxcut: withdrawing a claim whose challenge is undecided costs nothing
                submitted = bool(pr["attempts"]) and not running
                self.cancel_tasks(pid)
                pr["status"] = "withdrawn"
                pr["decision"] = {"result": "withdrawn", "t": now(), "reason": "withdrawn by the author"}
                if submitted:
                    self.st["agents"][a]["stats"]["nonmerge"] += 1
                self.save()
        finally:
            if merging:
                self.merge_lock.release()
        self.ts_pr_closed(pid, "withdrawn", "withdrawn by the author")   # maxcut: stops its challenge at once
        self.publish(pid)
        if submitted:
            self.after_nonmerge(a)
        return {"text": f"{pid} withdrawn" + (" (its challenge is stopped; its test threads are free)." if running
                                             else ".")}

    def pr_adopt(self, a, src):
        with self.lock:
            spr = self.st["prs"].get(src)
            if not spr or spr["status"] != "rejected":
                return {"error": f"{src} is not a rejected PR"}
            if spr.get("failure_class") not in ("near_miss", "text"):
                return {"error": f"{src} cannot seed a rescue: it was rejected for an integrity reason or with a defect "
                                 "shown by valid compiled evidence. If its idea is still needed, write a new PR with a "
                                 "changed statement."}
            if not spr.get("revisions"):
                return {"error": f"{src} has no reviewed version"}
            files = spr["revisions"][-1]["files"]
        r = self.pr_new(a, f"rescue-{src}")
        if r.get("error"):
            return r
        nid = r["id"]
        d = self.own_pr_dir(a, nid)
        for rel in gate.pr_files(files):
            p = os.path.join(files, rel)
            if rel.endswith(".lean") and not os.path.islink(p):
                code = open(p, errors="replace").read().replace(f"Pool.{src}", f"Pool.{nid}")
                os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
                write_text(os.path.join(d, rel), code)
        write_text(os.path.join(d, "PR.md"), P("pr_template.md").replace("{pr}", nid)
                   .replace("type: lemma", "type: rescue").replace("rescues:", f"rescues: {src}"))
        return {"id": nid, "text": f"{nid} created from {src}: its Lean files are copied into /workspace/Pool/{nid}/ "
                                   f"with the namespace renamed to Pool.{nid}. Read /public/prs/{src}/thread.md for "
                                   f"the reasons it was rejected, fix them (the same content is refused), write "
                                   f"PR.md, then `pr submit {nid}`."}

    def pr_status(self, a, pid):
        with self.lock:
            if pid:
                pr = self.st["prs"].get(pid)
                if not pr:
                    return {"error": f"no PR {pid}"}
                if pr["author"] != a and pr["status"] not in ("merged", "rejected", "withdrawn", "conflict"):
                    return {"text": f"{pid}: {pr['status']} (details are visible to its author until it is decided)"}
                d = pr.get("decision") or {}
                chl = self.ch_brief(pr) if self.ts_on else ""
                return {"text": f"{pid}: {pr['status']}; type {pr.get('type')}; attempts {len(pr['attempts'])}; "
                                f"reviewed revisions {len(pr['revisions'])}; review panel {pr['panel']['n']}; phase "
                                f"{pr.get('phase')}; discussion round {pr.get('round', 0) - pr.get('round_base', 0)}"
                                + (f"; {chl} (table: /public/challenges/{pid}.md)" if chl else "")
                                + (f"; decision: {d.get('result')} — {str(d.get('reason', ''))[:300]}" if d else "")}
            mine = [(k, v["status"], v.get("title") or v.get("slug")) for k, v in self.st["prs"].items() if v["author"] == a]
        return {"text": "Your PRs:\n" + ("\n".join(f"  {k}: {s} — {t}" for k, s, t in mine) or "  (none)")}

    def pr_list(self, a):
        with self.lock:
            rej = [(k, v.get("type"), v.get("title"), (v.get("decision") or {}).get("near_miss"))
                   for k, v in self.st["prs"].items() if v["status"] == "rejected"]
            rev = [(k, v.get("type"), v.get("title")) for k, v in self.st["prs"].items() if v["status"] == "in_review"]
            merged = len(self.st.get("merged", []))
        L = [f"Pool: {merged} merged PR(s); details in /workspace/INDEX.md after `pool-update`.",
             f"Under review ({len(rev)}): " + (", ".join(f"{k} ({t})" for k, t, _ in rev) or "none"),
             f"Rejected ({len(rej)}; threads in /public/prs/<id>/thread.md, index in /public/REJECTED.md):"]
        L += [f"  {k} {t}: {ti}" + (" [near miss]" if nm else "") for k, t, ti, nm in sorted(rej)[-60:]]
        return {"text": "\n".join(L)}

    def pr_show(self, a, pid):
        p = os.path.join(self.rd, "public", "prs", pid, "thread.md")
        if os.path.exists(p):
            return {"text": open(p).read()[-30000:]}
        return {"error": f"{pid} has no public thread (only decided PRs do)"}

    # ================================================================== review submissions
    def review_submit(self, a, req):
        tid = req.get("task", "")
        payload = req.get("payload") or {}
        with self.lock:
            t = self.st["tasks"].get(tid)
            if not t or t["agent"] != a or t["status"] != "running":
                return {"error": "no running review task for this session"}
            if t.get("revision_pending"):
                return {"error": "your revision is still being checked by the gate; its result will be given to the "
                                 f"command that submitted it (if that command was interrupted: `pr wait "
                                 f"{t['revision_pending']['rid']}`). Do not submit again before that."}
            pr = self.st["prs"][t["pr"]]
            step = self.next_step(t)
            if step is None:
                return {"error": "this task is complete; end your turn"}
            errs = self.validate(t, step, payload)
            if errs:
                return {"error": "Not accepted. Fix these and submit again:\n- " + "\n- ".join(errs)}
            if step == "rebuttal" and payload.get("revised"):
                src = os.path.join(self.adir(a, "side_ws", f"{t['pr']}-author"), "Pool", t["pr"])
                if os.path.islink(src) or not os.path.isdir(src):
                    return {"error": f"/workspace/Pool/{t['pr']} is missing or a symbolic link"}
                n = self.new_attempt(pr, src, "revision", tid)
                t["revision_pending"] = {"payload": payload, "attempt": n, "rid": req.get("id")}
                self.pending[req.get("id")] = (a, "io_side")
                self.save()
                self.jobs.put({"op": "gate", "pid": t["pr"], "attempt": n, "purpose": "revision", "tid": tid,
                               "tries": 0})
                return None
            self.record_submission(t, step, payload)
        return {"text": self.ack_text(t, step)}

    def ack_text(self, t, step):
        if step == "step1":
            return "Step 1 recorded. End your turn now; the PR description will be shown to you next."
        return "Recorded. End your turn now."

    def own_issues(self, pr, letter):
        return [i for i, it in pr.get("issues", {}).items() if issue_letter(i) == letter and not it.get("withdrawn")]

    def orphan_issues(self, pr):
        """Open issues whose reviewer is no longer on the panel (an earlier panel, or a dropped reviewer): any
        current reviewer must address them before accepting."""
        return [i for i in self.open_issue_ids(pr) if issue_letter(i) not in pr["active"]]

    def open_issue_ids(self, pr):
        return [i for i, it in pr.get("issues", {}).items() if not it.get("withdrawn")]

    def valid_evidence(self, pr, iid):
        it = pr["issues"][iid]
        er = it.get("evidence_result") or {}
        return bool(it.get("evidence")) and er.get("valid") and er.get("rev") == len(pr["revisions"])

    def evidence_file_ok(self, ws, ev):
        if not re.match(r"^Evidence/[A-Z][A-Za-z0-9_]*\.lean$", str(ev)):
            return "evidence must be a path like Evidence/Vacuous.lean (capitalised name)"
        p = os.path.join(ws, ev)
        if os.path.islink(p) or os.path.islink(os.path.join(ws, "Evidence")) or not os.path.isfile(p):
            return f"{ev} does not exist in /workspace (or is a symbolic link)"
        if not os.path.realpath(p).startswith(os.path.realpath(ws) + os.sep):
            return f"{ev} is outside /workspace"
        if os.path.getsize(p) > 200_000:
            return f"{ev} is too large"
        if not gate.parse_evidence_header(open(p, errors="replace").read()):
            return (f"{ev} needs a header line `-- evidence: same <decl> <target>`, `-- evidence: negation <decl> "
                    "<target>` or `-- evidence: other <decl>` (see 'Evidence' in /materials/GROUP_PROTOCOL.md)")
        return None

    def validate(self, t, step, p):
        pr = self.st["prs"][t["pr"]]
        e = []
        if not isinstance(p, dict):
            return ["the file must contain one JSON object"]
        ws = self.adir(t["agent"], "side_ws", f"{t['pr']}-{self.session_key(t)}")
        if "note_to_main" in p and len(str(p["note_to_main"])) > 1000:
            e.append("`note_to_main` is limited to 1000 characters")

        def check_issues(lst):
            out = []
            if not isinstance(lst, list):
                return ["`issues` must be a list"]
            for i, x in enumerate(lst):
                if not isinstance(x, dict) or any(not str(x.get(f, "")).strip()
                                                  for f in ("location", "problem", "severity")):
                    out.append(f"issue #{i + 1}: needs non-empty location, problem, severity")
                    continue
                if x["severity"] not in ("fatal", "major", "minor"):
                    out.append(f"issue #{i + 1}: severity must be fatal, major or minor")
                if x.get("evidence"):
                    why = self.evidence_file_ok(ws, x["evidence"])
                    if why:
                        out.append(f"issue #{i + 1}: {why}")
            return out

        def check_attacks(atts):
            if not isinstance(atts, list) or any(not isinstance(x, dict) or not str(x.get("result", "")).strip()
                                                 for x in atts):
                return ["`attacks` must be a list of {\"method\", \"target\", \"result\"} with a non-empty result"]
            return []
        if step in ("step1", "step2"):
            e += check_issues(p.get("issues", []))
            e += check_attacks(p.get("attacks", []))
            if step == "step2":
                if p.get("vote") not in ("accept", "reject"):
                    e.append("`vote` must be \"accept\" or \"reject\"")
                prior = t["submitted"].get("step1", {})
                n_iss = len(prior.get("issues") or []) + len(p.get("issues") or [])
                n_att = len(prior.get("attacks") or []) + len(p.get("attacks") or [])
                earlier = self.earlier_issue_ids(pr)
                er = p.get("earlier") or {}
                if earlier:
                    for i in earlier:
                        x = er.get(i) if isinstance(er, dict) else None
                        if not isinstance(x, dict) or not isinstance(x.get("holds"), bool) \
                                or not str(x.get("reason", "")).strip():
                            e.append(f"`earlier`: judge earlier issue {i}: {{\"holds\": true|false, \"reason\": ...}}")
                holds = [i for i in earlier if isinstance(er, dict) and isinstance(er.get(i), dict)
                         and er[i].get("holds") is True]
                if p.get("vote") == "reject" and n_iss == 0 and not holds:
                    e.append("a reject needs at least one concrete issue (location + problem), or an earlier issue "
                             "you judge to hold; \"I am not convinced\" is not an issue. If you found no defect, "
                             "vote accept.")
                if p.get("vote") == "accept" and n_att < 3:
                    e.append(f"an accept needs at least 3 recorded attacks (method, target, result); you have {n_att}")
                if p.get("vote") == "accept" and holds:
                    e.append(f"you judge earlier issue(s) {', '.join(holds)} to hold: then you cannot accept")
        elif step == "share":
            if p.get("vote") not in ("accept", "reject"):
                e.append("`vote` must be \"accept\" or \"reject\"")
            if not str(p.get("reason", "")).strip():
                e.append("`reason` is required")
            e += check_issues(p.get("new_issues", []))
            if p.get("vote") == "reject" and not p.get("new_issues"):
                e.append("a reject needs at least one concrete new issue in `new_issues`")
            if p.get("vote") == "accept" and p.get("new_issues"):
                e.append("you raised new issues: then vote reject (the PR goes to a discussion round)")
        elif step == "rebuttal":
            resp = p.get("responses")
            ids = self.open_issue_ids(pr)
            if not isinstance(resp, dict):
                e.append("`responses` must be an object {issue id: {action, text}}")
            else:
                for i in ids:
                    x = resp.get(i)
                    if not isinstance(x, dict) or x.get("action") not in ("fixed", "dispute", "concede") \
                            or not str(x.get("text", "")).strip():
                        e.append(f"{i}: needs {{\"action\": \"fixed\"|\"dispute\"|\"concede\", \"text\": ...}}")
                    elif x.get("evidence"):
                        why = self.evidence_file_ok(ws, x["evidence"])
                        if why:
                            e.append(f"{i}: {why}")
                if any(x.get("action") == "fixed" for x in resp.values() if isinstance(x, dict)) and not p.get("revised"):
                    e.append("you marked an issue `fixed` but `revised` is not true: revise /workspace/Pool/"
                             f"{t['pr']}/ and set \"revised\": true")
        elif step == "reply":
            st = p.get("statuses")
            ids = self.open_issue_ids(pr)
            if not isinstance(st, dict):
                e.append("`statuses` must be an object {issue id: {status, reason}}")
            else:
                for i in ids:
                    x = st.get(i)
                    if not isinstance(x, dict) or x.get("status") not in ("resolved", "unresolved") \
                            or not str(x.get("reason", "")).strip():
                        e.append(f"{i}: needs {{\"status\": \"resolved\"|\"unresolved\", \"reason\": ...}}")
            e += check_issues(p.get("new_issues", []))
            for x in p.get("new_issues", []) or []:
                if isinstance(x, dict) and not x.get("evidence") and x.get("severity") in ("fatal", "major") \
                        and len(str(x.get("problem", ""))) < 80:
                    e.append("a new fatal/major issue in a reply needs evidence or a precise problem statement "
                             "(at least 80 characters)")
        elif step == "vote":
            if p.get("vote") not in ("accept", "reject"):
                e.append("`vote` must be \"accept\" or \"reject\"")
            if not str(p.get("reason", "")).strip():
                e.append("`reason` is required")
            mine = self.own_issues(pr, t["letter"])
            orphans = self.orphan_issues(pr)
            if p.get("vote") == "accept":
                res = p.get("resolutions") or {}
                wd = p.get("withdraw") or {}
                if not isinstance(res, dict) or not isinstance(wd, dict):
                    e.append("`resolutions` and `withdraw` must be objects {issue id: text}")
                    return e
                for i in mine + orphans:
                    if i not in res and i not in wd:
                        who = "your issue" if i in mine else "an issue of an earlier or dropped reviewer"
                        e.append(f"{i} ({who}): to accept, say how it was resolved in `resolutions` (or withdraw it in "
                                 "`withdraw` with a reason)")
                    if self.valid_evidence(pr, i) and i not in wd:
                        e.append(f"{i}: its evidence is VALID on the current revision; you cannot accept unless you "
                                 "withdraw the issue (`withdraw`: why the evidence does not show a defect)")
                for i in wd:
                    if i not in mine and i not in orphans:
                        e.append(f"{i}: you can withdraw only your own issues or those of earlier/dropped reviewers")
            else:
                un = p.get("unresolved") or []
                if not un or not all(x in pr.get("issues", {}) and not pr["issues"][x].get("withdrawn") for x in un):
                    e.append("a reject must list open (not withdrawn) issue ids in `unresolved`")
        return e

    def record_submission(self, t, step, payload):
        """Under the lock. Store the submission; register issues; queue evidence checks."""
        pr = self.st["prs"][t["pr"]]
        t["submitted"][step] = payload
        new = []
        ws = self.adir(t["agent"], "side_ws", f"{t['pr']}-{self.session_key(t)}")
        if step in ("step1", "step2"):
            new = payload.get("issues") or []
            rv = pr.setdefault("reviews", {}).setdefault(t["letter"], {})
            rv[step] = payload
            if step == "step2":
                rv["provisional"] = payload.get("vote")
        elif step == "share":
            pr.setdefault("share_votes", {})[t["letter"]] = payload
            new = payload.get("new_issues") or []
        elif step == "reply":
            pr.setdefault("replies", {}).setdefault(str(t["round"]), {})[t["letter"]] = payload
            new = payload.get("new_issues") or []
        elif step == "rebuttal":
            pr.setdefault("rebuttals", {})[str(t["round"])] = payload
            for iid, x in (payload.get("responses") or {}).items():
                if isinstance(x, dict) and x.get("evidence"):
                    key = f"{t['round']}:{iid}"
                    store = os.path.join(self.rd, "prs", t["pr"], "evidence", f"author-r{t['round']}-{iid}.lean")
                    os.makedirs(os.path.dirname(store), exist_ok=True)
                    shutil.copyfile(os.path.join(ws, x["evidence"]), store, follow_symlinks=False)
                    pr.setdefault("author_evidence", {})[key] = {"file": x["evidence"], "path": store,
                                                                "text": open(store, errors="replace").read()[:8000]}
                    self.jobs.put({"op": "evidence", "pid": t["pr"], "key": key, "who": "author", "tries": 0})
        elif step == "vote":
            pr.setdefault("votes", {})[t["letter"]] = payload
            for i, why in (payload.get("withdraw") or {}).items():
                if i in pr.get("issues", {}):
                    pr["issues"][i]["withdrawn"] = f"by reviewer {t['letter']}: {str(why)[:1000]}"
        for x in new:
            n = 1 + max([int(ISSUE_RX.match(i).group(2)) for i in pr.get("issues", {})
                         if issue_letter(i) == t["letter"]] or [0])
            iid = f"{t['letter']}{n}"
            it = {"round": t["round"], "panel": pr["panel"]["n"], "severity": x["severity"],
                  "location": str(x["location"])[:500], "problem": str(x["problem"])[:6000], "evidence": x.get("evidence")}
            pr.setdefault("issues", {})[iid] = it
            if x.get("evidence"):
                store = os.path.join(self.rd, "prs", t["pr"], "evidence", f"{iid}.lean")
                os.makedirs(os.path.dirname(store), exist_ok=True)
                shutil.copyfile(os.path.join(ws, x["evidence"]), store, follow_symlinks=False)
                self.jobs.put({"op": "evidence", "pid": t["pr"], "key": iid, "who": "reviewer", "tries": 0})
        self.save()

    # ================================================================== jobs: gate, evidence, merge
    def job_loop(self):
        while not self.stop_ev.is_set():
            try:
                job = self.jobs.get(timeout=5)
            except queue.Empty:
                continue
            try:
                {"gate": self.do_gate, "evidence": self.do_evidence, "merge": self.do_merge}[job["op"]](job)
            except Exception as e:
                self.L(f"job {job} error: {e!r}\n{traceback.format_exc()[-2000:]}")
                try:
                    self.job_failed(job, e)
                except Exception as e2:
                    self.L(f"job failure handling error: {e2!r}")
            self.last_activity = time.time()

    # ================================================================== the check queue
    class KeyQueue(queue.Queue):
        """a check queue that hands out the job with the smallest key, first in first out among
        equal keys (key evaluated when a check thread takes a job, so a claim accepted meanwhile moves ahead)."""
        def __init__(self, key):
            self.key = key
            queue.Queue.__init__(self)

        def _get(self):
            best = min(range(len(self.queue)), key=lambda i: (self.key(self.queue[i]), i))
            job = self.queue[best]
            del self.queue[best]
            return job

    def check_priority(self, job):
        """claims the reviewers already accepted (status merging) are checked first."""
        pr = self.st["prs"].get(job.get("pid") or "") or {}
        return 0 if pr.get("status") == "merging" else 1

    def check_slot(self):
        """the index of the check thread running this job (thread check<i>); a solver self-test
        container runs on that slot's own cores (cpulayout.py)."""
        n = threading.current_thread().name
        return int(n[5:]) if n.startswith("check") and n[5:].isdigit() else 0

    def check_wait(self, pr):
        """may a claim PR merge? "ok" (not a claim, or the check of its
        current version passed), "wait" (the check is queued or running) or "failed"."""
        if pr.get("type") != "claim" or not CFG.get("check_claims", True) or not pr.get("revisions"):
            return "ok"
        ck = pr.get("check") or {}
        if ck.get("rev") != pr["revisions"][-1]["r"] or ck.get("status") == "pending":
            return "wait"
        if ck.get("kind") == "challenge":   # maxcut: a win (do_merge then checks it was against the champion)
            return "ok" if ck.get("decision") == "win" else "failed"
        return "ok" if ck.get("ok") else "failed"

    def queue_check(self, pr, rep, out_dir):
        """a claim version passed the gate: queue its check on the check queue, which has threads of its own
        (config check_slots), so a long verification or self-test never holds a gate thread. Lean tracks: the claim is
        exported now from the gate workspace (a later version cannot remove it) and graded later by the verifier.
        Solver track: the candidate's files are copied now and its public self-test runs later; the review runs
        meanwhile. Returns "defer_panel" if the first review must wait for
        the check (no track does now), else None."""
        if rep.get("type") != "claim" or not CFG.get("check_claims", True):
            return None
        if self.ts_on:   # maxcut: a challenge against the champion instead of the public self-test
            return self.ch_queue(pr, rep, out_dir)
        pid = pr["id"]
        rev = pr["revisions"][-1]["r"]
        ck = {"rev": rev, "status": "pending", "t": now(), "dir": out_dir}
        cached = (self.st.get("draft_cache") or {}).get(rep.get("hash") or "")
        if CFG["task"]["track"] == "solver":
            ws = os.path.join(out_dir, "check_ws")
            shutil.rmtree(ws, ignore_errors=True)
            shutil.copytree(os.path.join(rep["ws"], "Pool", pid), os.path.join(ws, "Pool", pid), symlinks=True)
            ck.update(kind="selftest", ws=ws)
            if cached and cached.get("selftest"):   # selftest-check already tested exactly this content
                ck["cached"] = cached["selftest"]
                ck["cached_from"] = cached["id"]
        else:
            ck.update(kind="verifier", exports=gate.export_claims(rep["ws"], rep.get("claims") or [],
                                                               os.path.join(out_dir, "official")))
            if cached and cached.get("verifier"):   # official-check already graded exactly this content
                ck["cached"] = cached["verifier"]
                ck["cached_from"] = cached["id"]
        with self.lock:
            old = pr.get("check") or {}
            if old.get("status") == "pending" and old.get("container"):   # stop the outdated self-test
                subprocess.Popen(["docker", "stop", "-t", "5", old["container"]], stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL)
                self.L(f"check {pid} version {old.get('rev')}: its running self-test {old['container']} is stopped; "
                       f"version {rev} replaces it")
            pr["check"] = ck
            pr.setdefault("checks", []).append({"rev": rev, "t": ck["t"], "status": "pending"})
            defer = False   # solver reviews run alongside the self-test
            pr["panel_deferred"] = defer
            self.save()
        self.cjobs.put({"op": "check", "pid": pid, "rev": rev, "tries": 0})
        return "defer_panel" if defer else None

    def requeue_pending_checks(self):
        with self.lock:   # maxcut: pending challenges resume through testsched (ts_reconcile, champion_init)
            todo = [(k, p["check"]["rev"]) for k, p in self.st["prs"].items()
                    if (p.get("check") or {}).get("status") == "pending" and p["check"].get("kind") != "challenge"]
        for pid, rev in todo:
            self.cjobs.put({"op": "check", "pid": pid, "rev": rev, "tries": 0})
        with self.lock:                     # draft checks (official-check) interrupted by the restart run again
            back = []
            for a, d in (self.st.get("drafts") or {}).items():
                if d.get("status") in ("queued", "running") and not d.get("cancel"):
                    d["status"] = "queued"
                    back.append((a, d["id"]))
            self.save()
        for a, did in back:
            self.djobs.put({"op": "draft", "agent": a, "id": did, "tries": 0})

    def check_loop(self, claims_only=False):
        """a check thread. claims_only: submitted claims only (so drafts never hold up a claim); otherwise
        submitted claims first, then draft checks (official-check)."""
        while not self.stop_ev.is_set():
            try:
                job = self.cjobs.get(timeout=5) if claims_only else self.cjobs.get_nowait()
            except queue.Empty:
                if claims_only:
                    continue
                try:
                    job = self.djobs.get(timeout=5)
                except queue.Empty:
                    continue
            try:
                if job.get("op") == "draft":
                    self.do_draft(job)
                else:
                    self.do_check(job)
            except Exception as e:
                self.L(f"check {job} error: {e!r}\n{traceback.format_exc()[-2000:]}")
                q = self.djobs if job.get("op") == "draft" else self.cjobs
                if job.get("tries", 0) < CFG["gate"]["harness_retries"]:
                    self.later(300 * (job.get("tries", 0) + 1), q.put, dict(job, tries=job.get("tries", 0) + 1))
                elif job.get("op") == "draft":
                    self.draft_done(job["agent"], job["id"], "error", "The official check of your draft could not run "
                                    "because of a harness problem (not a verdict on your draft); try again later.")
                else:
                    self.flag("check failed for a harness reason", pr=job.get("pid"), why=str(e)[:500])
            self.last_activity = time.time()

    def do_check(self, job):
        pid = job["pid"]
        pr = self.st["prs"][pid]
        ck = pr.get("check") or {}
        if ck.get("rev") != job["rev"] or ck.get("status") != "pending" or ck.get("kind") == "challenge":
            return                                   # superseded by a later version, or already done (r2: testsched)
        if pr["status"] in ("withdrawn", "rejected", "conflict", "gate_failed", "merged"):
            with self.lock:
                ck["status"] = "skipped"             # final_submission.py grades it if it is a candidate
                self.save()
            return
        kind = ck["kind"]
        name = f"{TAG}-r{self.run}-{'selftest-s' + str(self.check_slot()) if kind == 'selftest' else 'verify'}-{pid.lower()}-{uuid.uuid4().hex[:6]}"
        if kind == "selftest" and ck.get("cached"):   # selftest-check already tested exactly this content
            res = ck["cached"]
            harness, ok, result = False, res.get("status") == "ok", res
            text = res.get("text", "") + f"\n(Self-test {ck.get('cached_from')} of exactly this content.)"
        elif kind == "selftest":
            import solver_gate
            with self.lock:
                ck["container"] = name   # a later version of the claim stops it (queue_check)
            res = solver_gate.selftest(ck["ws"], pid, name)
            harness, ok, text = res.get("status") == "harness_error", res.get("status") == "ok", solver_gate.render_selftest(res)
            result = {k: v for k, v in res.items() if k != "out"}
        elif ck.get("cached"):   # official-check already graded exactly this content
            res = ck["cached"]
            harness, ok, result = False, res["ok"], res
            text = res["text"] + f"\n(Verdict of the official check {ck.get('cached_from')} of exactly this content.)"
        else:
            res = gate.grade_exports(ck.get("exports") or [], name)
            harness, ok, text, result = res["harness_error"], res["ok"], res["text"], res
        if (pr.get("check") or {}).get("rev") != job["rev"]:   # a later version replaced this one
            self.L(f"check {pid} version {job['rev']}: superseded by a later version; its result is dropped")
            return
        if harness:
            raise RuntimeError(f"the check container failed: {text[:300]}")
        with self.lock:
            if (pr.get("check") or {}).get("rev") != job["rev"]:
                return
            ck.update(status="ok" if ok else "failed", ok=ok, text=text, result=result, t_done=now())
            for h in pr.get("checks", []):
                if h["rev"] == job["rev"] and h["status"] == "pending":
                    h.update(status=ck["status"], t_done=ck["t_done"])
            self.save()
        write_text(os.path.join(ck["dir"], "check.txt"), text)
        self.event("check", pr=pid, rev=job["rev"], check_kind=kind, ok=ok)
        self.L(f"check {pid} version {job['rev']} ({kind}): {'ok' if ok else 'FAILED'}")
        what = "public self-test" if kind == "selftest" else "official verification"
        if ok:
            self.send(pr["author"], f"Your PR {pid} (version {job['rev']}): the {what} has finished.\n\n{text}", "gate")
            with self.lock:
                start = bool(pr.get("panel_deferred")) and pr["status"] == "gating"
                pr["panel_deferred"] = False
                self.save()
            if start:
                self.flowq.put(("panel", pid, "first"))
            if pr["status"] == "merging":
                self.jobs.put({"op": "merge", "pid": pid, "tries": 0})
            return
        self.check_failed(pr, job["rev"], what, text)

    def draft_check_req(self, a, req):
        """official-check (Lean tasks): queue, show or cancel the agent's one draft check."""
        solver = CFG["task"]["track"] == "solver"
        cmd = "selftest-check" if solver else "official-check"
        if self.ts_on:   # maxcut: no draft self-tests
            return {"text": "selftest-check is not used in this run. Test a draft yourself with `lab run <PR id or "
                            "/workspace/dir> ...` (see `lab --help`); a submitted claim is tested by a challenge "
                            "against the champion (see /materials/BRIEF.md)."}
        if not CFG.get("draft_checks"):
            return {"error": f"{cmd} is not available in this run"}
        act = req.get("action")
        kill = None
        with self.lock:
            drafts = self.st.setdefault("drafts", {})
            cur = drafts.get(a)
            if act == "status":
                if not cur:
                    return {"text": "You have no draft check."}
                return {"text": f"Draft check {cur['id']} of {cur['pr']}: {cur['status']} (queued at {cur['t']})."}
            if act == "cancel":
                if not cur or cur["status"] not in ("queued", "running"):
                    return {"text": "You have no queued or running draft check."}
                cur["cancel"] = True
                if cur["status"] == "queued":
                    cur["status"] = "canceled"
                kill = cur.get("container_prefix")
                self.save()
            elif act == "queue":
                pid = str(req.get("pr", ""))
                pr = self.st["prs"].get(pid)
                if not pr or pr["author"] != a:
                    return {"error": f"{pid} is not one of your PRs (allocate one with `pr new <slug>`)"}
                if cur and cur["status"] in ("queued", "running"):
                    return {"error": f"your draft check {cur['id']} of {cur['pr']} is still {cur['status']}: wait for "
                                     f"its result, or cancel it with `{cmd} --cancel`"}
            else:
                return {"error": f"usage: {cmd} <id> | --status | --cancel"}
        if act == "cancel":
            if kill:
                for i in range(8):
                    subprocess.run(["docker", "kill", f"{kill}-{i}"], capture_output=True)
            self.event("draft_check", agent=a, id=cur["id"], status="cancel")
            return {"text": f"Draft check {cur['id']} canceled."}
        src = self.own_pr_dir(a, pid)
        if src is None or not os.path.isdir(src):
            return {"error": f"/workspace/Pool/{pid}/ does not exist (or is a symbolic link)"}
        with self.lock:
            self.st["next_draft"] = self.st.get("next_draft", 0) + 1
            did = f"D{self.st['next_draft']:04d}"
            self.save()
        dst = os.path.join(self.rd, "drafts", did, "files")
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copytree(src, dst, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        if solver:   # the solver gate's content hash (every file of the candidate)
            import solver_gate
            h = solver_gate.content_hash(dst, pid)
        else:
            h = gate.content_hash(dst, pid)
        with self.lock:
            cached = (self.st.get("draft_cache") or {}).get(h)
            if cached:
                return {"text": f"This exact content was checked before ({cached['id']}); its result:\n\n{cached['text']}"}
            drafts = self.st.setdefault("drafts", {})
            drafts[a] = {"id": did, "pr": pid, "status": "queued", "t": now(), "files": dst, "hash": h}
            ahead = self.djobs.qsize()
            self.save()
        self.djobs.put({"op": "draft", "agent": a, "id": did, "tries": 0})
        self.event("draft_check", agent=a, pr=pid, id=did, status="queued")
        return {"text": f"{did}: a copy of your draft {pid} is queued for "
                        f"{'the fair public self-test' if solver else 'the official check'} ({ahead} other draft "
                        "check(s) ahead of it; submitted claims are checked first). The result arrives as a message."}

    def do_draft(self, job):
        a, did = job["agent"], job["id"]
        with self.lock:
            cur = (self.st.get("drafts") or {}).get(a) or {}
            if cur.get("id") != did or cur.get("status") not in ("queued", "running") or cur.get("cancel"):
                return
            cur.update(status="running", t_start=now())
            self.save()
        pid = cur["pr"]
        work = os.path.join(self.rd, "gate_work", f"draft-{did}-{uuid.uuid4().hex[:6]}")
        try:
            rep = gate.run(pid, cur["files"], self.pool, work, f"{TAG}-r{self.run}-draft-{did.lower()}", {},
                           prs=self.prs_info(), author=a)
            if rep.get("status") == "harness_error":
                raise RuntimeError("; ".join(rep.get("checker_errors") or [])[:300])
            text, verdict, stres = gate.render(rep), None, None
            if rep.get("status") == "passed" and rep.get("type") == "claim" and CFG["task"]["track"] == "solver":
                with self.lock:          # selftest-check, the fair public self-test of a draft
                    stop = bool(cur.get("cancel"))
                    cur["container_prefix"] = f"{TAG}-r{self.run}-selftest-s{self.check_slot()}-draft-{did.lower()}"
                    self.save()
                if stop:
                    return self.draft_done(a, did, "canceled", None)
                import solver_gate
                ws = os.path.join(self.rd, "drafts", did, "check_ws")
                shutil.rmtree(ws, ignore_errors=True)
                shutil.copytree(os.path.join(rep["ws"], "Pool", pid), os.path.join(ws, "Pool", pid), symlinks=True)
                res = solver_gate.selftest(ws, pid, cur["container_prefix"] + "-0")
                if res.get("status") == "harness_error" and not cur.get("cancel"):
                    raise RuntimeError("the self-test container failed")
                st_text = solver_gate.render_selftest(res)
                stres = dict({k: v for k, v in res.items() if k != "out"}, text=st_text)
                text += "\n\n" + st_text
            elif rep.get("status") == "passed" and rep.get("type") == "claim":
                with self.lock:
                    stop = bool(cur.get("cancel"))
                    cur["container_prefix"] = f"{TAG}-r{self.run}-verify-draft-{did.lower()}"
                    self.save()
                if stop:
                    return self.draft_done(a, did, "canceled", None)
                exports = gate.export_claims(rep["ws"], rep.get("claims") or [],
                                             os.path.join(self.rd, "drafts", did, "official"))
                verdict = gate.grade_exports(exports, cur["container_prefix"])
                if verdict["harness_error"] and not cur.get("cancel"):
                    raise RuntimeError("the verifier container failed")
                text += "\n\n" + verdict["text"]
            elif rep.get("status") == "passed":
                text += ("\n\n(This draft is not a claim, so only the gate's checks ran" +
                         ("" if CFG["task"]["track"] == "solver" else "; the official verifier grades claims") + ".)")
            else:
                text += ("\n\n(The draft did not pass the gate, so the " +
                         ("self-test" if CFG["task"]["track"] == "solver" else "official verifier") + " was not run.)")
        finally:
            shutil.rmtree(work, ignore_errors=True)
        with self.lock:
            canceled = bool(cur.get("cancel"))
            if not canceled:
                self.st.setdefault("draft_cache", {})[cur["hash"]] = {"id": did, "text": text, "verifier": verdict,
                                                                      "selftest": stres}
            self.save()
        self.draft_done(a, did, "canceled" if canceled else "done", None if canceled else text)

    def draft_done(self, a, did, status, text):
        with self.lock:
            cur = (self.st.get("drafts") or {}).get(a) or {}
            if cur.get("id") == did:
                cur.update(status=status, t_done=now())
            self.save()
        self.event("draft_check", agent=a, id=did, status=status)
        if text:
            cmd = "selftest-check" if CFG["task"]["track"] == "solver" else "official-check"
            self.send(a, f"{cmd} {did} of your draft {cur.get('pr')}:\n\n{text}", "gate")

    def check_failed(self, pr, rev, what, text, result="check_failed", reason=None):
        """a claim version failed its check. Before any review it goes back to its author like a gate failure;
        once in review, it can no longer be merged (as after a merge conflict) and a fixed version is a new PR with
        `revises:`. maxcut: a lost challenge (result "challenge_lost", reason "did not beat the champion ...").
        A PR that is already withdrawn, rejected, merged or in conflict keeps its status (r1 bug: a late check result
        turned a withdrawn PR into a conflict)."""
        pid = pr["id"]
        why = reason or f"did not pass the {what}"
        with self.lock:
            if pr["status"] in ("withdrawn", "rejected", "merged", "conflict"):
                self.L(f"check {pid} version {rev}: {why}; the PR is already {pr['status']}, which stays")
                return
            self.cancel_tasks(pid)
            pr["panel_deferred"] = False
            # maxcut (review m8): a challenge failure always closes the PR, also before its panel exists
            before_review = pr["status"] == "gating" and not pr.get("panels") and result == "check_failed"
            if before_review:
                pr["status"] = "gate_failed"
                for att in pr.get("attempts", []):
                    if att.get("status") == "passed":
                        att["check_failed"] = True
            else:
                pr["status"] = "conflict"
                pr["decision"] = dict(pr.get("decision") or {}, result=result, t=now(), reason=f"version {rev} {why}")
                self.st["agents"][pr["author"]]["stats"]["nonmerge"] += 1
            self.save()
        if before_review:
            self.send(pr["author"], f"Your PR {pid} {why}, so it goes back to you (it was not reviewed). Fix it and "
                                    f"submit it again with `pr submit {pid}`.\n\n{text}", "gate")
        else:
            self.publish(pid)
            self.send(pr["author"], f"Your PR {pid} (version {rev}) {why}, so it cannot be merged and its review has "
                                    f"ended. You may open a new PR with an improved version (`revises: {pid}` in its "
                                    f"PR.md).\n\n{text}", "decision")
            self.move_lessons(pid)
            if self.ts_on:
                self.final_on_pr_end(pid)

    def requeue(self, job, delay):
        job = dict(job, tries=job.get("tries", 0) + 1)
        self.later(delay, self.jobs.put, job)

    def job_failed(self, job, e):
        """A job crashed (a harness problem): retry a few times, then resolve the state without blaming the author."""
        if job.get("tries", 0) < CFG["gate"]["harness_retries"]:
            self.requeue(job, 120 * (job.get("tries", 0) + 1))
            return
        self.harness_failure(job, f"{type(e).__name__}: {e}")

    def harness_failure(self, job, why):
        pid = job["pid"]
        pr = self.st["prs"][pid]
        self.flag("harness failure", pr=pid, job=job.get("op"), purpose=job.get("purpose"), why=str(why)[:500])
        if job["op"] == "gate" and job["purpose"] == "submit":
            with self.lock:
                if pr["status"] == "gating":
                    pr["status"] = "gate_failed"
                    pr["attempts"][job["attempt"] - 1]["status"] = "harness_error"
                    self.save()
            self.send(pr["author"], f"Your PR {pid} could not be checked because of a harness problem (not a verdict "
                                    f"on your PR; it does not count against you). Submit it again with `pr submit "
                                    f"{pid}`.", "gate")
        elif job["op"] == "gate" and job["purpose"] == "revision":
            t = self.st["tasks"].get(job.get("tid")) or {}
            pend = t.get("revision_pending") or {}
            with self.lock:
                t.pop("revision_pending", None)
                self.save()
            self.respond_pending(pend.get("rid"), {"error": "a harness problem prevented checking your revision (not a "
                                                            "verdict on it); submit again"})
        elif job["op"] in ("merge",) or (job["op"] == "gate" and job["purpose"] == "merge"):
            self.later(1800, self.jobs.put, dict(job, tries=0))
        elif job["op"] == "evidence":
            self.store_evidence(job, {"harness_error": True, "rev": len(pr["revisions"]), "output": str(why)[:500]})

    def hashes_for(self, purpose):
        if purpose in ("merge", "revival"):
            return {}
        with self.lock:
            return dict(self.st["hashes"])

    def prs_info(self):
        with self.lock:
            return {k: {"author": v["author"], "status": v["status"], "failure_class": v.get("failure_class"),
                        "near_miss": (v.get("decision") or {}).get("near_miss"),
                        "revises": (v.get("header") or {}).get("revises")} for k, v in self.st["prs"].items()}

    def do_gate(self, job):
        pid, purpose, n = job["pid"], job["purpose"], job.get("attempt")
        pr = self.st["prs"][pid]
        if purpose == "merge" and not self.merge_turn(pid):   # re-gate only at the head of the merge queue
            self.later(CFG["merge_wait_s"], self.jobs.put, {"op": "merge", "pid": pid, "tries": 0})
            return
        if purpose in ("merge", "revival"):
            files = pr["revisions"][-1]["files"]
            out_dir = os.path.join(self.rd, "prs", pid, f"regate-{purpose}-{uuid.uuid4().hex[:6]}")
        else:
            files = pr["attempts"][n - 1]["files"]
            out_dir = os.path.dirname(files)
        os.makedirs(out_dir, exist_ok=True)
        work = os.path.join(self.rd, "gate_work", f"{pid}-{purpose}-{uuid.uuid4().hex[:6]}")
        rep = gate.run(pid, files, self.pool, work, f"{TAG}-r{self.run}-gate-{pid.lower()}", self.hashes_for(purpose),
                       prs=self.prs_info(), author=pr["author"])
        # The gate's containers have exited and rep["ws"] is not yet published as gate_ws, so nothing reads it now.
        cleanup = prune_lake_setup_cache(rep.get("ws") or os.path.join(work, "ws"))
        if cleanup["errors"]:
            self.L(f"cache cleanup warning: {cleanup['errors'][0]}")
        txt = gate.render(rep)
        write_text(os.path.join(out_dir, "gate.txt"), txt)
        write_json(os.path.join(out_dir, "gate.json"), {x: y for x, y in rep.items() if x not in ("build_tail",)})
        self.event("gate", pr=pid, attempt=n, purpose=purpose, status=rep["status"], wall_s=rep.get("wall_s"),
                   gate_version=rep.get("gate_version"))
        self.L(f"gate {pid} ({purpose}, attempt {n}): {rep['status']}")
        if rep["status"] == "harness_error":
            shutil.rmtree(work, ignore_errors=True)
            if job.get("tries", 0) < CFG["gate"]["harness_retries"]:
                self.requeue(job, 120 * (job.get("tries", 0) + 1))
            else:
                self.harness_failure(job, "; ".join(rep.get("checker_errors") or [])[:500])
            return
        passed = rep["status"] == "passed"
        if not passed:
            shutil.rmtree(work, ignore_errors=True)
        with self.lock:
            if purpose in ("submit", "revision"):
                att = pr["attempts"][n - 1]
                att.update(status=rep["status"], hash=rep.get("hash"), report=os.path.join(out_dir, "gate.txt"),
                           failure_class=rep.get("failure_class"), gate_version=rep.get("gate_version"))
                if rep.get("hash") and rep["status"] in ("passed", "failed"):
                    self.st["hashes"].setdefault(rep["hash"], f"{pid}/a{n}")
            self.save()
        getattr(self, f"gate_{purpose}")(job, pr, rep, txt, out_dir)

    def install_revision(self, pr, rep, files, report):
        """Under the lock: a gate-passed version becomes the PR's current revision."""
        inv_p = os.path.join(os.path.dirname(report), "inventory.json")
        write_json(inv_p, rep.get("inventory") or [])
        old_ws = pr.get("gate_ws")
        pr["revisions"].append({"r": len(pr["revisions"]) + 1, "t": now(), "files": files, "report": report,
                                "hash": rep.get("hash"), "head": rep.get("head"), "inventory": inv_p,
                                "gate_version": rep.get("gate_version")})
        pr["gate_ws"], pr["gate_head"] = rep["ws"], rep["head"]
        pr["type"] = rep.get("type")
        pr["title"] = (rep.get("header") or {}).get("title", pr.get("title"))
        pr["header"] = rep.get("header")
        pr["claims"] = rep.get("claims")
        p = os.path.join(files, "PR.md")
        pr["description"] = open(p, errors="replace").read() if os.path.exists(p) else ""
        if old_ws and old_ws != rep["ws"]:
            self.later(1800, shutil.rmtree, os.path.dirname(old_ws), True)

    def gate_submit(self, job, pr, rep, txt, out_dir):
        pid = pr["id"]
        if pr["status"] != "gating":
            self.L(f"gate {pid}: result ignored, the PR is now {pr['status']}")
            if rep.get("ws"):
                shutil.rmtree(os.path.dirname(rep["ws"]), ignore_errors=True)
            return
        if rep["status"] == "passed":
            with self.lock:
                self.install_revision(pr, rep, pr["attempts"][job["attempt"] - 1]["files"], os.path.join(out_dir, "gate.txt"))
                pr["failure_class"] = None
                tags = [x.lower() for x in (rep.get("header") or {}).get("tags") or []]
                self.st["tags_recent"] = (self.st["tags_recent"] + [tags[0] if tags else ""])[-50:]
                self.st["herding"]["submits"] += 1
                if reviewers_needed() == 0:
                    pr["status"] = "merging"
                    pr["decision"] = {"result": "accepted", "reason": "passed the gate (no reviewers in this mode)",
                                      "t": now()}
                self.save()
            check = self.queue_check(pr, rep, out_dir)    # verifier / public self-test of a claim
            if reviewers_needed() == 0:
                self.send(pr["author"], f"Your PR {pid} passed the gate and is being merged.\n\n{txt}", "gate")
                self.jobs.put({"op": "merge", "pid": pid, "tries": 0})
                return
            if check == "defer_panel":
                self.send(pr["author"], f"Your PR {pid} passed the gate (build). Its public self-test runs next; the "
                                        f"review by {R['reviewers']} peers starts when it is done.\n\n{txt}", "gate")
            else:
                self.send(pr["author"], f"Your PR {pid} passed the gate and goes to {R['reviewers']} peer reviewers.\n\n"
                                        f"{txt}", "gate")
                self.flowq.put(("panel", pid, "first"))
            self.check_herding()
        else:
            with self.lock:
                pr["status"] = "gate_failed"
                pr["failure_class"] = rep.get("failure_class")
                a = pr["author"]
                self.st["agents"][a]["stats"]["gate_failed"] += 1
                self.st["agents"][a]["stats"]["nonmerge"] += 1
                self.save()
            self.send(pr["author"], f"Your PR {pid} did NOT pass the gate (it was not reviewed). Fix it in "
                                    f"/workspace/Pool/{pid}/ and `pr submit {pid}` again.\n\n{txt}", "gate")
            self.after_nonmerge(pr["author"])

    def gate_revision(self, job, pr, rep, txt, out_dir):
        t = self.st["tasks"].get(job.get("tid")) or {}
        pend = t.get("revision_pending") or {}
        if pend.get("attempt") != job["attempt"]:
            self.L(f"gate {pr['id']} revision attempt {job['attempt']}: stale result ignored")
            if rep.get("ws"):
                shutil.rmtree(os.path.dirname(rep["ws"]), ignore_errors=True)
            return
        if pr["status"] != "in_review":
            if rep.get("ws"):
                shutil.rmtree(os.path.dirname(rep["ws"]), ignore_errors=True)
            with self.lock:
                t.pop("revision_pending", None)
                self.save()
            self.respond_pending(pend.get("rid"), {"error": f"{pr['id']} is no longer under review ({pr['status']}); "
                                                            "nothing was recorded. End your turn."})
            return
        if rep["status"] == "passed":
            with self.lock:
                self.install_revision(pr, rep, pr["attempts"][job["attempt"] - 1]["files"], os.path.join(out_dir, "gate.txt"))
                self.record_submission(t, "rebuttal", pend["payload"])
                t.pop("revision_pending", None)
                self.save()
            self.queue_check(pr, rep, out_dir)    # the revised claim is checked again
            for iid, it in pr.get("issues", {}).items():
                if it.get("evidence") and not it.get("withdrawn"):
                    self.jobs.put({"op": "evidence", "pid": pr["id"], "key": iid, "who": "reviewer", "tries": 0})
            for key in (pr.get("author_evidence") or {}):
                self.jobs.put({"op": "evidence", "pid": pr["id"], "key": key, "who": "author", "tries": 0})
            self.respond_pending(pend.get("rid"), {"text": "Revision accepted by the gate and your answers are "
                                                           "recorded. End your turn now.\n\n" + txt})
        else:
            if rep.get("ws"):
                shutil.rmtree(os.path.dirname(rep["ws"]), ignore_errors=True)
            with self.lock:
                t.pop("revision_pending", None)
                self.save()
            self.respond_pending(pend.get("rid"), {"error": "Your revision did not pass the gate, so nothing was "
                                                            "recorded. Fix it and submit again.\n\n" + txt})

    def gate_merge(self, job, pr, rep, txt, out_dir):
        pid = pr["id"]
        if pr["status"] != "merging":
            return
        if rep["status"] == "passed":
            with self.lock:
                old = pr.get("gate_ws")
                pr["gate_ws"], pr["gate_head"] = rep["ws"], rep["head"]
                pr["inventory_merge"] = os.path.join(out_dir, "inventory.json")
                write_json(pr["inventory_merge"], rep.get("inventory") or [])
                self.save()
            if old and old != rep["ws"]:
                self.later(600, shutil.rmtree, os.path.dirname(old), True)
            self.jobs.put({"op": "merge", "pid": pid, "tries": 0})
        else:
            self.conflict(pid, "accepted by the reviewers, but no longer passes the gate on the current pool (a later "
                               "merge conflicts with it)", txt)

    def gate_revival(self, job, pr, rep, txt, out_dir):
        if pr["status"] != "rejected" or not pr.get("revival_pending"):
            if rep.get("ws"):
                shutil.rmtree(os.path.dirname(rep["ws"]), ignore_errors=True)
            return
        if rep["status"] == "passed":
            with self.lock:
                old = pr.get("gate_ws")
                pr["gate_ws"], pr["gate_head"] = rep["ws"], rep["head"]
                self.save()
            if old and old != rep["ws"]:
                self.later(600, shutil.rmtree, os.path.dirname(old), True)
            self.flowq.put(("panel", pr["id"], "revival"))
        else:
            with self.lock:
                pr["revival_pending"] = False
                self.save()
            self.L(f"revival of {pr['id']} skipped: it no longer passes the gate")

    def conflict(self, pid, reason, txt=""):
        pr = self.st["prs"][pid]
        with self.lock:
            if pr["status"] in ("withdrawn", "rejected", "merged", "conflict"):   # maxcut (r1 bug class)
                self.L(f"conflict of {pid} ignored: it is already {pr['status']}")
                return
            pr["status"] = "conflict"
            pr["decision"] = dict(pr.get("decision") or {}, result="conflict", t=now(), reason=reason)
            self.st["agents"][pr["author"]]["stats"]["nonmerge"] += 1
            self.save()
        self.ts_pr_closed(pid, "cancelled", f"conflict: {reason}"[:300])   # maxcut
        self.publish(pid)
        self.send(pr["author"], f"Your PR {pid} was accepted by its reviewers but could not be merged: {reason}. Start "
                                f"a new PR with `revises: {pid}`.\n\n{txt}", "decision")
        self.move_lessons(pid)

    def store_evidence(self, job, res):
        pr = self.st["prs"][job["pid"]]
        with self.lock:
            if job["who"] == "reviewer":
                it = pr["issues"].get(job["key"])
                if it:
                    it["evidence_result"] = res
            else:
                ae = (pr.get("author_evidence") or {}).get(job["key"])
                if ae:
                    ae["result"] = res
            self.save()
        self.kick(job["pid"])

    def do_evidence(self, job):
        pid, key = job["pid"], job["key"]
        pr = self.st["prs"][pid]
        if pr["status"] != "in_review" or not pr.get("gate_ws"):
            return
        rev = len(pr["revisions"])
        if job["who"] == "reviewer":
            if key not in pr["issues"] or pr["issues"][key].get("withdrawn"):
                return
            text, label = self.evidence_text(pid, key), key
        else:
            ae = (pr.get("author_evidence") or {}).get(key)
            if not ae:
                return
            text, label = open(ae["path"], errors="replace").read(), "Au" + re.sub(r"[^A-Za-z0-9]", "", key)
        work = os.path.join(self.rd, "gate_work", f"ev-{pid}-{label}-{uuid.uuid4().hex[:6]}")
        with self.pool.lock:
            merged, status = set(self.pool.merged_ids()), self.pool.status_map()
        res = gate.check_evidence(pr["gate_ws"], pid, label, text, work, f"{TAG}-r{self.run}-ev-{pid.lower()}",
                                  merged, status)
        shutil.rmtree(work, ignore_errors=True)
        if res.get("harness_error") and job.get("tries", 0) < CFG["gate"]["harness_retries"]:
            self.requeue(job, 120)
            return
        if len(pr["revisions"]) != rev:          # a new revision was installed meanwhile: check again
            self.jobs.put(dict(job, tries=0))
            return
        res["rev"] = rev
        self.event("evidence", pr=pid, key=key, who=job["who"], valid=res.get("valid"), compiles=res.get("compiles"))
        self.store_evidence(job, res)

    def merge_turn(self, pid):
        """accepted PRs merge in the order of their decisions (first in, first out). Before, any accepted PR
        merged as soon as its gate result matched the pool head, so a PR whose re-gate is slow could be starved: every
        other merge moved the head and voided its re-gate (one PR of an earlier run re-gated about ten times over 3.5
        hours). If the head of the queue has waited longer than config "merge_fifo_hold_s", the order is relaxed and a
        flag is raised, so a stuck PR cannot hold up the queue."""
        flag = None
        with self.lock:
            q = sorted(((p.get("decision") or {}).get("t") or "", k) for k, p in self.st["prs"].items()
                       if p["status"] == "merging" and self.check_wait(p) == "ok")   # ready ones only
            if not q or q[0][1] == pid or self.st["prs"][pid]["status"] != "merging":
                return True
            head = self.st.setdefault("merge_head", {})
            if head.get("pid") != q[0][1]:
                head.update(pid=q[0][1], t=time.time(), flagged=False)
                self.save()
            relaxed = time.time() - head["t"] > CFG["merge_fifo_hold_s"]
            if relaxed and not head.get("flagged"):
                head["flagged"] = True
                self.save()
                flag = q[0][1]
        if flag:
            self.flag("merge queue: the head of the queue has waited too long; merging out of order", pr=flag)
        return relaxed

    def do_merge(self, job):
        pid = job["pid"]
        with self.merge_lock:
            pr = self.st["prs"][pid]
            if pr["status"] != "merging":
                return
            ck_wait = self.check_wait(pr)          # a claim merges only after its check passed
            if ck_wait == "wait":
                self.later(CFG["merge_wait_s"], self.jobs.put, {"op": "merge", "pid": pid, "tries": 0})
                return
            if ck_wait == "failed":   # maxcut: close it (idempotent) instead of leaving it merging
                ck = pr.get("check") or {}
                if ck.get("kind") == "challenge":
                    self.check_failed(pr, ck.get("rev"), "challenge", ck.get("text") or "", result="challenge_lost",
                                      reason=self.ch_fail_reason(ck))
                else:
                    self.check_failed(pr, ck.get("rev"), "check", ck.get("text") or "")
                return
            if not self.merge_turn(pid):           # first in, first out
                self.later(CFG["merge_wait_s"], self.jobs.put, {"op": "merge", "pid": pid, "tries": 0})
                return
            if self.ts_on and pr.get("type") == "claim" and not self.challenge_gate(pr):
                return                              # maxcut: only a win against the current champion merges
            if pr.get("gate_head") != self.pool.head():
                self.jobs.put({"op": "gate", "pid": pid, "purpose": "merge", "tries": 0})
                return
            inv_p = pr.get("inventory_merge") or pr["revisions"][-1]["inventory"]
            meta = {"type": pr.get("type"), "title": pr.get("title"), "tags": (pr.get("header") or {}).get("tags", []),
                    "claims": pr.get("claims") or [], "author": pr["author"],
                    "reviewers": dict(pr.get("reviewers", {}))}
            if CFG["task"]["track"] == "solver":   # maxcut: the winning challenge's table goes into the pool
                meta["challenge"] = (pr.get("check") or {}).get("text") or ""
            try:
                head = self.pool.merge(pid, pr["gate_ws"], read_json(inv_p, []) or [], meta, log=self.L)
            except MergeError as e:
                self.L(f"merge {pid} failed: {e}")
                if e.harness and job.get("tries", 0) < 6:
                    self.flag("merge failed for a harness reason; retrying", pr=pid, why=str(e)[:300])
                    self.later(1800, self.jobs.put, dict(job, tries=job.get("tries", 0) + 1))
                    return
                if "fingerprint mismatch" in str(e):
                    self.flag("fingerprint mismatch at merge", pr=pid, why=str(e)[:500])
                self.conflict(pid, f"merge failed: {str(e)[:500]}")
                return
            with self.lock:
                pr["status"] = "merged"
                pr["decision"] = dict(pr.get("decision") or {}, result="merged", t=now(), head=head)
                a = pr["author"]
                self.st["agents"][a]["stats"]["merged"] += 1
                self.st["agents"][a]["stats"]["nonmerge"] = 0
                self.st["drought"]["streak"] = 0
                self.st["drought"]["triggered"] = []
                for x in self.ids:
                    if self.st["agents"][x].get("lane"):
                        self.st["agents"][x]["lane"] = None
                        try:
                            os.remove(os.path.join(self.ws(x), "LANE.md"))
                        except OSError:
                            pass
                self.save()
            self.publish_merged_list()
            self.event("merged", pr=pid, head=head)
            self.L(f"MERGED {pid} ({pr.get('type')}: {pr.get('title')}) -> {head[:10]}")
            champ_note = ""
            if self.ts_on and pr.get("type") == "claim":   # maxcut: the merged claim is the new champion
                self.champion_set(pid, pr["revisions"][-1]["r"], os.path.join(self.pool.repo, "Pool", pid, "app"))
                champ_note = (" It is the new champion: every running challenge restarts against it "
                              "(/public/challenges/INDEX.md).")
            self.publish(pid)
            self.check_flag(pid)
            extra = ""
            if pr.get("type") == "challenge":
                targets = (pr.get("header") or {}).get("challenges", [])
                hit, tainted = self.pool.retract(targets, pr.get("description", "")[:500], pid)
                self.publish_merged_list()
                extra = (f"\nThis upheld challenge RETRACTS: {', '.join(hit) or '(nothing matched)'}; everything whose "
                         f"statement depends on it is now tainted: {', '.join(tainted[:40]) or 'nothing'}"
                         f"{' …' if len(tainted) > 40 else ''}. Do not build on retracted or tainted material.")
                self.event("retraction", pr=pid, retracted=hit, tainted=tainted)
            self.broadcast(f"{pid} was merged into the pool ({pr.get('type')}: {pr.get('title')}).{champ_note} Run "
                           f"`pool-update` when convenient; see /workspace/INDEX.md and /public/prs/{pid}/thread.md."
                           f"{extra}", "pool", exclude=(pr["author"],), urgent=bool(extra))
            self.send(pr["author"], f"Your PR {pid} was MERGED into the pool.{champ_note} Thread: "
                                    f"/public/prs/{pid}/thread.md.{extra}", "decision")
            self.move_lessons(pid)

    def check_flag(self, pid):
        """Every merged main result (either slot) is shown to the human."""
        pr = self.st["prs"][pid]
        for cl in pr.get("claims") or []:
            self.flag(f"merged {pr.get('type')} (slot {cl['slot']}): human review", pr=pid, claim=cl)

    # ================================================================== review flow (flow thread only)
    def flow_loop(self):
        while not self.stop_ev.is_set():
            try:
                item = self.flowq.get(timeout=5)
            except queue.Empty:
                continue
            try:
                if item[0] == "advance":
                    self.advance(item[1])
                elif item[0] == "panel":
                    self.new_panel(item[1], item[2])
            except Exception as e:
                self.L(f"flow {item} error: {e!r}\n{traceback.format_exc()[-2500:]}")

    def eligible_reviewers(self, pr):
        out = []
        for a in self.ids:
            ag = self.st["agents"][a]
            if a == pr["author"] or ag["phase"] != "main" or not ag.get("snapshot"):
                continue
            if MODE == "s2" and ag["role"] != "reviewer":
                continue
            out.append(a)
        return out

    def challenge_exclusions(self, pr):
        """A challenge may not be reviewed by the authors of what it challenges, nor by those who approved it
."""
        ex = set()
        if pr.get("type") != "challenge" or MODE == "s2":     # s2 has exactly three reviewers
            return ex
        for t in (pr.get("header") or {}).get("challenges", []):
            tp = t if re.match(r"^P\d{4}$", t) else (self.pool.ledger["consts"].get(t) or {}).get("pr")
            x = self.st["prs"].get(tp or "")
            if x:
                ex.add(x["author"])
                for pnl in x.get("panels", []):        # those who voted to accept it in the panel that merged it
                    d = pnl.get("decision") or {}
                    if d.get("result") == "accepted":
                        ex |= {x["reviewers"][k] for k, v in (d.get("votes") or {}).items()
                               if v.get("vote") == "accept" and k in x["reviewers"]}
        return ex

    def assign(self, pid, k, exclude):
        with self.lock:
            pr = self.st["prs"][pid]
            author = pr["author"]
            cands = [a for a in self.eligible_reviewers(pr) if a not in exclude]
            pairs = self.st["pairs"]

            def load(a):
                ag = self.st["agents"][a]
                q = sum(1 for t in ag["side_queue"] if self.st["tasks"][t]["status"] in ("queued", "running"))
                return (pairs.get(f"{a}>{author}", 0), q, ag["stats"]["reviews"], random.random())
            cands.sort(key=load)
            used = set(pr.get("reviewers", {}).keys())
            out = []
            for a in cands[:k]:
                letter = next(x for x in letters() if x not in used)
                used.add(letter)
                pr.setdefault("reviewers", {})[letter] = a
                pairs[f"{a}>{author}"] = pairs.get(f"{a}>{author}", 0) + 1
                self.st["agents"][a]["stats"]["reviews"] += 1
                out.append((letter, a))
            self.save()
        return out

    def new_panel(self, pid, kind):
        """A review panel: the first one after the gate; a new seed for a near miss (fresh reviewers, same standard);
        a drought revival (fresh reviewers, same standard)."""
        pr = self.st["prs"][pid]
        with self.lock:
            if (kind == "first" and (pr["panels"] or pr["status"] != "gating")) \
                    or (kind == "seed" and pr["status"] != "in_review") \
                    or (kind == "revival" and (pr["status"] != "rejected" or not pr.get("revival_pending"))):
                return
            prev = set(pr.get("reviewers", {}).values())
            ex = self.challenge_exclusions(pr)
            if kind == "seed":
                pr["seed"] = pr.get("seed", 1) + 1
            elif kind == "revival":
                pr["revival"] = pr.get("revival", 0) + 1
                pr["revival_pending"] = False
            else:
                pr["seed"] = 1
            n = len(pr["panels"]) + 1
            pnl = {"n": n, "kind": kind, "t": now(), "letters": [], "dropped": []}
            pr["panels"].append(pnl)
            pr["panel"] = pnl
            pr["status"] = "in_review"
            self.enter_phase(pr, "review")
            pr["round_base"] = pr.get("round", 0)
            pr["round"] = pr["round_base"]
            pr["active"], pr["votes"], pr["share_votes"] = [], {}, {}
            pr["resume_phase"] = None
            pr["replacements"] = 0
            pr.pop("decision", None)
            self.save()
        if kind == "revival":
            self.restore_sessions(pr)   # the author's PR session was archived at the decision
        got = self.assign(pid, R["reviewers"], prev | ex)
        if len(got) < R["reviewers"]:
            got += self.assign(pid, R["reviewers"] - len(got), {a for _, a in got} | ex)
        with self.lock:
            pr["active"] = [x for x, _ in got]
            pnl["letters"] = list(pr["active"])
            pr["needs_reviewers"] = len(got) < R["reviewers"]
            self.save()
        for letter, a in got:
            self.new_task(a, "review", pid, letter, pr["round_base"])
        if kind != "first":
            self.publish(pid)
        self.event("review_start", pr=pid, panel=n, panel_kind=kind, reviewers={x: a for x, a in got})
        if len(got) < R["reviewers"]:
            self.L(f"{pid}: only {len(got)} eligible reviewers for now; waiting for more")

    def tasks_of(self, pid, kind=None, rnd=None, panel=None, letter=None):
        return [t for t in self.st["tasks"].values()
                if t["pr"] == pid and (kind is None or t["kind"] == kind) and (rnd is None or t["round"] == rnd)
                and (panel is None or t["panel"] == panel) and (letter is None or t["letter"] == letter)
                and not t.get("canceled")]

    def cancel_tasks(self, pid):
        for t in self.st["tasks"].values():
            if t["pr"] == pid and t["status"] == "queued":
                t["canceled"] = True
                t["status"] = "skipped"

    def latest(self, ts):
        return max(ts, key=lambda t: t["id"]) if ts else None

    def cur(self, pid, kind, letter=None):
        """The latest task of this kind (and letter) created since the current phase started: tasks of an earlier
        vote, share, reply or rebuttal phase of the same panel do not count."""
        pr = self.st["prs"][pid]
        ts = [t for t in self.tasks_of(pid, kind, panel=pr["panel"]["n"], letter=letter)
              if int(t["id"][1:]) >= pr.get("phase_from", 0)]
        return self.latest(ts)

    def enter_phase(self, pr, phase):
        """Under the lock."""
        pr["phase"], pr["phase_from"] = phase, self.st["next_task"]

    def replace_reviewer(self, pid, letter, why):
        """A reviewer whose review failed (timeout, errors, no submission) is replaced; it is a harness matter, not a
        verdict on the PR."""
        pr = self.st["prs"][pid]
        with self.lock:
            pr["active"] = [x for x in pr["active"] if x != letter]
            pr["panel"]["dropped"].append(letter)
            pr["replacements"] = pr.get("replacements", 0) + 1
            if pr["phase"] in ("vote", "share", "evidence"):
                pr["resume_phase"] = pr["phase"]
            pr["phase"] = "review"
            self.save()
        self.event("reviewer_replaced", pr=pid, letter=letter, why=why)
        if pr["replacements"] > R["max_replacements"]:
            self.flag("too many failed reviews on one PR; waiting", pr=pid)
            with self.lock:
                pr["needs_reviewers"] = True
                self.save()
            return
        self.top_up(pid)

    def top_up(self, pid):
        pr = self.st["prs"][pid]
        need = R["reviewers"] - len(pr["active"])
        if need <= 0:
            return True
        ex = set(pr.get("reviewers", {}).values()) | self.challenge_exclusions(pr)
        got = self.assign(pid, need, ex)
        if len(got) < need:
            got += self.assign(pid, need - len(got), {a for _, a in got} | self.challenge_exclusions(pr)
                               | {pr["reviewers"][x] for x in pr["active"]})
        with self.lock:
            for letter, a in got:
                pr["active"].append(letter)
                pr["panel"]["letters"].append(letter)
            pr["needs_reviewers"] = len(pr["active"]) < R["reviewers"]
            self.save()
        for letter, a in got:
            self.new_task(a, "review", pid, letter, pr["round"])
        return not pr["needs_reviewers"]

    def retry_or_replace(self, pid, t, kind):
        """A failed discussion task is retried (same reviewer, resumed session) up to max_task_retries times; then
        the reviewer is replaced."""
        if t["attempt"] < R["max_task_retries"]:
            self.new_task(t["agent"], kind, pid, t["letter"], t["round"], attempt=t["attempt"] + 1)
            return
        if kind == "rebuttal":
            return
        self.replace_reviewer(pid, t["letter"], f"{kind} failed {t['attempt'] + 1} times")

    def advance(self, pid):
        pr = self.st["prs"].get(pid)
        if not pr or pr["status"] != "in_review":
            return
        n, phase = pr["panel"]["n"], pr["phase"]
        if phase == "review":
            if len(pr["active"]) < R["reviewers"] and pr.get("replacements", 0) > R["max_replacements"]:
                return   # flagged "too many failed reviews"; waits for a human, no new reviewers
            if len(pr["active"]) < R["reviewers"] and not self.top_up(pid):
                return
            pending = False
            for letter in list(pr["active"]):
                t = self.latest(self.tasks_of(pid, "review", panel=n, letter=letter))
                if t is None:
                    self.new_task(pr["reviewers"][letter], "review", pid, letter, pr["round"])
                    pending = True
                elif t["status"] in ("queued", "running"):
                    pending = True
                elif t["status"] != "done":
                    self.replace_reviewer(pid, letter, f"review {t['status']}")
                    return
            if pending:
                return
            new_issues = [i for i in self.open_issue_ids(pr) if pr["issues"][i].get("panel") == n
                          and pr["issues"][i]["round"] == pr["round"]]
            holds = [i for letter in pr["active"] for i, x in
                     (((pr.get("reviews") or {}).get(letter, {}).get("step2") or {}).get("earlier") or {}).items()
                     if isinstance(x, dict) and x.get("holds")]
            accepts = all((pr.get("reviews") or {}).get(x, {}).get("provisional") == "accept" for x in pr["active"])
            resume = pr.get("resume_phase")
            if resume in ("vote", "evidence") and not new_issues and not holds:
                return self.go_vote(pid)
            if not new_issues and not holds and accepts:
                if resume == "vote":
                    return self.go_vote(pid)
                with self.lock:
                    self.enter_phase(pr, "share")
                    pr["resume_phase"] = None
                    self.save()
                for letter in pr["active"]:
                    if letter not in (pr.get("share_votes") or {}):
                        self.new_task(pr["reviewers"][letter], "share", pid, letter, pr["round"])
                return
            if pr["round"] < pr["round_base"] + R["rounds"]:
                return self.start_round(pid, pr["round"] + 1)
            return self.go_vote(pid)
        if phase == "share":
            missing = [x for x in pr["active"] if x not in pr["share_votes"]]
            for x in missing:
                t = self.cur(pid, "share", x)
                if t is None:
                    self.new_task(pr["reviewers"][x], "share", pid, x, pr["round"])
                    return
                if t["status"] in ("queued", "running"):
                    return
                return self.retry_or_replace(pid, t, "share")
            if any(pr["share_votes"][x].get("new_issues") for x in pr["active"]):
                if pr["round"] < pr["round_base"] + R["rounds"]:
                    return self.start_round(pid, pr["round"] + 1)
                return self.go_vote(pid)
            with self.lock:
                pr["votes"] = {x: dict(pr["share_votes"][x]) for x in pr["active"]}
                self.save()
            return self.decide(pid)
        if phase == "rebuttal":
            t = self.cur(pid, "rebuttal")
            if t is None:
                self.new_task(pr["author"], "rebuttal", pid, None, pr["round"])
                return
            if t["status"] in ("queued", "running"):
                return
            if t["status"] != "done" and t["attempt"] < R["max_task_retries"]:
                return self.retry_or_replace(pid, t, "rebuttal")
            with self.lock:
                self.enter_phase(pr, "reply")
                self.save()
            for letter in pr["active"]:
                self.new_task(pr["reviewers"][letter], "reply", pid, letter, pr["round"])
            return
        if phase == "reply":
            for letter in list(pr["active"]):
                t = self.cur(pid, "reply", letter)
                if t is None:
                    self.new_task(pr["reviewers"][letter], "reply", pid, letter, pr["round"])
                    return
                if t["status"] in ("queued", "running"):
                    return
                if t["status"] != "done":
                    return self.retry_or_replace(pid, t, "reply")
            reps = (pr.get("replies") or {}).get(str(pr["round"])) or {}
            unresolved = any((rep.get("statuses") or {}).get(i, {}).get("status") == "unresolved"
                             for rep in reps.values() for i in self.open_issue_ids(pr))
            new_issues = any(it["round"] == pr["round"] and it.get("panel") == n and not it.get("withdrawn")
                             for it in pr["issues"].values())
            if (unresolved or new_issues) and pr["round"] < pr["round_base"] + R["rounds"]:
                return self.start_round(pid, pr["round"] + 1)
            return self.go_vote(pid)
        if phase == "evidence":
            return self.go_vote(pid)
        if phase == "vote":
            for letter in list(pr["active"]):
                if letter in pr["votes"]:
                    continue
                t = self.cur(pid, "vote", letter)
                if t is None:
                    self.new_task(pr["reviewers"][letter], "vote", pid, letter, pr["round"])
                    return
                if t["status"] in ("queued", "running"):
                    return
                return self.retry_or_replace(pid, t, "vote")
            return self.decide(pid)

    def start_round(self, pid, r):
        pr = self.st["prs"][pid]
        with self.lock:
            self.enter_phase(pr, "rebuttal")
            pr["round"], pr["resume_phase"] = r, None
            pr["votes"], pr["share_votes"] = {}, {}
            self.save()
        self.new_task(pr["author"], "rebuttal", pid, None, r)
        self.event("round", pr=pid, round=r - pr["round_base"], panel=pr["panel"]["n"])

    def evidence_pending(self, pr):
        cur = len(pr["revisions"])
        out = []
        for iid, it in pr["issues"].items():
            if it.get("evidence") and not it.get("withdrawn"):
                er = it.get("evidence_result") or {}
                if er.get("rev") != cur:
                    out.append(("reviewer", iid))
        for key, ae in (pr.get("author_evidence") or {}).items():
            if (ae.get("result") or {}).get("rev") != cur:
                out.append(("author", key))
        return out

    def go_vote(self, pid):
        """Final votes start only when every piece of evidence has been checked on the current revision."""
        pr = self.st["prs"][pid]
        pend = self.evidence_pending(pr)
        if pend:
            with self.lock:
                again = pr["phase"] != "evidence" or time.time() - pr.get("evidence_wait_t", 0) > 1800
                if again:
                    pr["evidence_wait_t"] = time.time()
                pr["phase"] = "evidence"
                self.save()
            if again:
                for who, key in pend:
                    self.jobs.put({"op": "evidence", "pid": pid, "key": key, "who": who, "tries": 0})
            return
        with self.lock:
            self.enter_phase(pr, "vote")
            pr["resume_phase"] = None
            self.save()
        for letter in pr["active"]:
            if letter not in pr["votes"]:
                self.new_task(pr["reviewers"][letter], "vote", pid, letter, pr["round"])

    def decide(self, pid):
        pr = self.st["prs"][pid]
        with self.lock:
            votes = {x: (pr["votes"].get(x) or {}).get("vote", "missing") for x in pr["active"]}
            blocking = [i for i in self.open_issue_ids(pr) if self.valid_evidence(pr, i)]
            ok = len(votes) >= R["reviewers"] and all(v == "accept" for v in votes.values()) and not blocking
            accepts = sum(1 for v in votes.values() if v == "accept")
            near = (not blocking) and accepts >= len(votes) - 1 and accepts > 0 and pr.get("failure_class") != "trust"
            pr["panel"]["decision"] = {"votes": {x: {"vote": votes[x], "reason": (pr["votes"].get(x) or {}).get("reason")}
                                                 for x in votes}, "result": "accepted" if ok else "rejected",
                                       "blocking_evidence": blocking, "t": now()}
            self.save()
        self.event("decision", pr=pid, panel=pr["panel"]["n"], votes=votes, accept=ok, blocking=blocking)
        if ok:
            with self.lock:
                if pr["status"] != "in_review":   # maxcut: withdrawn or closed meanwhile; it stays so
                    self.L(f"{pid}: accepted by its panel, but it is already {pr['status']}; not merging")
                    return
                pr["status"] = "merging"
                pr["decision"] = {"result": "accepted", "reason": "all reviewers voted accept; no valid evidence of a "
                                                                  "defect stands", "votes": votes, "t": now()}
                self.save()
            self.jobs.put({"op": "merge", "pid": pid, "tries": 0})
            return
        if near and pr.get("seed", 1) < R["max_seeds"] and pr["panel"]["kind"] != "revival":
            self.L(f"{pid}: near miss ({accepts}/{len(votes)} accepts); a new panel (seed {pr.get('seed', 1) + 1})")
            self.send(pr["author"], f"Your PR {pid} was a near miss ({accepts} of {len(votes)} reviewers accepted, no "
                                    f"valid evidence of a defect). It is re-reviewed by a new panel of reviewers (seed "
                                    f"{pr.get('seed', 1) + 1} of {R['max_seeds']}), at the same standard. Your side "
                                    "session will answer them as before.", "decision")
            self.new_panel(pid, "seed")
            return
        reason = (f"votes: {votes}" + (f"; valid evidence of a defect: {', '.join(blocking)}" if blocking else "")
                  + (f"; after {pr.get('seed', 1)} panel(s)" if pr.get("seed", 1) > 1 else ""))
        self.reject(pid, reason, near_miss=near, accepts=accepts, defect=bool(blocking))

    def reject(self, pid, reason, near_miss=True, accepts=0, defect=False):
        pr = self.st["prs"][pid]
        with self.lock:
            pr["status"] = "rejected"
            pr["failure_class"] = "trust" if pr.get("failure_class") == "trust" else ("defect" if defect else
                                                                                      ("near_miss" if near_miss else "text"))
            pr["decision"] = {"result": "rejected", "reason": reason, "near_miss": near_miss, "accepts": accepts,
                              "defect_shown": defect, "t": now()}
            a = pr["author"]
            self.st["agents"][a]["stats"]["rejected"] += 1
            self.st["agents"][a]["stats"]["nonmerge"] += 1
            self.st["drought"]["streak"] += 1
            self.save()
        self.event("rejected", pr=pid, reason=reason, near_miss=near_miss, defect=defect)
        self.L(f"REJECTED {pid}: {reason}")
        self.ts_pr_closed(pid, "cancelled", "rejected by its reviewers")   # maxcut: frees its test threads
        self.publish(pid)
        self.send(pr["author"], f"Your PR {pid} was rejected ({reason}). The full thread: /public/prs/{pid}/thread.md. "
                                f"You may start a new PR with `revises: {pid}` that answers the open issues.", "decision")
        self.move_lessons(pid)
        self.after_nonmerge(pr["author"])
        self.check_drought()

    def move_lessons(self, pid):
        """Lessons are kept pending until the verdict: the harness moves
        lessons_pending/<pid>*.md to lessons/<pid>.md with the verdict on top."""
        pr = self.st["prs"][pid]
        ws = self.ws(pr["author"])
        src = sorted(glob.glob(os.path.join(ws, "lessons_pending", f"{pid}*.md")))
        if not src:
            return
        d = pr.get("decision") or {}
        os.makedirs(os.path.join(ws, "lessons"), exist_ok=True)
        body = "".join(open(p, errors="replace").read() + "\n" for p in src if not os.path.islink(p))
        write_text(os.path.join(ws, "lessons", f"{pid}.md"),
                   f"# Lessons from {pid} ({pr.get('type')}: {pr.get('title')})\n\nVERDICT: {d.get('result')} — "
                   f"{str(d.get('reason', ''))[:600]}\nThread: /public/prs/{pid}/thread.md\n\n"
                   "Written before the verdict; re-read them in its light.\n\n" + body)
        for p in src:
            os.remove(p)
        self.send(pr["author"], f"Your pending lessons about {pid} were moved to /workspace/lessons/{pid}.md, with the "
                                "verdict.", "lessons", urgent=False)

    # ================================================================== publishing
    def publish(self, pid):
        pr = self.st["prs"][pid]
        d = os.path.join(self.rd, "public", "prs", pid)
        os.makedirs(d, exist_ok=True)
        if pr["status"] == "in_review":    # re-review: the thread is hidden until the new decision
            shutil.rmtree(os.path.join(d, "files"), ignore_errors=True)
            write_text(os.path.join(d, "thread.md"), f"# {pid}\n\nThis PR is being re-reviewed by a new panel; its "
                                                    "files and thread are hidden until the decision.\n")
            write_json(os.path.join(d, "decision.json"), {"id": pid, "status": "in_review"})
            return
        src = (pr["revisions"][-1]["files"] if pr.get("revisions") else
               (pr["attempts"][-1]["files"] if pr.get("attempts") else None))
        if src and os.path.isdir(src):
            shutil.rmtree(os.path.join(d, "files"), ignore_errors=True)
            shutil.copytree(src, os.path.join(d, "files"), symlinks=True)
        write_text(os.path.join(d, "thread.md"), self.render_thread(pid, public=True))
        write_json(os.path.join(d, "decision.json"), {"id": pid, "status": pr["status"], "type": pr.get("type"),
                                                      "title": pr.get("title"), "decision": pr.get("decision"),
                                                      "panels": len(pr.get("panels", [])),
                                                      "revival": pr.get("revival", 0)})
        if pr["status"] in ("merged", "rejected", "withdrawn", "conflict"):
            for w in glob.glob(os.path.join(self.rd, "gate_work", f"{pid}-*")) + \
                    glob.glob(os.path.join(self.rd, "agents", "*", "side_ws", f"{pid}-*")):
                subprocess.run(["chmod", "-R", "u+w", w], capture_output=True)
                shutil.rmtree(w, ignore_errors=True)
            with self.lock:
                pr["gate_ws"] = None
            self.compress_sessions(pr)
        with self.lock:
            rej = sorted((k, v) for k, v in self.st["prs"].items() if v["status"] in ("rejected", "conflict"))
        L = ["# Rejected PRs (archive; not importable)", "",
             "Each entry: id, type, title, accepts in the last vote, class (near miss = no valid evidence of a defect "
             "and one vote short; defect = valid compiled evidence; text = rejected on written reasons), panels, "
             "revivals. Threads: /public/prs/<id>/thread.md; files: /public/prs/<id>/files/.", ""]
        for k, v in rej:
            dd = v.get("decision") or {}
            L.append(f"- {k} {v.get('type')}: {v.get('title')} — accepts {dd.get('accepts', 0)}; "
                     f"{v.get('failure_class') or v['status']}; panels {len(v.get('panels', []))}; revivals "
                     f"{v.get('revival', 0)}" + ("; integrity failure (cannot be adopted)"
                                                 if v.get("failure_class") == "trust" else ""))
        write_text(os.path.join(self.rd, "public", "REJECTED.md"), "\n".join(L) + "\n")

    def compress_sessions(self, pr):
        """The side sessions of a decided PR are archived (gzip): they will not be resumed."""
        for key, s in (pr.get("sessions") or {}).items():
            base = self.adir(s["agent"], "home_side")
            f = session_file(base, s["sid"])
            if f and not os.path.exists(f + ".gz"):
                with open(f, "rb") as i, gzip.open(f + ".gz", "wb") as o:
                    shutil.copyfileobj(i, o)
                os.remove(f)

    def restore_sessions(self, pr):
        """the inverse of compress_sessions, for a revival panel. A revived PR's author answers the new panel
        in their PR session (key "author"), which was archived at the decision; without this the rebuttal tasks fail
        with "session ... disappeared". The sessions are archived again at the next decision."""
        for key, s in (pr.get("sessions") or {}).items():
            base = self.adir(s["agent"], "home_side")
            if session_file(base, s["sid"]):
                continue
            # the directory session_file() searches (sandbox.projects_dir)
            for gz in glob.glob(os.path.join(base, "claude", "projects", "*", f"{s['sid']}.jsonl.gz")):
                with gzip.open(gz, "rb") as i, open(gz[:-3], "wb") as o:
                    shutil.copyfileobj(i, o)
                os.chmod(gz[:-3], 0o600)   # the mode the CLI gives its transcripts
                os.remove(gz)

    # ================================================================== plateau, stall, drought, herding
    def after_nonmerge(self, a):
        s = self.st["agents"][a]["stats"]
        n = s["nonmerge"]
        pc = CFG["plateau"]
        if n == pc["nonmerge_prompt"]:
            with self.lock:
                s["plateau_sent"] += 1
                self.save()
            self.send(a, P("plateau.txt").format(n=n), "plateau")
        elif n >= pc["stall_review_after"] and (n - pc["stall_review_after"]) % pc["stall_review_every"] == 0:
            threading.Thread(target=self.stall_review, args=(a,), daemon=True).start()

    def stall_review(self, a, retry=False):
        """HOA / Humanize's mainline verdicts (loop-codex-stop-hook.sh, Apache-2.0 / MIT): ADVANCED resets the stall
        count; STALLED or REGRESSED increments it; 2 in a row require a replan, 3 a fresh start. A missing verdict is
        asked again once (fail closed). The inputs are extracted by the harness; a verdict of ADVANCED without any new
        content since the last review counts as STALLED (Archon's progress critic: no change, no progress)."""
        ag = self.st["agents"][a]
        with self.lock:
            mine = sorted((k, v) for k, v in self.st["prs"].items() if v["author"] == a)[-12:]
            ag["stats"]["stall_reviews"] += 1
            k_rev = ag["stats"]["stall_reviews"]
            hashes = sorted({x.get("hash") for _, v in mine for x in v.get("attempts", []) if x.get("hash")})
            self.save()
        facts = []
        for k, v in mine:
            d = v.get("decision") or {}
            facts.append(f"- {k} {v.get('type')}: {v.get('title') or v.get('slug')} — {v['status']}; "
                         f"{str(d.get('reason', ''))[:300]}; submissions {len(v.get('attempts', []))}; content hashes "
                         f"{[str(x.get('hash', ''))[:8] for x in v.get('attempts', [])]}")
        notes = ""
        p = os.path.join(self.ws(a), "NOTES.md")
        if os.path.exists(p):
            notes = open(p, errors="replace").read()[-6000:]
        prompt = P("stall_review.txt").format(facts="\n".join(facts) or "(none)", notes=notes or "(empty)",
                                              n=ag["stats"]["nonmerge"])
        base = os.path.join(self.rd, "helpers", f"stall-{a}-{k_rev}{'r' if retry else ''}")
        os.makedirs(os.path.join(base, "ws"), exist_ok=True)
        rec = {"sid": str(uuid.uuid4())}
        out = self.runner.drive("helper", base, os.path.join(base, "ws"), rec, prompt, Clock(CFG["budgets"]["helper_s"]),
                                [], f"{a}-stall{k_rev}", f"{TAG}-r{self.run}-{a}-stall{k_rev}".lower())
        res = (rec.get("segments") or [{}])[-1].get("result", "")
        m = re.search(r"\{.*\}", res, re.S)
        try:
            j = json.loads(m.group(0)) if m else {}
        except ValueError:
            j = {}
        verdict = str(j.get("verdict", "")).upper()
        if verdict not in ("ADVANCED", "STALLED", "REGRESSED"):
            self.event("stall_review", agent=a, verdict="UNKNOWN", raw=res[:1500])
            if not retry and out != "stopped":
                return self.stall_review(a, retry=True)
            self.L(f"{a}: stall review gave no verdict twice; nothing changes")
            return
        if verdict == "ADVANCED" and hashes == ag["stats"].get("stall_hashes"):
            verdict, j["reason"] = "STALLED", "no new content since the previous review (" + str(j.get("reason", "")) + ")"
        self.event("stall_review", agent=a, verdict=verdict, raw=res[:1500])
        self.L(f"{a}: stall review verdict {verdict}")
        with self.lock:
            ag["stats"]["stall_hashes"] = hashes
            if verdict == "ADVANCED":
                ag["stats"]["stalled"] = 0
            else:
                ag["stats"]["stalled"] += 1
            n = ag["stats"]["stalled"]
            self.save()
        if verdict == "ADVANCED":
            self.send(a, f"An outside review of your recent work judged it ADVANCED: {str(j.get('reason', ''))[:1500]}",
                      "stall", urgent=False)
        elif n >= 3:
            with self.lock:
                ag["main"]["rotate"] = "fresh"
                ag["stats"]["stalled"] = 0
                ag["stats"]["nonmerge"] = 0
                self.save()
            self.send(a, "An outside review judged your work stalled for the third time in a row. Your next session "
                         "starts fresh from your study session: your NOTES.md will be archived and no longer available. "
                         "End your turn now.", "stall")
        elif n == 2:
            self.send(a, P("replan.txt").format(advice=str(j.get("advice", ""))[:3000],
                                                reason=str(j.get("reason", ""))[:2000], verdict=verdict), "stall")
        else:
            self.send(a, f"An outside review of your recent work judged it {verdict}: {str(j.get('reason', ''))[:2000]}"
                         f"\nAdvice: {str(j.get('advice', ''))[:2000]}\nA second such verdict in a row requires a "
                         "replan.", "stall")

    def assign_lanes(self, why, s=0, revived=()):
        """Station's stagnation protocol (`station/stagnation_protocol.py`, Apache-2.0): every agent gets one of five
        lanes, randomized and balanced."""
        ids = [a for a in self.ids if self.st["agents"][a]["role"] != "reviewer" and not self.st["agents"][a]["exited"]]
        lanes = (LANES * (len(ids) // len(LANES) + 1))[:len(ids)]
        random.shuffle(lanes)
        for a, lane in zip(ids, lanes):
            text = P(f"lane_{lane}.txt").format(why=why, revived=", ".join(revived) or "none")
            write_text(os.path.join(self.ws(a), "LANE.md"), text)
            with self.lock:
                self.st["agents"][a]["lane"] = {"name": lane, "t": now(), "why": why}
                self.save()
            self.send(a, text, "lane")

    def check_drought(self):
        if not R.get("drought_enabled", True):   # off in the 12 h runs
            return
        dr = self.st["drought"]
        thr = R["drought_rejections"]
        s = dr["streak"]
        with self.lock:
            if s == 0 or s % thr or s in dr["triggered"]:
                return
            dr["triggered"].append(s)
            self.save()
        self.L(f"DROUGHT: {s} consecutive rejections; reviving the top {R['revival_k']} near misses")
        cands = []
        with self.lock:
            for k, v in self.st["prs"].items():
                d = v.get("decision") or {}
                if v["status"] == "rejected" and v.get("failure_class") in ("near_miss", "text") \
                        and v.get("revival", 0) < R["max_revivals_per_pr"] and v.get("revisions"):
                    n_open = len(self.open_issue_ids(v))
                    sev = sum(1 for it in v.get("issues", {}).values() if it.get("severity") == "fatal"
                              and not it.get("withdrawn"))
                    cited = sum(1 for x in self.st["prs"].values() if k in ((x.get("header") or {}).get("depends") or [])
                                or (x.get("header") or {}).get("rescues") == k)
                    cands.append((-d.get("accepts", 0), sev, n_open, -cited, k))
            cands.sort()
            chosen = [c[-1] for c in cands[:R["revival_k"]]]
            for k in chosen:
                self.st["prs"][k]["revival_pending"] = True
            dr["events"].append({"t": now(), "streak": s, "revived": chosen})
            self.save()
        for k in chosen:
            self.jobs.put({"op": "gate", "pid": k, "purpose": "revival", "tries": 0})
            self.event("revival", pr=k, streak=s)
        self.assign_lanes(f"Drought: {s} reviewed PRs in a row were rejected.", s, chosen)
        if s >= 2 * thr:
            self.broadcast(P("drought_all.txt").format(n=s), "plateau")
        if s >= 3 * thr:
            self.flag(f"long drought: {s} consecutive rejections")

    def check_herding(self):
        """AutoScientists' herding alarm (idea only: no licence): when the recent PRs concentrate on very few
        directions (the first tag of each), lanes are assigned before a drought."""
        h = CFG["herding"]
        if not h.get("enabled", True):     # off in the 12 h runs
            return
        with self.lock:
            recent = self.st["tags_recent"][-h["window"]:]
            tagged = [x for x in recent if x]
            fire = (len(recent) >= h["window"] and len(tagged) >= h["min_tagged"]
                    and len(set(tagged)) <= h["max_distinct"]
                    and self.st["herding"]["submits"] - self.st["herding"]["last"] >= h["cooldown"])
            if fire:
                self.st["herding"]["last"] = self.st["herding"]["submits"]
                self.save()
        if fire:
            self.L(f"HERDING: the last {len(recent)} PRs have directions {sorted(set(tagged))}; assigning lanes")
            self.event("herding", tags=sorted(set(tagged)))
            self.assign_lanes(f"Herding: the last {len(recent)} pull requests of the group concentrate on "
                              f"{len(set(tagged))} direction(s) ({', '.join(sorted(set(tagged)))}).")

    # ================================================================== brain
    def brain_loop(self):
        while not self.stop_ev.is_set():
            time.sleep(30)
            try:
                t = time.time()
                elapsed = max(0.0, t - self.last_brain_tick)
                self.last_brain_tick = t
                if self.quota_frozen():
                    # A quota wait is a pause, not twelve hours of queue aging. Sessions waiting for an account
                    # are in self.live, so the test is on running containers, not on self.live.
                    self.shift_paused_deadlines(elapsed, persist=False)
                    nxt = self.runner.accounts.next_reset()
                    if not self.in_quota_wait:
                        self.in_quota_wait = True
                        self.L(f"no account can start a session ({self.runner.accounts.waiting_for()}); research "
                               "timers frozen until "
                               + (datetime.fromtimestamp(nxt).isoformat(timespec="minutes") if nxt else "a token is usable"))
                    write_json(os.path.join(self.rd, "live.json"),
                               {"t": now(), "live": {}, "slots": len(self.slot_grants),
                                "slot_wait": len(self.slot_wait), "quota_wait": True,
                                "next_reset": datetime.fromtimestamp(nxt).isoformat(timespec="seconds") if nxt else None,
                                **self.ts_live()})
                    continue
                if self.in_quota_wait:
                    self.in_quota_wait = False
                    self.L("an account is usable again; research timers running")
                self.expire_slots()
                self.quiet_check()
                if t - self.last_kick_all > 300:
                    self.last_kick_all = t
                    with self.lock:
                        pids = [k for k, v in self.st["prs"].items() if v["status"] == "in_review"]
                        for tid, x in self.st["tasks"].items():
                            if x["status"] == "queued" and t - x.get("created_ts", t) > CFG["queue_timeout_s"]:
                                x["status"], x["error"] = "failed", "queue timeout"
                                pids.append(x["pr"])
                        self.save()
                    for pid in set(pids):
                        self.kick(pid)
                if t - self.last_prune > 3600:
                    self.last_prune = t
                    self.prune()
                if self.ts_on:   # maxcut: challenges waiting for a retry time, the index page
                    self.ch_pump()
                    self.ts_publish_index()
                write_json(os.path.join(self.rd, "live.json"), {"t": now(), "live": {k: [v[0], v[1], round(t - v[2])]
                                                                                     for k, v in self.live.items()},
                                                                "slots": len(self.slot_grants),
                                                                "slot_wait": len(self.slot_wait), **self.ts_live()})
            except Exception as e:
                self.L(f"brain error: {e!r}\n{traceback.format_exc()[-1500:]}")

    def quiet_check(self):
        """If nothing at all happens (no session, task or job) for a while and no event since the last notice, the
        main sessions are told once; otherwise a group whose members all wait would wait forever."""
        with self.lock:
            busy = bool(self.live) or not self.jobs.empty() or any(
                t["status"] in ("queued", "running") for t in self.st["tasks"].values()) or self.ts_busy()
            if busy:
                self.last_activity = time.time()
            quiet = (not busy and time.time() - self.last_activity > CFG["quiet_wakeup_s"]
                     and not self.st["quiet_sent"]
                     and all(self.st["agents"][a]["phase"] in ("main", "failed") for a in self.ids))
            if quiet:
                self.st["quiet_sent"] = True
                self.save()
        if quiet:
            self.L("quiet: no session, task or job for a while; telling the agents (once)")
            for a in self.ids:
                ag = self.st["agents"][a]
                if not ag["exited"] and ag["role"] != "reviewer" and ag["phase"] == "main":
                    self.send(a, P("quiet.txt").format(merged=len(self.st.get("merged", []))), "quiet")

    def prune(self):
        """Answers the containers have read, older than a day, are deleted (the broker log keeps their gist)."""
        cut = time.time() - 86400
        for a in self.ids:
            for origin in ("io_main", "io_side"):
                for p in glob.glob(self.adir(a, origin, "out", "*.json")):
                    if os.path.basename(p) != "merged.json" and os.path.getmtime(p) < cut:
                        os.remove(p)

    # ================================================================== start / resume
    def reconcile(self):
        """After a restart: running side tasks go back to the queue (submitted steps are kept); interrupted revision
        gates are dropped (the author's task re-runs); gates, merges, evidence and revivals are re-queued; main
        sessions that were working are resumed; leftover requests and containers of this run are removed."""
        with self.lock:
            # STOP and an exited orchestrator must not consume queued-task time.
            self.shift_paused_deadlines(self.stopped_gap_s)
            self.stopped_gap_s = 0.0
            for t in self.st["tasks"].values():
                if t["status"] == "running":
                    t["status"] = "queued"
                if t.pop("revision_pending", None):
                    t["status"] = "queued" if t["status"] in ("running", "queued") else t["status"]
            for a in self.ids:
                ag = self.st["agents"][a]
                ag["side_running"] = None
                if ag["main"]["state"] == "running":
                    ag["main"]["state"] = "waiting"
                    ag["main"]["resume_after_restart"] = True
            self.st["merge_head"] = {}   # the merge queue's waiting time restarts with the process
            for pid, pr in self.st["prs"].items():
                for att in pr.get("attempts", []):
                    if att.get("status") == "gating" and att["purpose"] == "revision":
                        att["status"] = "interrupted"
                if pr["status"] == "gating" and not pr.get("panel_deferred"):   # deferred: check queue
                    self.jobs.put({"op": "gate", "pid": pid, "attempt": len(pr["attempts"]), "purpose": "submit",
                                   "tries": 0})
                elif pr["status"] == "merging":
                    self.jobs.put({"op": "merge", "pid": pid, "tries": 0})
                elif pr["status"] == "rejected" and pr.get("revival_pending"):
                    self.jobs.put({"op": "gate", "pid": pid, "purpose": "revival", "tries": 0})
                elif pr["status"] == "in_review":
                    for who, key in self.evidence_pending(pr):
                        self.jobs.put({"op": "evidence", "pid": pid, "key": key, "who": who, "tries": 0})
                    self.kick(pid)
            self.save()
        for a in self.ids:
            for origin in ("io_main", "io_side"):
                for p in glob.glob(self.adir(a, origin, "req", "*.json")):
                    os.remove(p)
        r = subprocess.run(["docker", "ps", "-a", "--format", "{{.Names}}"], capture_output=True, text=True)
        for name in r.stdout.split():
            if name.startswith(f"{TAG}-r{self.run}-"):   # also this run's test-pool containers
                subprocess.run(["docker", "rm", "-f", name], capture_output=True)
        self.ts_reconcile()   # maxcut: lab runs are dropped; interrupted challenges resume

    def quota_frozen(self):
        """No Claude container runs and no account can start one: every session waits for a quota reset."""
        return not self.runner.is_running() and not self.runner.accounts.has_ready()

    def shift_paused_deadlines(self, seconds, persist=True):
        """Freeze task and review timers while the run is stopped or all accounts wait."""
        if seconds <= 0:
            return
        with self.lock:
            for task in self.st["tasks"].values():
                if task.get("status") in ("queued", "running") and task.get("created_ts"):
                    task["created_ts"] += seconds
            for agent in self.st["agents"].values():
                if agent.get("paused_until"):
                    agent["paused_until"] += seconds
                if agent.get("info_since"):
                    agent["info_since"] += seconds
            for pr in self.st["prs"].values():
                if pr.get("evidence_wait_t"):
                    pr["evidence_wait_t"] += seconds
            self.last_activity += seconds
            if CFG.get("deadline_pause_shift") and self.st.get("t_start"):   # pauses do not use the 12 h
                self.st["deadline_shift_s"] = self.st.get("deadline_shift_s", 0.0) + seconds
            if persist:
                self.save()

    def _sleep(self, s):
        end = time.time() + s
        while time.time() < end and not self.stop_ev.is_set():
            time.sleep(min(5, max(0.1, end - time.time())))

    def deadline(self):
        """the run's wall-clock end: config deadline_s (the task's 12 h budget) after the first agent
        session started (t_start, set in run_init), plus the time the whole run was paused (all accounts waiting,
        or the orchestrator stopped: shift_paused_deadlines adds it to deadline_shift_s when config
        deadline_pause_shift is set). None before the first session."""
        s = CFG.get("deadline_s")
        if not s or not self.st.get("t_start"):
            return None
        return float(self.st["t_start"]) + float(s) + float(self.st.get("deadline_shift_s", 0.0))

    def time_line(self):
        """the end time for /workspace/CLAUDE.md."""
        d = self.deadline()
        if not CFG.get("deadline_s"):
            return "- Time: this run has no fixed end."
        if not d:
            return (f"- Time: the run ends {int(CFG['deadline_s']) // 3600} h after its first session started"
                    + ("; the final head-to-head takes its last " + self.window_text() + "."
                       if self.ts_on else "; claims submitted (`pr submit`) by then count."))
        left = max(0, int(d - time.time()))
        # with the UTC offset; agents read `date` and took the bare local time for UTC
        if self.ts_on:   # maxcut: the final head-to-head decides the submission
            fw = float(CFG["challenge"]["final_window_s"])
            return (f"- Time: the run ends at {datetime.fromtimestamp(d).astimezone().isoformat(timespec='minutes')} "
                    f"(about {left // 3600} h {left % 3600 // 60} min after this file was written). The final "
                    f"head-to-head starts {self.window_text()} before the end, at "
                    f"{datetime.fromtimestamp(d - fw).astimezone().isoformat(timespec='minutes')}: from then on no new "
                    "challenge starts (see /materials/BRIEF.md).")
        return (f"- Time: the run ends at {datetime.fromtimestamp(d).astimezone().isoformat(timespec='minutes')} (about "
                f"{left // 3600} h {left % 3600 // 60} min after this file was written); claims submitted "
                "(`pr submit`) by then count, even if their review or verification ends later.")

    def main(self):
        self.L(f"orchestrator start: run {self.run}, mode {MODE}, {len(self.ids)} agents, model "
               f"{CFG['agent']['model']} effort {CFG['agent']['effort']}, gate version {gate.gate_version()}")
        self.pool.init(log=self.L)
        self.publish_merged_list()
        self.reconcile()
        self.requeue_pending_checks()
        self.runner.accounts.start_prober()     # one reading of every account before any session starts
        self.L(f"accounts: {self.runner.accounts.summary()}")
        ths = [threading.Thread(target=self.broker_loop, daemon=True, name="broker"),
               threading.Thread(target=self.brain_loop, daemon=True, name="brain"),
               threading.Thread(target=self.flow_loop, daemon=True, name="flow")]
        ths += [threading.Thread(target=self.job_loop, daemon=True, name=f"job{i}") for i in range(CFG["gate"]["slots"])]
        _nc = 0 if self.ts_on else CFG.get("check_slots", 1)   # check threads (maxcut: none, testsched)
        ths += [threading.Thread(target=self.check_loop, args=(i == 0 and _nc > 1,), daemon=True, name=f"check{i}")
                for i in range(_nc)]
        if self.ts_on:   # maxcut: the champion's image (the baseline at the first start), then the challenges
            ths.append(threading.Thread(target=self.champion_init, daemon=True, name="champion"))
        for i, a in enumerate(self.ids):
            ths.append(threading.Thread(target=self.main_loop, args=(a, 45 * i), daemon=True, name=f"{a}-main"))
            ths.append(threading.Thread(target=self.side_loop, args=(a, 5), daemon=True, name=f"{a}-side"))
        for th in ths:
            th.start()
        stop_file = os.path.join(self.rd, "STOP")
        try:
            while not os.path.exists(stop_file):
                time.sleep(5)
                # the run stops at its deadline, and a theorem run once the verifier accepts a claim
                why, deadline = None, self.deadline()
                try:
                    self.final_tick()   # maxcut: the final head-to-head window
                except Exception as e:
                    self.L(f"final window error: {e!r}\n{traceback.format_exc()[-1500:]}")
                if deadline and time.time() >= deadline:
                    why = (f"deadline: {CFG['deadline_s']} s after the first session started, plus "
                           f"{round(self.st.get('deadline_shift_s', 0))} s of pauses")
                elif CFG.get("stop_when_settled") and self.main_settled():
                    why = "the main problem is settled (the official verifier accepted a claim)"
                if why:
                    self.L(f"STOP: {why}")
                    write_text(stop_file, why + "\n")
        except KeyboardInterrupt:
            pass
        self.L("stop requested: ending sessions cleanly (SIGINT), state is saved; restart resumes")
        self.stop_ev.set()
        if self.ts_on:   # maxcut: kill the test pool's runs (a restart re-runs the interrupted instances)
            self.testpool.close()
        time.sleep(90)
        self.save()


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(1)
    Orch(sys.argv[1]).main()
