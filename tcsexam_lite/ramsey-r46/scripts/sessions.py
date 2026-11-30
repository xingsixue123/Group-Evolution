"""Running Claude Code sessions in containers: one `claude -p` call per segment; usage limits wait for the reset and
resume the same session; overloads back off; other errors retry.

Output is stream-json, so a silence watchdog can see that a session is alive: a segment whose output has not grown
for config "silence_s" is interrupted and counted as an error (CORAL's stall watchdog, `coral/agent/manager.py`,
Apache-2.0; adapted: our tool calls may legitimately run for up to 2 h, so the threshold is longer)."""
import glob, hashlib, json, os, shutil, signal, subprocess, threading, time

import sandbox
from accounts import AccountPool, is_auth_failure, is_quota_limit, stream_rate_limit
from common import (CFG, LOGS, PROMPTS, classify_failure, fmt_s, limit_wait_s, log, now, prune_lake_setup_cache, sha256,
                    write_json)

DISK_FLAG = os.path.join(LOGS, "disk_pause")
def P(n):
    """A prompt; a mode-specific version (prompts/<mode>/<name>) replaces the group's when it exists."""
    m = os.path.join(PROMPTS, CFG.get("mode", "group"), n)
    return open(m if os.path.exists(m) else os.path.join(PROMPTS, n)).read()


class Clock:
    """Agent time used against a budget. Usage-limit waits between segments do not count (no segment is live)."""

    def __init__(self, budget, used=0.0):
        self.budget, self.used = budget, used
        self.t0 = self.pause_t0 = None
        self.paused_s = 0.0
        self.lock = threading.Lock()

    def start(self):
        with self.lock:
            self.t0, self.paused_s, self.pause_t0 = time.time(), 0.0, None

    def _live(self):
        if self.t0 is None:
            return 0.0
        pz = self.paused_s + (time.time() - self.pause_t0 if self.pause_t0 else 0.0)
        return time.time() - self.t0 - pz

    def stop(self):
        with self.lock:
            self.used += self._live()
            self.t0 = self.pause_t0 = None

    def left(self):
        with self.lock:
            return self.budget - self.used - self._live()

    def pause(self):
        with self.lock:
            if self.t0 is not None and self.pause_t0 is None:
                self.pause_t0 = time.time()

    def resume(self):
        with self.lock:
            if self.pause_t0 is not None:
                self.paused_s += time.time() - self.pause_t0
                self.pause_t0 = None


def session_file(base, sid):
    g = glob.glob(os.path.join(sandbox.projects_dir(base), "*", f"{sid}.jsonl"))
    return g[0] if g else None


def context_tokens(path):
    """Size of the live context of a session: the token usage of its last assistant message (input + cache read +
    cache creation). The transcript's byte size is not a measure: it keeps everything auto-compaction removed."""
    try:
        with open(path, "rb") as f:
            f.seek(0, 2)
            n = f.tell()
            f.seek(max(0, n - 4_000_000))
            lines = f.read().decode(errors="replace").splitlines()
    except OSError:
        return 0
    for line in reversed(lines):
        if '"usage"' not in line:
            continue
        try:
            j = json.loads(line)
        except ValueError:
            continue
        u = (j.get("message") or {}).get("usage") if isinstance(j, dict) else None
        if isinstance(u, dict):
            return int(u.get("input_tokens", 0) or 0) + int(u.get("cache_read_input_tokens", 0) or 0) \
                + int(u.get("cache_creation_input_tokens", 0) or 0)
    return 0


def parse_stream(path):
    """The result object of a stream-json run (its last `result` line); errors if there is none. Reads only the
    end of the file (the stream of a long session can be large)."""
    with open(path, "rb") as f:
        f.seek(0, 2)
        n = f.tell()
        f.seek(max(0, n - 8_000_000))
        raw = f.read().decode(errors="replace")
    res = None
    for line in raw.splitlines():
        if not line.startswith("{"):
            continue
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if isinstance(j, dict) and j.get("type") == "result":
            res = j
    if res is None:
        return {"is_error": True, "result": raw[-3000:], "parse_error": True}
    return res


class Runner:
    """Runs sessions for the orchestrator. `rd` is the run directory; `stop_ev` aborts waits."""

    def __init__(self, rd, stop_ev, on_segment=None):
        self.rd, self.stop_ev, self.on_segment = rd, stop_ev, on_segment
        os.makedirs(os.path.join(rd, "cli"), exist_ok=True)
        self.accounts = AccountPool(rd, stop_ev)
        # Containers with a live Claude process. A session waiting for an account is not running: the orchestrator
        # freezes research timers when nothing runs and no account is usable.
        self.running = set()
        self.running_lock = threading.Lock()

    def is_running(self):
        with self.running_lock:
            return bool(self.running)

    def _sleep(self, s):
        end = time.time() + s
        while time.time() < end and not self.stop_ev.is_set():
            time.sleep(min(15, max(0.1, end - time.time())))

    def wait_disk(self, tag):
        if os.path.exists(DISK_FLAG):
            log(self.rd, f"{tag}: disk critical; waiting for the watchdog")
            while os.path.exists(DISK_FLAG) and not self.stop_ev.is_set():
                time.sleep(30)

    def checkpoint_switch(self, base, sid, tag, old_account, new_account):
        """Keep a copy of the local transcript, as last verified, before another account resumes it. One copy per
        session (a later switch replaces it), so repeated switches cannot fill the disk."""
        source = session_file(base, sid)
        if not source:
            return None
        directory = os.path.join(self.rd, "auth_backups")
        os.makedirs(directory, exist_ok=True)
        dest = os.path.join(directory, f"{sid}.jsonl")
        tmp = f"{dest}.tmp{os.getpid()}.{threading.get_ident()}"
        shutil.copy2(source, tmp)
        os.replace(tmp, dest)
        info = {"session_id": sid, "from": old_account, "to": new_account, "path": dest,
                "bytes": os.path.getsize(dest), "sha256": sha256(dest), "at": now()}
        write_json(dest + ".json", info)
        log(self.rd, f"{tag}: checkpointed session {sid} before {old_account}->{new_account}")
        return info

    @staticmethod
    def checkpoint_prefix_intact(base, checkpoint):
        source = session_file(base, checkpoint["session_id"])
        if not source or os.path.getsize(source) < checkpoint["bytes"]:
            return False
        h = hashlib.sha256()
        remaining = checkpoint["bytes"]
        with open(source, "rb") as f:
            while remaining:
                block = f.read(min(1 << 20, remaining))
                if not block:
                    return False
                h.update(block)
                remaining -= len(block)
        return h.hexdigest() == checkpoint["sha256"]

    def run_segment(self, kind, base, ws, args, clock, vols, tag, name, account, env_extra=None):
        subprocess.run(["docker", "rm", "-f", name], capture_output=True)
        argv = sandbox.agent_command(kind, base, name, ws, args, account, vols, env_extra=env_extra)
        out_p, err_p = os.path.join(self.rd, "cli", f"{tag}.json"), os.path.join(self.rd, "cli", f"{tag}.stderr")
        t0 = time.time()
        with self.running_lock:
            self.running.add(name)
        try:
            res = self._run_segment(argv, out_p, err_p, clock, tag, name, t0)
        finally:
            with self.running_lock:
                self.running.discard(name)
        # The container is removed, so no Lake build is writing to this workspace (each workspace has one session).
        cleanup = prune_lake_setup_cache(ws)
        if cleanup["errors"]:
            log(self.rd, f"{tag}: cache cleanup warning: {cleanup['errors'][0]}")
        return res

    def _run_segment(self, argv, out_p, err_p, clock, tag, name, t0):
        clock.start()
        timed_out, disk_paused, silent = False, False, False
        last_size, last_change = 0, time.time()
        with open(out_p, "w") as fo, open(err_p, "w") as fe:
            p = subprocess.Popen(argv, stdout=fo, stderr=fe, start_new_session=True)
            while True:
                try:
                    rc = p.wait(timeout=5)
                    break
                except subprocess.TimeoutExpired:
                    pass
                size = os.path.getsize(out_p)
                if size != last_size or disk_paused:
                    last_size, last_change = size, time.time()
                if time.time() - last_change > CFG.get("silence_s", 9000):
                    silent = True
                    log(self.rd, f"{tag}: no output for {fmt_s(time.time() - last_change)}; interrupting (watchdog)")
                if os.path.exists(DISK_FLAG) != disk_paused:
                    disk_paused = not disk_paused
                    subprocess.run(["docker", "pause" if disk_paused else "unpause", name], capture_output=True)
                    (clock.pause if disk_paused else clock.resume)()
                    log(self.rd, f"{tag}: disk {'critical: paused' if disk_paused else 'ok: resumed'}")
                if clock.left() <= 0 or self.stop_ev.is_set() or silent:
                    timed_out = clock.left() <= 0
                    subprocess.run(["docker", "kill", "--signal", "INT", name], capture_output=True)
                    try:
                        rc = p.wait(timeout=60)
                    except subprocess.TimeoutExpired:
                        subprocess.run(["docker", "kill", name], capture_output=True)
                        try:
                            rc = p.wait(timeout=60)
                        except subprocess.TimeoutExpired:
                            os.killpg(p.pid, signal.SIGKILL)
                            rc = p.wait()
                    break
        clock.stop()
        subprocess.run(["docker", "rm", "-f", name], capture_output=True)
        res = parse_stream(out_p)
        rate_limit = stream_rate_limit(out_p)   # this account's quota reading, before the stream is discarded
        with open(out_p, "w") as fo:      # the stream duplicates the session transcript; keep only the result
            json.dump(res, fo)
        if rate_limit:
            res["_rate_limit"] = rate_limit
        if silent:
            res.update(is_error=True, result="watchdog: the session produced no output for too long")
        res.update(_rc=rc, _timed_out=timed_out, _stopped=self.stop_ev.is_set() and not timed_out, _silent=silent,
                   _wall_s=round(time.time() - t0, 1), _tag=tag, _stderr=open(err_p, errors="replace").read()[-4000:])
        return res

    def drive(self, kind, base, ws, rec, prompt, clock, vols, tag, name, fork_from=None, effort=None, env_extra=None):
        """Run one prompt in session rec['sid'] until the agent ends its turn ('ended'), its budget runs out
        ('timeout'), the run stops ('stopped') or it keeps failing ('error'). fork_from: a session id, or an absolute
        path (inside the container) of a session transcript to fork from.

        Account switches: the transcript is checkpointed before another account first resumes it, and the switch is
        verified (same session ID, old transcript bytes intact, transcript grew) on the first successful segment.
        A failed check sets rec['switch_blocked'], which halts this session for good (a human must look) instead of
        retrying it under the new account."""
        attempts, reason, failed_at = 0, None, None
        effort = effort or CFG["agent"]["effort"]
        had_transcript = bool(rec.get("transcript_started")) or session_file(base, rec["sid"]) is not None
        while True:
            if rec.get("switch_blocked"):
                log(self.rd, f"{tag}: session {rec['sid']} is blocked after a failed account-switch check; "
                             f"not resuming it ({rec['switch_blocked'].get('why')})")
                return "error"
            self.wait_disk(tag)
            if self.stop_ev.is_set():
                return "stopped"
            if clock.left() < 30:
                return "timeout"
            sid = rec["sid"]
            exists = session_file(base, sid) is not None
            if had_transcript and not exists:
                log(self.rd, f"{tag}: session {sid} disappeared; refusing to start a fresh session")
                return "error"
            k = len(rec.setdefault("segments", []))
            account = self.accounts.acquire(tag)   # the tag names the agent (smoke pins)
            if account is None or self.stop_ev.is_set():
                return "stopped"
            args = ["--model", CFG["agent"]["model"], "--effort", effort, "--output-format", "stream-json", "--verbose",
                    "--dangerously-skip-permissions", "--strict-mcp-config"]
            if CFG["agent"]["disallowed_tools"]:
                args += ["--disallowedTools", ",".join(CFG["agent"]["disallowed_tools"])]
            if exists:
                # The real interruption: from the end of the failed segment to now (an instant switch is ~0 min).
                text = prompt if reason is None else P("after_limit.txt").format(
                    paused=fmt_s(time.time() - (failed_at or time.time())), reason=reason)
                args = ["-p", text] + args + ["--resume", sid]
            elif fork_from:
                args = ["-p", prompt] + args + ["--resume", fork_from, "--fork-session", "--session-id", sid]
            else:
                args = ["-p", prompt] + args + ["--session-id", sid]
            verified = rec.get("verified_account") or rec.get("last_account") or next(
                (s["account"] for s in reversed(rec.get("segments", [])) if s.get("account")),
                "old" if exists else None)
            checkpoint = rec.get("pending_checkpoint")
            if checkpoint and checkpoint.get("session_id") != sid:     # left from a session since rotated away
                rec.pop("pending_checkpoint", None)
                checkpoint = None
            if checkpoint is None and exists and verified and verified != account["id"]:
                checkpoint = self.checkpoint_switch(base, sid, f"{tag}-s{k}", verified, account["id"])
                rec["pending_checkpoint"] = checkpoint
            res = self.run_segment(kind, base, ws, args, clock, vols, f"{tag}-s{k}", name, account, env_extra)
            if res.get("_rate_limit"):
                self.accounts.observe(account["id"], res["_rate_limit"], "segment")
            rsid = res.get("session_id")
            successful = not res.get("is_error") and res["_rc"] == 0
            if rsid and rsid != sid and not session_file(base, sid) and session_file(base, rsid):
                rec.setdefault("sids", [sid]).append(rsid)
                rec["sid"] = rsid
            had_transcript |= session_file(base, rec["sid"]) is not None
            if had_transcript:
                rec["transcript_started"] = True
            rec["last_account"] = account["id"]
            seg = {"k": k, "sid": rec["sid"], "tag": res["_tag"], "wall_s": res["_wall_s"], "rc": res["_rc"],
                   "account": account["id"],
                   "timed_out": res["_timed_out"], "is_error": res.get("is_error"), "num_turns": res.get("num_turns"),
                   "total_cost_usd": res.get("total_cost_usd"), "usage": res.get("usage"), "end": now(),
                   "result": str(res.get("result", ""))[:1500]}
            rec["segments"].append(seg)
            rec["agent_s"] = round(clock.used, 1)
            if self.on_segment:
                self.on_segment(tag, seg)
            log(self.rd, f"{tag} segment {k}: rc={res['_rc']} timed_out={res['_timed_out']} wall={res['_wall_s']}s "
                         f"turns={res.get('num_turns')} is_error={res.get('is_error')} account={account['id']}")
            why = None
            if checkpoint:
                source_after = session_file(base, sid)
                if rsid and rsid != sid:
                    why = f"resume returned session {rsid}"
                elif not self.checkpoint_prefix_intact(base, checkpoint):
                    why = "the transcript before the switch changed"
                elif successful and (not source_after or os.path.getsize(source_after) <= checkpoint["bytes"]):
                    why = "a successful resume added nothing to the transcript"
                elif successful:
                    rec.pop("pending_checkpoint", None)
                    rec["verified_account"] = account["id"]
                    log(self.rd, f"{tag}: session {sid} verified on account {account['id']} after the switch")
            elif session_file(base, rec["sid"]):
                rec["verified_account"] = account["id"]
            if why:
                rec["switch_blocked"] = {"why": why, "account": account["id"], "at": now(),
                                         "checkpoint": (checkpoint or {}).get("path")}
                log(self.rd, f"{tag}: SWITCH CHECK FAILED for session {sid}: {why}; the session is halted "
                             f"(checkpoint {(checkpoint or {}).get('path')})")
                return "error"
            if res["_stopped"]:
                return "stopped"
            if res["_timed_out"]:
                return "timeout"
            if successful:
                return "ended"
            failed_at = time.time()
            text = str(res.get("result", "")) + "\n" + res["_stderr"]
            if is_auth_failure(text):
                self.accounts.mark_invalid(account["id"])
                log(self.rd, f"{tag}: account {account['id']} credential rejected; waiting for replacement or another account")
                reason = "credential rejected"
                continue
            kind_f = classify_failure(text)
            if kind_f == "limit":
                if is_quota_limit(text) or self.accounts.confirm_exhausted(account["id"]):
                    w = self.accounts.mark_exhausted(account["id"], text)
                    log(self.rd, f"{tag}: account {account['id']} exhausted; it resets in {fmt_s(w)}")
                    reason = "usage limit"
                    continue
                w = limit_wait_s(text)
                log(self.rd, f"{tag}: rate limit on account {account['id']}; waiting {fmt_s(w)}")
                self._sleep(w)
                reason = "rate limit"
                continue
            attempts += 1
            if kind_f == "overload" and attempts <= 12:
                w = min(900, 60 * 2 ** min(attempts, 4))
                log(self.rd, f"{tag}: service error; retrying in {w} s: {text[:200]!r}")
                self._sleep(w)
                reason = "service error"
                continue
            if attempts <= 3:
                log(self.rd, f"{tag}: error; retrying in 120 s: {text[:200]!r}")
                self._sleep(120)
                reason = "error"
                continue
            log(self.rd, f"{tag}: giving up after repeated errors: {text[:300]!r}")
            return "error"
