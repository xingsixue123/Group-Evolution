"""Run-local Claude subscription accounts: availability, quota and reset times for the account list.

Usage comes from the CLI's own `rate_limit_event` (stream-json output). It carries the
`anthropic-ratelimit-unified-*` response headers: for each window (five_hour, seven_day, ...) the fraction used and
the reset time, plus whether the request was allowed or rejected. It works with the one-year setup-tokens that the
agents use, so no browser login, token refresh or host Claude profile is involved. Two sources:
- every agent segment (passive, free): the harness reads the event from the segment's stream;
- a tiny Haiku probe through the pinned CLI, for accounts with no recent reading (an exhausted account is rejected
  before any tokens are used, and the rejection names its reset time).
The event is an undocumented CLI interface (verified on 2.1.304), so quota error messages remain the fallback.
Readings from real agent segments are authoritative: a Haiku probe cannot see a model-specific weekly limit.
No credential value is stored in this file or in auth_state.json.
"""
import json
import os
import re
import stat
import subprocess
import threading
import time

from common import CFG, LIMIT_POLL_S, SF, read_json, reset_wait_s, write_json

STRONG_QUOTA_RX = re.compile(r"usage limit|hit your (?:usage |weekly |session )?limit|"
                             r"out of (?:extra )?usage|weekly limit", re.I)
QUOTA_RX = re.compile(r"limit reached", re.I)
RATE_RX = re.compile(r"rate.?limit", re.I)
AUTH_RX = re.compile(r"\b401\b|unauthorized|invalid (?:oauth )?token|expired (?:oauth )?token|"
                     r"token has expired|invalid credentials|not logged in|please run /login|"
                     r"authentication (?:failed|error)|invalid api key", re.I)
ACCOUNT_ID_RX = re.compile(r"[a-z][a-z0-9_-]*\Z")
# smoke only: agent id -> account id (see Accounts.acquire)
SMOKE_PINS = (dict(x.split("=", 1) for x in os.environ.get("GEVO_SMOKE_PIN", "").split(",") if "=" in x)
              if os.environ.get("GEVO_SMOKE") else {})
USAGE_THRESHOLD_PCT = 98     # default per-account ceiling (config "max_pct"): no new segments at or above it
RESET_BUFFER_S = 180
PROBE_ACTIVE_S = 900         # the active account is also read from every segment; this covers quiet periods
PROBE_IDLE_S = 3600
PROBE_ERROR_S = 600          # after a failed probe, or to learn the exact reset of a guessed cooldown
PROBE_MIN_GAP_S = 60
PROBE_TIMEOUT_S = 120
PROBE_MODEL = "haiku"
PROBE_PROMPT = "Reply with the single word OK."
PROBE_DIR = os.path.join(SF, ".envs", "cache", "t82_quota_probe")   # gitignored; no credentials are written there


def _caps(value):
    """config "max_pct" is one ceiling for every window, or a dict per window, e.g. {"seven_day": 60,
    "five_hour": 99}; a window missing from the dict uses USAGE_THRESHOLD_PCT."""
    return {k: float(v) for k, v in value.items()} if isinstance(value, dict) else float(value)


def _iso_ts(value):
    """an ISO 8601 time with its UTC offset, as a Unix timestamp."""
    from datetime import datetime
    t = datetime.fromisoformat(value)
    if t.tzinfo is None:
        raise ValueError(f"max_pct_until needs a UTC offset: {value}")
    return t.timestamp()


def _rank(value):
    """config "prefer" is true (rank 1) or a rank (1 is picked first, then 2, ...); absent or false: not
    preferred."""
    if value is True:
        return 1
    if value is None or isinstance(value, bool):
        return None
    return int(value)


def is_quota_limit(message):
    """A subscription exhaustion message, not a transient 429/rate limit."""
    return bool(STRONG_QUOTA_RX.search(message)) or (bool(QUOTA_RX.search(message)) and
                                                    not bool(RATE_RX.search(message)))


def is_auth_failure(message):
    return bool(AUTH_RX.search(message))


def _epoch(value):
    try:
        v = float(value)
    except (TypeError, ValueError):
        return 0.0
    return v / 1000 if v > 1e12 else v


def _pct(value):
    """`utilization` is a fraction; above 1 means over the limit (1.08 is 108%, not 1.08%)."""
    return max(0.0, min(100.0, float(value) * 100))


def parse_rate_limit(info, t=None):
    """A usage snapshot from one `rate_limit_info` object: status, the binding window and its reset, and every
    window the response reported, as {"pct": 0-100, "reset_at": epoch seconds}."""
    t = time.time() if t is None else t
    buckets = {}
    for name, window in (info.get("unifiedWindows") or {}).items():
        if isinstance(window, dict) and window.get("utilization") is not None:
            try:
                buckets[name] = {"pct": _pct(window["utilization"]), "reset_at": _epoch(window.get("resetsAt"))}
            except (TypeError, ValueError):
                continue
    kind = info.get("rateLimitType")
    if kind and kind not in buckets and info.get("utilization") is not None:
        try:
            buckets[kind] = {"pct": _pct(info["utilization"]), "reset_at": _epoch(info.get("resetsAt"))}
        except (TypeError, ValueError):
            pass
    snap = {"checked_at": t, "status": info.get("status"), "limit_type": kind,
            "resets_at": _epoch(info.get("resetsAt")), "buckets": buckets}
    # "overage" = extra usage / usage credits (metered, billed), not a subscription window
    for key, name in (("overageStatus", "overage_status"), ("overageInUse", "overage_in_use"),
                      ("isUsingOverage", "using_overage")):
        if info.get(key) is not None:
            snap[name] = info[key]
    return snap


def last_rate_limit_event(stream_text_lines):
    """The last `rate_limit_info` in an iterable of stream-json lines, or None."""
    found = None
    for line in stream_text_lines:
        if '"rate_limit_event"' not in line:
            continue
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if isinstance(j, dict) and j.get("type") == "rate_limit_event" and isinstance(j.get("rate_limit_info"), dict):
            found = j["rate_limit_info"]
    return found


def stream_rate_limit(path):
    try:
        with open(path, errors="replace") as f:
            return last_rate_limit_event(f)
    except OSError:
        return None


def cli_probe(account_id, token_file, work_dir=None, timeout=PROBE_TIMEOUT_S):
    """One minimal request through the pinned CLI with this account's setup-token and a private config directory
    (never the host's). Returns {"info": rate_limit_info} | {"auth": True} | {"error": text}."""
    work_dir = work_dir or os.path.join(PROBE_DIR, account_id)
    home, cfg = os.path.join(work_dir, "home"), os.path.join(work_dir, "config")
    for p in (work_dir, home, cfg):
        os.makedirs(p, mode=0o700, exist_ok=True)
    cj = os.path.join(cfg, ".claude.json")
    if not os.path.exists(cj):
        with open(cj, "w") as f:
            json.dump({"hasCompletedOnboarding": True}, f)
        os.chmod(cj, 0o600)
    try:
        with open(token_file, encoding="utf-8") as f:
            token = f.read().strip()
    except OSError:
        return {"error": "token file unreadable"}
    if not token:
        return {"error": "token file empty"}
    env = {"PATH": "/usr/bin:/bin", "HOME": home, "CLAUDE_CONFIG_DIR": cfg, "LANG": "C.UTF-8", "TERM": "dumb",
           "DISABLE_AUTOUPDATER": "1", "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
           "CLAUDE_CODE_OAUTH_TOKEN": token}
    argv = [CFG["agent"]["claude_bin"], "-p", PROBE_PROMPT, "--model", PROBE_MODEL, "--output-format", "stream-json",
            "--verbose", "--no-session-persistence", "--tools", "", "--setting-sources", "", "--strict-mcp-config"]
    try:
        p = subprocess.run(argv, env=env, cwd=work_dir, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                           errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"error": "probe timed out"}
    except OSError as e:
        return {"error": f"probe could not start: {type(e).__name__}"}
    lines = p.stdout.splitlines()
    info = last_rate_limit_event(lines)
    if info:
        return {"info": info}
    result = ""
    for line in lines:
        if '"result"' in line:
            try:
                j = json.loads(line)
            except ValueError:
                continue
            if isinstance(j, dict) and j.get("type") == "result":
                result = str(j.get("result", ""))
    if is_auth_failure(result + "\n" + p.stderr[-2000:]):
        return {"auth": True}
    return {"error": "no rate-limit event in probe output"}


class AccountPool:
    """The account list of a run. acquire() never blocks on a probe: a background prober (start_prober) keeps the
    readings fresh, and agent segments report theirs through observe()."""

    def __init__(self, run_dir, stop_ev, probe=None):
        raw = CFG["agent"].get("oauth_accounts") or [
            {"id": "old", "token_file": CFG["agent"]["oauth_token_file"]}]
        ids = [a["id"] for a in raw]
        if len(ids) != len(set(ids)) or not all(ACCOUNT_ID_RX.fullmatch(i) for i in ids):
            raise ValueError("oauth_accounts needs unique, simple account IDs")
        self.accounts = {a["id"]: a["token_file"] for a in raw}
        self.max_pct = {a["id"]: _caps(a.get("max_pct", USAGE_THRESHOLD_PCT)) for a in raw}
        # config "max_pct_until" {"until": ISO time, "max_pct": number or dict} is the ceiling before that time;
        # from then on "max_pct" applies (e.g. no cap for the rest of this week, then 60 % of the weekly window).
        self.max_pct_until = {a["id"]: (_iso_ts(a["max_pct_until"]["until"]), _caps(a["max_pct_until"]["max_pct"]))
                              for a in raw if a.get("max_pct_until")}
        # Lower priority numbers are used first, and a usable account of a better tier takes over from the active
        # one (e.g. an account with only a five-hour window: its quota renews every few hours, so it goes first and
        # the run returns to it after each reset, saving the weekly accounts).
        self.priority = {a["id"]: int(a.get("priority", 1)) for a in raw}
        # "enabled": false keeps an account in the list (check_accounts.py still reads it) but the run never uses
        # or probes it, e.g. an account that bills usage credits ("overage") until its cost is approved.
        self.enabled = {a["id"]: a.get("enabled", True) is not False for a in raw}
        # "hold_s": when this account is exhausted and its known reset is at most hold_s away, accounts of a worse
        # priority are not started: sessions wait for it (a short wait is cheaper than burning a weekly account and
        # switching back, which costs every session its prompt cache twice).
        self.hold_s = {a["id"]: float(a.get("hold_s", 0)) for a in raw}
        # "prefer": true makes an account the first choice whenever the scheduler picks a new account (at
        # start, or when the active one is no longer usable), within its tier. Unlike a better priority it never
        # takes over from a usable active account, so no session loses its prompt cache to it. A number is a rank:
        # several preferred accounts are tried in rank order (true is rank 1). self.prefer holds the rank or None.
        self.prefer = {a["id"]: _rank(a.get("prefer")) for a in raw}
        self.order = ids
        self.stop_ev = stop_ev
        self.probe = probe or cli_probe
        self.path = os.path.join(run_dir, "auth_state.json")
        saved = read_json(self.path, {}) or {}
        # a fresh run starts on the first preferred enabled account (else, as before, the first listed one)
        self.active = saved.get("active") if saved.get("active") in self.accounts else min(
            (i for i in ids if self.prefer[i] is not None and self.enabled[i]),
            key=lambda i: (self.prefer[i], ids.index(i)), default=ids[0])
        self.cooldown = {i: float((saved.get("cooldown_until") or {}).get(i, 0)) for i in ids}
        self.exact = {i: bool((saved.get("cooldown_exact") or {}).get(i, True)) for i in ids}
        self.invalid = {i: (saved.get("invalid_tokens") or {}).get(i) for i in ids}
        self.usage = {i: (saved.get("usage") or {}).get(i, {}) for i in ids}
        for i in ids:      # readings of the earlier HTTP probe have another format; drop them
            if self.usage[i] and "status" not in self.usage[i]:
                self.usage[i] = {}
        self.last_probe = {i: 0.0 for i in ids}
        self.probe_locks = {i: threading.Lock() for i in ids}
        self.lock = threading.Lock()
        self.prober = None
        if not os.path.exists(self.path):
            self._save()

    # ------------------------------------------------------------------ state
    def _token_ready(self, account_id):
        if not self.enabled[account_id]:
            return False
        path = self.accounts[account_id]
        try:
            st = os.stat(path)
            if not (stat.S_ISREG(st.st_mode) and st.st_uid == os.getuid() and
                    not (st.st_mode & 0o077) and st.st_size > 0):
                return False
            fingerprint = [st.st_ino, st.st_mtime_ns, st.st_size]
            if self.invalid[account_id] == fingerprint:
                return False
            if self.invalid[account_id] is not None:
                self.invalid[account_id] = None
                self._save()
            return True
        except OSError:
            return False

    def _save(self):
        write_json(self.path, {"active": self.active, "cooldown_until": self.cooldown, "cooldown_exact": self.exact,
                               "invalid_tokens": self.invalid, "usage": self.usage,
                               "note": "usage from the CLI rate_limit_event (anthropic-ratelimit-unified-* headers); "
                                       "quota error messages are the fallback"})

    def _set_cooldown(self, account_id, until, exact):
        """An exact reset replaces a guessed one; otherwise the later deadline wins."""
        if until <= self.cooldown[account_id] and not (exact and not self.exact[account_id]):
            return
        self.cooldown[account_id], self.exact[account_id] = until, exact

    def _cap(self, account_id, window):
        """This account's ceiling for one window (config "max_pct": a number, or a dict per window; before the time
        in "max_pct_until", that entry's "max_pct" instead)."""
        early = self.max_pct_until.get(account_id)
        c = early[1] if early and time.time() < early[0] else self.max_pct[account_id]
        return c.get(window, float(USAGE_THRESHOLD_PCT)) if isinstance(c, dict) else c

    def _ready(self, account_id, t):
        return self._token_ready(account_id) and self.cooldown[account_id] <= t

    def _expiry(self, account_id, t):
        """When this account's unused quota expires: its weekly reset; for an account without a weekly window
        (five-hour only), its earliest reported reset; unknown last."""
        buckets = self.usage[account_id].get("buckets") or {}
        if "seven_day" in buckets:
            resets = [buckets["seven_day"].get("reset_at", 0)]
        else:
            resets = [b.get("reset_at", 0) for b in buckets.values()]
        resets = [r for r in resets if r > t]
        return min(resets) if resets else float("inf")

    def _used(self, account_id):
        buckets = self.usage[account_id].get("buckets") or {}
        return max((v["pct"] for v in buckets.values()), default=100.0)

    # ------------------------------------------------------------------ readings
    def observe(self, account_id, info, source="segment"):
        """Record one rate_limit_info reading; a rejection or a window at the ceiling sets the cooldown."""
        if not isinstance(info, dict) or account_id not in self.accounts:
            return
        with self.lock:
            t = time.time()
            snap = parse_rate_limit(info, t)
            snap["source"] = source
            self.usage[account_id] = snap
            if snap["status"] == "rejected":
                reset = snap["resets_at"] or max((b["reset_at"] for b in snap["buckets"].values()
                                                  if b["pct"] >= 100), default=0)
                if reset > t:
                    self._set_cooldown(account_id, reset + RESET_BUFFER_S, True)
                else:
                    self._set_cooldown(account_id, t + LIMIT_POLL_S, False)
            else:
                full = [b["reset_at"] for k, b in snap["buckets"].items()
                        if b["pct"] >= self._cap(account_id, k) and b["reset_at"] > t]
                if full:
                    self._set_cooldown(account_id, max(full) + RESET_BUFFER_S, True)
            self._save()

    def probe_now(self, account_id, force=False):
        """Run one probe for this account (outside the pool lock); concurrent callers share it."""
        with self.probe_locks[account_id]:
            if not force and time.time() - self.last_probe[account_id] < PROBE_MIN_GAP_S:
                return
            self.last_probe[account_id] = time.time()
            with self.lock:
                ready = self._token_ready(account_id)
            if not ready:
                return
            try:
                out = self.probe(account_id, self.accounts[account_id])
            except Exception as e:       # a probe must never take the run down
                out = {"error": f"probe failed: {type(e).__name__}"}
            if out.get("info"):
                self.observe(account_id, out["info"], "probe")
                return
            if out.get("auth"):
                self.mark_invalid(account_id)
            with self.lock:
                snap = dict(self.usage[account_id])
                snap.update(probe_error=out.get("error") or "credential rejected", probe_error_at=time.time())
                self.usage[account_id] = snap
                self._save()

    def _needs_probe(self, account_id, t):
        if not self._token_ready(account_id):
            return False
        snap = self.usage[account_id]
        age = t - max(snap.get("checked_at", 0), snap.get("probe_error_at", 0))
        if snap.get("probe_error_at", 0) > snap.get("checked_at", 0) and t - snap["probe_error_at"] < PROBE_ERROR_S:
            return False             # the last probe failed: back off
        if self.cooldown[account_id] > t:
            return not self.exact[account_id] and age >= PROBE_ERROR_S
        if self.cooldown[account_id] > 0 and snap.get("checked_at", 0) < self.cooldown[account_id]:
            return True              # a reset should have happened: confirm it
        if snap.get("probe_error_at", 0) > snap.get("checked_at", 0):
            return age >= PROBE_ERROR_S
        return age >= (PROBE_ACTIVE_S if account_id == self.active else PROBE_IDLE_S)

    def _prober_loop(self):
        while not self.stop_ev.is_set():
            for account_id in self.order:
                if self.stop_ev.is_set():
                    break
                with self.lock:
                    due = self._needs_probe(account_id, time.time())
                if due:
                    self.probe_now(account_id)
            self.stop_ev.wait(30)

    def start_prober(self, initial=True):
        """Read every account once before any session starts (in parallel; a saved state may be days old), then
        keep the readings fresh in the background."""
        if self.prober is not None:
            return
        if initial:
            workers = [threading.Thread(target=self.probe_now, args=(i, True), daemon=True) for i in self.order]
            for w in workers:
                w.start()
            for w in workers:
                w.join(PROBE_TIMEOUT_S + 10)
        self.prober = threading.Thread(target=self._prober_loop, daemon=True, name="quota-prober")
        self.prober.start()

    def summary(self):
        """One line per account for the run log (no credentials)."""
        with self.lock:
            t = time.time()
            out = []
            for i in self.order:
                snap = self.usage[i]
                b = ", ".join(f"{k} {v['pct']:.0f}%" for k, v in sorted((snap.get("buckets") or {}).items()))
                state = ("no usable token" if not self._token_ready(i) else
                         f"waits until {time.strftime('%m-%d %H:%M', time.localtime(self.cooldown[i]))}"
                         if self.cooldown[i] > t else "usable")
                out.append(f"{i}: {state}" + (f" ({b})" if b else "") +
                           (f" [probe: {snap['probe_error']}]" if snap.get("probe_error_at", 0) >
                            snap.get("checked_at", 0) else ""))
            return "; ".join(out)

    # ------------------------------------------------------------------ scheduling
    def _held(self, t):
        """Exhausted accounts whose exact reset is within their hold_s: they keep worse tiers from starting."""
        return [i for i in self.order if self.hold_s[i] > 0 and self._token_ready(i) and self.cooldown[i] > t
                and self.exact[i] and self.cooldown[i] - t <= self.hold_s[i]]

    def _choose(self, t):
        """(account to start a segment on now, or None; the time when that may change). Called under the lock.

        Only the best usable priority tier counts, minus tiers held back by a soon-resetting better account. In the
        tier, keep the active account while it is usable (a switch loses every session's prompt cache); otherwise
        take a preferred account (config "prefer"), then the account whose unused quota expires first (weekly
        reset; five-hour reset for an account without a weekly window), then the one with most headroom."""
        ready = [i for i in self.order if self._ready(i, t)]
        held = self._held(t)
        if held:
            bar = min(self.priority[i] for i in held)
            ready = [i for i in ready if self.priority[i] <= bar]
        if ready:
            tier = min(self.priority[i] for i in ready)
            ready = [i for i in ready if self.priority[i] == tier]
            if self.active in ready:
                return self.active, t
            # preferred accounts ("prefer") first, in rank order, then as before
            return min(ready, key=lambda i: (self.prefer[i] is None, self.prefer[i] or 0, self._expiry(i, t),
                                             self._used(i), self.order.index(i))), t
        if held:
            return None, min(self.cooldown[i] for i in held)
        future = [self.cooldown[i] for i in self.order if self._token_ready(i) and self.cooldown[i] > t]
        return None, (min(future) if future else None)

    def acquire(self, tag=None):
        """Wait for an account a segment may start on (see _choose) and return it. Smoke only: GEVO_SMOKE_PIN
        ("A01=old,A02=default") pins every session of an agent (its tag starts with the agent id) to one account,
        which it then uses until that account is exhausted."""
        pin = SMOKE_PINS.get(str(tag or "").split("-")[0])
        while not self.stop_ev.is_set():
            with self.lock:
                t = time.time()
                if pin:
                    if self._ready(pin, t):
                        return {"id": pin, "token_file": self.accounts[pin]}
                    chosen, wake = None, (self.cooldown.get(pin) or t + 60)
                else:
                    chosen, wake = self._choose(t)
                if chosen:
                    if chosen != self.active:
                        self.active = chosen
                        self._save()
                    return {"id": chosen, "token_file": self.accounts[chosen]}
                delay = min(15, max(0.1, wake - t)) if wake else 15
            self.stop_ev.wait(delay)
        return None

    def has_ready(self):
        """Whether a segment could start now (cheap: no probe)."""
        with self.lock:
            return self._choose(time.time())[0] is not None

    def next_reset(self):
        """When a segment may next start (a held account's reset, else the earliest cooldown end), or None."""
        with self.lock:
            t = time.time()
            chosen, wake = self._choose(t)
            return None if chosen else wake

    def waiting_for(self):
        """Why no segment can start: 'hold <ids>' or 'limits'."""
        with self.lock:
            held = self._held(time.time())
            return f"hold for {', '.join(held)}" if held else "all usable accounts at their limit"

    def mark_exhausted(self, account_id, message):
        """A segment ended on a quota error. The reset time comes from this segment's rate_limit_event if it was a
        rejection, else from the message; a guess (15 min) is refined by the prober. Returns seconds to wait."""
        parsed = reset_wait_s(message)
        with self.lock:
            t = time.time()
            snap = self.usage[account_id]
            if (snap.get("status") == "rejected" and t - snap.get("checked_at", 0) <= 600
                    and snap.get("resets_at", 0) > t):
                until, exact = snap["resets_at"] + RESET_BUFFER_S, True
            elif parsed is not None:
                until, exact = t + parsed, True
            else:
                until, exact = t + LIMIT_POLL_S, False
            self._set_cooldown(account_id, until, exact)
            self._save()
            return max(0.0, self.cooldown[account_id] - t)

    def confirm_exhausted(self, account_id):
        """For an ambiguous HTTP 429: a subscription limit only if a fresh reading says so."""
        def verdict():
            with self.lock:
                snap = self.usage[account_id]
                if time.time() - snap.get("checked_at", 0) > 120:
                    return None
                return snap.get("status") == "rejected" or any(
                    b["pct"] >= self._cap(account_id, k) for k, b in (snap.get("buckets") or {}).items())
        v = verdict()
        if v is None:
            self.probe_now(account_id)
            v = verdict()
        return bool(v)

    def mark_invalid(self, account_id):
        """Skip a rejected token until its file is replaced; never retry it in a loop."""
        with self.lock:
            try:
                st = os.stat(self.accounts[account_id])
            except OSError:
                return
            self.invalid[account_id] = [st.st_ino, st.st_mtime_ns, st.st_size]
            self._save()
