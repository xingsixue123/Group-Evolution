"""Shared paths, config and helpers for this harness. Standard library only.
"""
import contextlib, fcntl, hashlib, json, os, re, stat, threading, time
from datetime import datetime, timedelta

C = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SF = "__GE_ROOT__"
CFG = json.load(open(os.path.join(C, "config.json")))
RUNS = os.path.join(C, "runs")
ARCHIVE = os.path.join(C, "archive")
HIDDEN = os.path.join(C, "evals", "hidden")
# Smoke tests (GEVO_SMOKE=1): a cheap model, few agents, small budgets; outputs under smoke/.
if os.environ.get("GEVO_SMOKE"):
    CFG["agent"].update(model=os.environ.get("GEVO_SMOKE_MODEL", "haiku"),
                        effort=os.environ.get("GEVO_SMOKE_EFFORT", "low"),           # behaviour smoke
                        context_1m=os.environ.get("GEVO_SMOKE_CONTEXT1M", "0") == "1")
    if os.environ.get("GEVO_SMOKE_ACCOUNT"):   # the smoke uses only these accounts: config ids first,
        _known = {x["id"]: x for x in CFG["agent"].get("oauth_accounts") or []}   # else token-file suffixes
        CFG["agent"]["oauth_accounts"] = [
            dict(_known[x], priority=1, prefer=1,
                 **({"max_pct": int(os.environ["GEVO_SMOKE_MAX_PCT"])} if os.environ.get("GEVO_SMOKE_MAX_PCT") else {}))
            if x in _known else
            {"id": x, "token_file": os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(C))), ".envs",
                                                 "secrets", f"claude_oauth_token_{x}"),
             "max_pct": 99, "priority": 1, "prefer": 1}
            for x in os.environ["GEVO_SMOKE_ACCOUNT"].split(",") if x]
    if os.environ.get("GEVO_SMOKE_DEADLINE_S"):   # a short run that also exercises the deadline
        CFG["deadline_s"] = int(os.environ["GEVO_SMOKE_DEADLINE_S"])
    CFG["n_agents"] = int(os.environ.get("GEVO_SMOKE_AGENTS", "10"))
    CFG["budgets"].update({k: min(v, 900) for k, v in CFG["budgets"].items()})
    CFG["review"]["reviewers"] = min(CFG["review"]["reviewers"], CFG["n_agents"] - 1)
    CFG["review"].update(drought_rejections=int(os.environ.get("GEVO_SMOKE_DROUGHT", "2")), revival_k=1)
    CFG["plateau"].update(nonmerge_prompt=2, stall_review_after=3, stall_review_every=2)
    CFG["quiet_wakeup_s"] = 300
    CFG["info_wake_s"] = 60
    CFG["herding"].update(window=4, min_tagged=4, max_distinct=1, cooldown=4)
    # maxcut (harness tests only, never set in a run): JSON objects merged into the config blocks "challenge",
    # "lab" and "testpool", e.g. GEVO_SMOKE_CHALLENGE='{"seconds": 4, "max_n": 24, "env": {"MAXCUT_SECONDS": "2"}}'
    # ("env" is a test-only key: extra environment of both runs of a challenge pair; a run never has one).
    for _k in ("challenge", "lab", "testpool"):
        if os.environ.get(f"GEVO_SMOKE_{_k.upper()}") and CFG.get(_k) is not None:
            CFG[_k].update(json.loads(os.environ[f"GEVO_SMOKE_{_k.upper()}"]))
    RUNS, ARCHIVE, HIDDEN = (os.path.join(C, "smoke", d) for d in ("runs", "archive", "hidden"))
LOGS = os.path.join(C, "logs")
PROMPTS = os.path.join(C, "prompts")
TOOLS = os.path.join(C, "agent_tools")
MODE = os.environ.get("GEVO_MODE") or CFG.get("mode", "group")
CFG["mode"] = MODE
MATERIALS = os.path.join(C, "materials" if MODE == "group" else f"materials_{MODE}")
AUDITOR_MATERIALS = os.path.join(C, "auditor_materials")
POOL_TEMPLATE = os.path.join(C, "image", "pool")
CHECK_DIR = os.path.join(C, "image", "check")

LIMIT_RX = re.compile(
    r"usage limit|limit reached|hit your (usage |weekly |session )?limit|out of (extra )?usage|rate.?limit"
    r"|resets? (at |in |on )?\d|exceeded your|\b429\b", re.I)
OVERLOAD_RX = re.compile(r"overloaded|\b529\b|\b50[0234]\b|internal server error|api error|connection (error|reset)",
                         re.I)
EPOCH_RX = re.compile(r"\|(\d{10})\b")
CLOCK_RX = re.compile(r"resets?\s+(?:at\s+)?(\d{1,2})(?::(\d{2}))?\s*(am|pm)?(?:\s*\(([^)]+)\))?", re.I)
# Weekly limits name a date: "You've hit your weekly limit · resets Nov 7, 7am (America/Indiana/Indianapolis)"
DATE_RX = re.compile(r"resets?\s+(?:on\s+)?([A-Za-z]{3,9})\.?\s+(\d{1,2})(?:st|nd|rd|th)?,?\s+(?:at\s+)?"
                     r"(\d{1,2})(?::(\d{2}))?\s*(am|pm)?(?:\s*\(([^)]+)\))?", re.I)
MONTHS = {m: i for i, m in enumerate(("jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov",
                                      "dec"), 1)}
LIMIT_POLL_S = 900

_log_lock = threading.Lock()


def prune_lake_setup_cache(workspace):
    """Remove Lake's per-module `.setup.json` files (under `.lake/build/ir/`) from a workspace whose builds have all
    exited. Lake writes one, about 5 MB, for every module it compiles and only `lean` reads it during that compile,
    so it is regenerated whenever a module is rebuilt. Sources, compiled modules (.olean/.ilean/.c), traces, evidence
    and session data are kept. Never follows a symlink, so an agent-controlled path cannot lead outside the workspace.
    No model or agent is involved."""
    result = {"files": 0, "bytes": 0, "errors": []}
    root = os.path.abspath(workspace)
    for part in (".lake", "build", "ir"):
        root = os.path.join(root, part)
        if os.path.islink(root) or not os.path.isdir(root):
            return result
    for directory, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [d for d in dirs if not os.path.islink(os.path.join(directory, d))]
        for name in files:
            if not name.endswith(".setup.json"):
                continue
            path = os.path.join(directory, name)
            try:
                info = os.lstat(path)
                if not stat.S_ISREG(info.st_mode):
                    continue
                os.unlink(path)
                result["files"] += 1
                result["bytes"] += info.st_size
            except FileNotFoundError:
                pass
            except OSError as error:
                result["errors"].append(f"{path}: {error}")
    return result


def run_dir(run):
    return os.path.join(RUNS, f"r{run}")


def now():
    return datetime.now().isoformat(timespec="seconds")


def log(rd, msg):
    line = f"[{now()}] {msg}"
    with _log_lock:
        print(line, flush=True)
        with open(os.path.join(rd, "job.log"), "a") as o:
            o.write(line + "\n")


def read_json(p, default=None):
    try:
        return json.load(open(p))
    except (OSError, ValueError):
        return default


def write_json(p, obj):
    tmp = f"{p}.tmp{os.getpid()}.{threading.get_ident()}"
    with open(tmp, "w") as o:
        json.dump(obj, o, indent=1, sort_keys=True)
    os.replace(tmp, p)


def write_text(p, text):
    tmp = f"{p}.tmp{os.getpid()}.{threading.get_ident()}"
    with open(tmp, "w") as o:
        o.write(text)
    os.replace(tmp, p)


def append_jsonl(p, obj):
    with _log_lock:
        with open(p, "a") as o:
            o.write(json.dumps(obj, sort_keys=True) + "\n")


def sha256(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


@contextlib.contextmanager
def flock(path):
    with open(path, "a") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lk, fcntl.LOCK_UN)


def classify_failure(text):
    """'limit' (usage/rate limit: wait for the reset), 'overload' (transient: back off) or 'other'."""
    if LIMIT_RX.search(text):
        return "limit"
    if OVERLOAD_RX.search(text):
        return "overload"
    return "other"


def _hour24(hour, ampm):
    ampm = (ampm or "").lower()
    if ampm == "pm" and hour < 12:
        return hour + 12
    if ampm == "am" and hour == 12:
        return 0
    return hour


def _zone(tz):
    try:
        from zoneinfo import ZoneInfo
        return ZoneInfo(tz) if tz else None
    except Exception:
        return None


def reset_wait_s(text):
    """Seconds until the usage limit resets (plus 3 min), from the CLI message; None when no time can be parsed."""
    m = EPOCH_RX.search(text)
    if m and int(m.group(1)) > time.time():
        return int(m.group(1)) - time.time() + 180
    m = DATE_RX.search(text)
    if m and m.group(1)[:3].lower() in MONTHS:
        month, day = MONTHS[m.group(1)[:3].lower()], int(m.group(2))
        hour, minute, zone = _hour24(int(m.group(3)), m.group(5)), int(m.group(4) or 0), _zone(m.group(6))
        cur = datetime.now(zone) if zone else datetime.now()
        try:
            target = cur.replace(month=month, day=day, hour=hour, minute=minute, second=0, microsecond=0)
            if target < cur - timedelta(days=1):
                target = target.replace(year=cur.year + 1)
        except ValueError:
            target = None
        if target is not None:
            wait = (target - cur).total_seconds() + 180
            if 0 < wait < 9 * 24 * 3600:
                return wait
    m = CLOCK_RX.search(text)
    if m:
        hour, minute, zone = _hour24(int(m.group(1)), m.group(3)), int(m.group(2) or 0), _zone(m.group(4))
        cur = datetime.now(zone) if zone else datetime.now()
        if 0 <= hour < 24 and 0 <= minute < 60:
            target = cur.replace(hour=hour, minute=minute, second=0, microsecond=0)
            if target <= cur:
                target += timedelta(days=1)
            wait = (target - cur).total_seconds() + 180
            if wait < 8 * 24 * 3600:
                return wait
    return None


def limit_wait_s(text):
    """Seconds until the usage limit resets, from the CLI message; LIMIT_POLL_S when no time can be parsed."""
    w = reset_wait_s(text)
    return LIMIT_POLL_S if w is None else w


def fmt_s(s):
    s = int(max(0, s))
    return f"{s // 3600} h {(s % 3600) // 60} min" if s >= 3600 else f"{s // 60} min"


def pr_id(n):
    return f"P{n:04d}"
