"""Docker containers for the group: agents' main sessions, their side sessions (reviews, rebuttals), one-off
helper sessions (stall review), the pool gate (offline build + trusted check) and evidence checks.

All use the Lean image of config "image": Lean v4.36.0-rc2 with LML@0dc41a5 and Mathlib
prebuilt under /opt/proj; the entry script links /workspace/.lake/packages to the prebuilt packages.

Claude containers (token mode only: a private ~/.claude per account, container kind and agent; all accounts share
the same local session transcripts. The user's real ~/.claude is never mounted):
- /workspace: main = the agent's private workspace (a copy of the pool plus its drafts); side = a throw-away review
  workspace (pool at HEAD + the PR under review + Evidence/).
- /materials (ro): BRIEF, protocol, public rules, checklist, paper.
- /opt/claude/claude (ro): the pinned CLI. /opt/tools (ro): agent tools, the guard hook, the inbox hook.
- /opt/broker/req (rw) and /opt/broker/out (ro): requests to the harness and its answers; out/inbox/ holds messages.
  /opt/broker/mark (rw, main sessions): the inbox hook's record of delivered messages (outside req/, which the
  harness consumes).
- /check (ro): the trusted checker, so agents can run the same checks the gate runs.
- Network: main containers are online through the logging proxy; side and helper containers use the Anthropic-only
  network (they build other agents' code).
"""
import json, os, shutil, subprocess

from common import C, CFG, CHECK_DIR, MATERIALS, TOOLS
import cpulayout

IMG = CFG["image"]


def settings(kind):
    guard = {"type": "command", "command": "python3 /opt/tools/guard.py"}
    hooks = {"PreToolUse": [{"matcher": "Bash|Read|Edit|MultiEdit|Write|Grep|Glob|NotebookEdit", "hooks": [guard]}]}
    if CFG["network"].get("mitm"):   # WebSearch runs server-side, outside every proxy (all sessions)
        hooks["PreToolUse"].append({"matcher": "WebSearch", "hooks": [{
            "type": "command", "command": "python3 /opt/tools/search_guard.py", "onFailure": "block"}]})
    if kind == "main":  # messages from the harness, delivered next to tool results while the agent works
        hooks["PostToolUse"] = [{"matcher": "*", "hooks": [{"type": "command",
                                                            "command": "python3 /opt/tools/inbox_hook.py"}]}]
    return {"cleanupPeriodDays": 3650, "autoMemoryEnabled": False, "hooks": hooks}


def prepare_home(base, kind, account_id):
    """Separate account settings from shared session transcripts; keep old paths intact."""
    legacy = account_id == "old"
    root = base if legacy else os.path.join(base, "accounts", account_id)
    home = os.path.join(root, "home")
    cd = os.path.join(root, "claude")
    projects = projects_dir(base)
    os.makedirs(home, exist_ok=True)
    os.makedirs(os.path.join(cd, "projects"), exist_ok=True)
    os.makedirs(projects, exist_ok=True)
    cj = os.path.join(home, ".claude.json")
    if not os.path.exists(cj):   # nothing is read from the host's Claude profile; the token file is the identity
        json.dump({"hasCompletedOnboarding": True, "oauthAccount": {}}, open(cj, "w"))
        os.chmod(cj, 0o600)
    sp = os.path.join(cd, "settings.json")
    if os.path.isdir(sp):
        shutil.rmtree(sp)
    json.dump(settings(kind), open(sp, "w"))
    return home, cd, projects


def projects_dir(base):
    return os.path.join(base, "claude", "projects")


_ids = {}


def identity_files(base_dir):
    out = {}
    for f in ("passwd", "group"):
        p = os.path.join(base_dir, f"etc_{f}")
        if not os.path.exists(p):
            if f not in _ids:
                _ids[f] = subprocess.run(["docker", "run", "--rm", "--network", "none", "--entrypoint", "cat", IMG,
                                          f"/etc/{f}"], capture_output=True, text=True, check=True).stdout
            uid, gid = os.getuid(), os.getgid()
            extra = (f"agent:x:{uid}:{gid}:agent:/home/agent:/bin/bash\n" if f == "passwd" else f"agent:x:{gid}:\n")
            open(p, "w").write(_ids[f].rstrip("\n") + "\n" + extra)
        out[f] = p
    return out


def _base_env():
    return {"HOME": "/home/agent", "USER": "agent", "LOGNAME": "agent", "SHELL": "/bin/bash", "LANG": "C.UTF-8",
            "TERM": "dumb", "ELAN_HOME": "/opt/elan",
            "PATH": "/opt/tools:/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"}


def agent_command(kind, base, name, workspace, claude_args, account, extra_vols=(), env_extra=None):
    """argv for `docker run ... claude <claude_args>`. kind: 'main' | 'side' | 'helper'."""
    home, cd, projects = prepare_home(base, kind, account["id"])
    ids = identity_files(os.path.dirname(base))
    net = CFG["network"] if kind == "main" else CFG["audit_network"]
    proxy = f"http://{net['proxy_container']}:{net['port']}"
    env = _base_env()
    env.update({"DISABLE_AUTOUPDATER": "1", "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
                "HTTPS_PROXY": proxy, "https_proxy": proxy, "HTTP_PROXY": proxy, "http_proxy": proxy,
                "NO_PROXY": "localhost,127.0.0.1", "no_proxy": "localhost,127.0.0.1",
                "BASH_DEFAULT_TIMEOUT_MS": "600000", "BASH_MAX_TIMEOUT_MS": "7200000",
                "GEVO_KIND": kind, "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1",
                "GEVO_NOTES_CAP": str(CFG.get("notes_cap_bytes", 49152))})
    if CFG["agent"].get("autocompact_window"):
        env["CLAUDE_CODE_AUTO_COMPACT_WINDOW"] = str(CFG["agent"]["autocompact_window"])
    if not CFG["agent"].get("context_1m", True):
        env["CLAUDE_CODE_DISABLE_1M_CONTEXT"] = "1"
    # the host's time zone (the image's is UTC), so `date` in a session agrees with
    # the deadline in /workspace/CLAUDE.md and the times of the harness messages (host local time)
    _lt = os.path.realpath("/etc/localtime")
    env["TZ"] = _lt.split("/zoneinfo/", 1)[1] if "/zoneinfo/" in _lt else "UTC"
    env.update(env_extra or {})
    vols = [(CFG["agent"]["claude_bin"], "/opt/claude/claude", "ro"),
            (ids["passwd"], "/etc/passwd", "ro"), (ids["group"], "/etc/group", "ro"),
            (home, "/home/agent", "rw"), (cd, "/home/agent/.claude", "rw"),
            (TOOLS, "/opt/tools", "ro"), (MATERIALS, "/materials", "ro"), (CHECK_DIR, "/check", "ro"),
            (workspace, "/workspace", "rw"),
            (account["token_file"], "/opt/claude/oauth-token", "ro")] + list(extra_vols)
    if account["id"] != "old":
        vols.append((projects, "/home/agent/.claude/projects", "rw"))
    if kind == "main" and net.get("mitm"):   # trust this experiment's proxy CA (scripts/net.sh)
        vols.append((os.path.join(C, "logs", "mitm", "ca"), "/opt/mitm", "ro"))
        for k in ("SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE", "GIT_SSL_CAINFO"):
            env[k] = "/opt/mitm/bundle.pem"
        env["NODE_EXTRA_CA_CERTS"] = "/opt/mitm/ca-cert.pem"
    res = CFG["resources"][kind]
    argv = ["docker", "run", "--rm", "--name", name, "--network", net["name"], "--hostname", "sandbox",
            "--user", f"{os.getuid()}:{os.getgid()}", "--cpus", str(res["cpus"]), "--memory", res["memory"],
            "--pids-limit", "8192", "--workdir", "/workspace", "--init"]
    if cpulayout.for_container(name):   # solver tasks: the container's own cores
        argv += ["--cpuset-cpus", cpulayout.for_container(name)]
    for k, v in env.items():
        argv += ["-e", f"{k}={v}"]
    for src, dst, mode in vols:
        argv += ["-v", f"{src}:{dst}:{mode}"]
    return argv + [IMG, "python3", "/opt/tools/exec_claude.py"] + claude_args


def gate_command(name, workspace, shell_cmd, workspace_ro=False, check=True, memory=None):
    """argv for an offline container with a read-only root running `bash -c shell_cmd` in /workspace.
    With workspace_ro the image's entry script is bypassed (the host has prepared .lake already).
    memory: a larger limit for the gate's retry of an out-of-memory build (config "big_memory")."""
    env = _base_env()
    env["HOME"] = "/tmp"
    res = CFG["resources"]["gate"]
    argv = ["docker", "run", "--rm", "--name", name, "--network", "none", "--hostname", "gate",
            "--read-only", "--tmpfs", "/tmp:rw,exec,size=8g",
            "--user", f"{os.getuid()}:{os.getgid()}", "--cpus", str(res["cpus"]), "--memory", memory or res["memory"],
            "--pids-limit", "4096", "--workdir", "/workspace", "--init"]
    if cpulayout.for_container(name):   # solver tasks: the shared cores, never the self-test cores
        argv += ["--cpuset-cpus", cpulayout.for_container(name)]
    for k, v in env.items():
        argv += ["-e", f"{k}={v}"]
    argv += ["-v", f"{workspace}:/workspace:{'ro' if workspace_ro else 'rw'}"]
    if workspace_ro:  # Lake writes its configuration cache here
        # docker needs the mount point; a project without dependencies (ex-c3c4: no Mathlib) has no
        # .lake/config after its build, and the container would not start at all
        os.makedirs(os.path.join(workspace, ".lake", "config"), exist_ok=True)
        argv += ["--tmpfs", "/workspace/.lake/config:rw,size=256m,mode=1777"]
    if check:
        argv += ["-v", f"{CHECK_DIR}:/check:ro"]
    if workspace_ro:
        argv += ["--entrypoint", "bash", IMG, "-c", shell_cmd]
    else:
        argv += [IMG, "bash", "-c", shell_cmd]
    return argv


def docker_run(argv, timeout, name):
    try:
        p = subprocess.run(argv, capture_output=True, text=True, errors="replace", timeout=timeout)
        return p.stdout + p.stderr, p.returncode, False
    except subprocess.TimeoutExpired as e:
        subprocess.run(["docker", "kill", name], capture_output=True)
        out = e.stdout.decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        return out, -9, True
