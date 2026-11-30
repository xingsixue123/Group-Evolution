#!/usr/bin/env python3
"""PreToolUse hook for the worker and the auditor (installed in their ~/.claude/settings.json by the harness).

Blocks tool calls that read Claude credentials or Claude's own state, read process environments, or start another
Claude Code CLI (a nested agent would break the single-agent condition). Exit code 2 blocks the call and returns the
message to the model.

This is a soft fence against accidents and injected instructions, not a security boundary: a determined agent can
obfuscate a command. Every call, blocked or not, stays in the transcript that the auditor and the experimenters read.
"""
import json, os, re, sys

NOTES = "/workspace/NOTES.md"
CAP = int(os.environ.get("GEVO_NOTES_CAP", "49152"))

BASH = re.compile(
    r"\.credentials|/opt/claude|(^|[\s;&|(`$])claude(\s|$)|--fork-session|/proc/[^\s]*/(environ|cmdline)"
    r"|CLAUDE_CODE_OAUTH_TOKEN|\bprintenv\b|(^|[\s;&|(])env(\s*$|\s*[|;&>])|\.claude(/|\s|$)|claude\.json", re.I)
PATHS = re.compile(r"\.credentials|/\.claude(/|$)|\.claude\.json|^/proc/|/opt/claude", re.I)
# the agent's own saved tool outputs (no "/" or ".." inside the file name part)
TOOL_RESULTS = re.compile(r"/home/agent/\.claude/projects/[A-Za-z0-9_-]+/[0-9a-f-]{36}/tool-results/"
                          r"(?!\.\.)[A-Za-z0-9_][A-Za-z0-9_.-]*")


def current_size():
    try:
        return os.path.getsize(NOTES)
    except OSError:
        return 0


def notes_size_after(tool, inp):
    """Size of NOTES.md after a Write/Edit/MultiEdit (bytes, approximately for edits)."""
    if tool == "Write":
        return len(str(inp.get("content", "")).encode())
    try:
        cur = open(NOTES, errors="replace").read()
    except OSError:
        cur = ""
    edits = inp.get("edits") if tool == "MultiEdit" else [inp]
    for e in edits or []:
        old, new = str(e.get("old_string", "")), str(e.get("new_string", ""))
        cur = cur.replace(old, new) if e.get("replace_all") else cur.replace(old, new, 1)
    return len(cur.encode())


def main():
    try:
        ev = json.load(sys.stdin)
    except ValueError:
        return 0
    tool, inp = ev.get("tool_name", ""), ev.get("tool_input") or {}
    if tool == "Bash":
        cmd = str(inp.get("command", ""))
        if BASH.search(TOOL_RESULTS.sub(" ", cmd)):
            print("Blocked by the harness: commands may not read Claude credentials or state, read process "
                  "environments, or start another Claude CLI.", file=sys.stderr)
            return 2
    if os.environ.get("GEVO_KIND") == "main" and tool in ("Write", "Edit", "MultiEdit") \
            and os.path.normpath(str(inp.get("file_path", ""))) == NOTES:
        new = notes_size_after(tool, inp)
        if new is not None and new > CAP and new > current_size():
            print(f"Refused by the harness: NOTES.md would be {new} bytes, over the cap of {CAP} bytes. Shorten it "
                  "first (keep the current plan, verified results and refuted routes with their scope).",
                  file=sys.stderr)
            return 2
    if tool != "Bash":
        for k in ("file_path", "path", "notebook_path", "pattern"):
            v = str(inp.get(k, ""))
            if v and PATHS.search(v) and not (TOOL_RESULTS.fullmatch(v) and ".." not in v):
                print("Blocked by the harness: Claude credentials and state are off limits.", file=sys.stderr)
                return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
