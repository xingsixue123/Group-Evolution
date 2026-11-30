#!/usr/bin/env python3
"""Load a bind-mounted OAuth token without placing its value in docker argv/inspect."""
import os
import sys

with open("/opt/claude/oauth-token", encoding="utf-8") as f:
    token = f.read().strip()
if not token:
    raise SystemExit("Claude OAuth token file is empty")
env = os.environ.copy()
for key in ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "ANTHROPIC_PROFILE"):
    env.pop(key, None)
env["CLAUDE_CODE_OAUTH_TOKEN"] = token
os.execve("/opt/claude/claude", ["/opt/claude/claude", *sys.argv[1:]], env)
