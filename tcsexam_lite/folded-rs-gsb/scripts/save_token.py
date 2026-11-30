#!/usr/bin/env python3
"""Save a `claude setup-token` token for account <id> without echoing it: scripts/py.sh save_token.py <id> [--replace]

Paste the token (a terminal may wrap it over two lines; that is fine), then press Enter on an empty line.
Writes __GE_ROOT__/.envs/secrets/claude_oauth_token_<id> (owner only, 0600; .envs/ is gitignored).
Prints only the length and prefix, never the token."""
import os
import re
import sys
import termios

from accounts import ACCOUNT_ID_RX
from common import SF

TOKEN_RX = re.compile(r"sk-ant-oat\d\d-[A-Za-z0-9_-]{60,300}\Z")

args = [a for a in sys.argv[1:] if not a.startswith("--")]
if len(args) != 1 or not ACCOUNT_ID_RX.fullmatch(args[0]):
    sys.exit("usage: scripts/py.sh save_token.py <id>   (id: lowercase letters, digits, - or _)")
directory = next((a.split("=", 1)[1] for a in sys.argv[1:] if a.startswith("--dir=")),   # --dir=: tests only
                 os.path.join(SF, ".envs", "secrets"))
dest = os.path.join(directory, f"claude_oauth_token_{args[0]}")
if os.path.exists(dest) and "--replace" not in sys.argv:
    sys.exit(f"{dest} exists; add --replace to overwrite it")

fd = sys.stdin.fileno()
lines = []
old = termios.tcgetattr(fd) if os.isatty(fd) else None
print("Paste the token, then press Enter on an empty line (input is hidden):", file=sys.stderr)
try:
    if old:
        new = termios.tcgetattr(fd)
        new[3] &= ~termios.ECHO
        termios.tcsetattr(fd, termios.TCSADRAIN, new)
    while True:
        line = sys.stdin.readline()
        if not line:                      # EOF
            break
        if not line.strip():
            if lines:
                break
            continue
        lines.append(line)
finally:
    if old:
        termios.tcsetattr(fd, termios.TCSADRAIN, old)

token = re.sub(r"\s+", "", "".join(lines))
if not TOKEN_RX.fullmatch(token):
    sys.exit(f"that does not look like a setup-token (got {len(token)} characters, "
             f"prefix {token[:10]!r}); nothing was saved")
os.makedirs(os.path.dirname(dest), mode=0o700, exist_ok=True)
tmp = dest + ".tmp"
fh = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
with os.fdopen(fh, "w") as f:
    f.write(token)
os.chmod(tmp, 0o600)
os.replace(tmp, dest)
print(f"saved {len(token)} characters ({token[:13]}…) to {dest}, mode 0600", file=sys.stderr)
