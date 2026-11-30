#!/usr/bin/env python3
"""Live quota check of every account in config "oauth_accounts"; never prints credential values.

Each account gets one tiny Haiku request through the pinned CLI with its own setup-token and a private config
directory (the host's Claude login is not involved). An exhausted account is rejected before any tokens are used.
Run from compose: scripts/py.sh check_accounts.py
"""
import os
import stat
import sys
from datetime import datetime

from accounts import cli_probe, parse_rate_limit
from common import CFG


def when(epoch):
    return datetime.fromtimestamp(epoch).astimezone().strftime("%Y-%m-%d %H:%M %Z") if epoch else "unknown"


for account in CFG["agent"]["oauth_accounts"]:
    label = f"{account['id']} ({account.get('email', 'unlabeled')}, priority {account.get('priority', 1)})"
    if account.get("enabled", True) is False and "--all" not in sys.argv:
        print(f"{label}: disabled, not checked (--all checks it; a check is a real request)"
              + (f" - {account['note']}" if account.get("note") else ""))
        continue
    token_path = account["token_file"]
    try:
        st = os.stat(token_path)
        ready = stat.S_ISREG(st.st_mode) and st.st_uid == os.getuid() and not (st.st_mode & 0o077) and st.st_size > 0
    except OSError:
        ready = False
    if not ready:
        print(f"{label}: setup-token missing or unsafe (must be a non-empty 0600 file)")
        continue
    out = cli_probe(account["id"], token_path)
    if out.get("auth"):
        print(f"{label}: setup-token rejected (expired or revoked); replace the file")
        continue
    if not out.get("info"):
        print(f"{label}: no reading ({out.get('error')})")
        continue
    snap = parse_rate_limit(out["info"])
    print(f"{label}: {snap['status']}" + (f" ({snap['limit_type']} limit, resets {when(snap['resets_at'])})"
                                          if snap["status"] == "rejected" else ""))
    for name, bucket in sorted(snap["buckets"].items()):
        print(f"  {name}: {bucket['pct']:.1f}% used, resets {when(bucket['reset_at'])}")
    if not snap["buckets"]:
        print(f"  no five-hour or weekly window reported; binding limit: {snap['limit_type']}, resets "
              f"{when(snap['resets_at'])}")
    if snap.get("overage_in_use") or snap["limit_type"] == "overage":
        print("  WARNING: requests are served from extra usage / usage credits (metered, billed), "
              f"overage status {snap.get('overage_status')}")
    if account.get("enabled", True) is False:
        print("  (disabled for the run: \"enabled\": false)")
