"""The research queue keeps its remaining time across STOP and quota waits."""
import os
import sys
import tempfile
import threading
import time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "scripts"))

import accounts
from orchestrator import Orch


with tempfile.TemporaryDirectory() as directory:
    token = os.path.join(directory, "account.token")
    with open(token, "w") as stream:
        stream.write("SYNTHETIC_TOKEN")
    os.chmod(token, 0o600)
    original = accounts.CFG["agent"].get("oauth_accounts")
    accounts.CFG["agent"]["oauth_accounts"] = [{"id": "test", "token_file": token}]
    try:
        pool = accounts.AccountPool(directory, threading.Event())
        assert pool.has_ready()
        pool.cooldown["test"] = time.time() + 3600
        assert not pool.has_ready()
        pool.cooldown["test"] = time.time() - 1
        assert pool.has_ready()
    finally:
        accounts.CFG["agent"]["oauth_accounts"] = original

    now = time.time()
    orch = Orch.__new__(Orch)
    orch.lock = threading.RLock()
    orch.last_activity = now - 40
    orch.st = {
        "tasks": {
            "queued": {"status": "queued", "created_ts": now - 300},
            "running": {"status": "running", "created_ts": now - 200},
            "done": {"status": "done", "created_ts": now - 500},
        },
        "agents": {"A01": {"paused_until": now + 300, "info_since": now - 50}},
        "prs": {"P0001": {"evidence_wait_t": now - 100}},
    }
    saved = []
    orch.save = lambda: saved.append(True)
    orch.shift_paused_deadlines(3600, persist=False)
    assert not saved, "weekly waits must not rewrite the large state file every tick"
    assert orch.st["tasks"]["queued"]["created_ts"] == now + 3300
    assert orch.st["tasks"]["running"]["created_ts"] == now + 3400
    assert orch.st["tasks"]["done"]["created_ts"] == now - 500
    assert orch.st["agents"]["A01"]["paused_until"] == now + 3900
    assert orch.st["agents"]["A01"]["info_since"] == now + 3550
    assert orch.st["prs"]["P0001"]["evidence_wait_t"] == now + 3500
    assert orch.last_activity == now + 3560
    orch.shift_paused_deadlines(60)
    assert len(saved) == 1, "restart reconciliation must persist its clock shift"

    # The freeze test is on running containers: sessions waiting for an account sit in orch.live.
    class FakeAccounts:
        ready = False

        def has_ready(self):
            return self.ready

    class FakeRunner:
        running = False

        def __init__(self):
            self.accounts = FakeAccounts()

        def is_running(self):
            return self.running

    orch.runner = FakeRunner()
    orch.live = {"msw-r1-A01-main": ("A01", "main", now), "msw-r1-A01-side": ("A01", "side", now)}
    assert orch.quota_frozen(), "sessions waiting in acquire must not block the freeze"
    orch.runner.running = True
    assert not orch.quota_frozen(), "a running segment keeps timers running"
    orch.runner.running, orch.runner.accounts.ready = False, True
    assert not orch.quota_frozen(), "a usable account keeps timers running"

print("PASS account availability, paused research deadlines and the quota-wait freeze")
