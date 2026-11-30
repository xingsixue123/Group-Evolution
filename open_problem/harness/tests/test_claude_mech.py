"""Checks the Claude Code mechanisms the orchestrator relies on, with a cheap model:
1. the PostToolUse inbox hook delivers messages to a running main session, each exactly once (its delivery mark lives
   outside the request directory);
2. /workspace/CLAUDE.md written by the harness is read by a `claude -p` session;
3. stream-json output is parsed and the live context size is read from the transcript;
4. a side session in another home can fork from a copied transcript (`--resume <path> --fork-session`).
Run: sg docker -c "bash scripts/py.sh ../tests/test_claude_mech.py" """
import os, shutil, sys, threading, time, uuid
os.environ.setdefault("GEVO_SMOKE", "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
from common import C, write_text  # noqa: E402
from sessions import Clock, Runner, context_tokens, session_file  # noqa: E402

RD = os.path.join(C, "smoke", "test_mech")
if os.path.exists(RD):
    shutil.rmtree(RD)
A = os.path.join(RD, "agents", "A01")
for d in ("workspace", "io_main/req", "io_main/out/inbox", "io_main/mark", "io_side/req", "io_side/out", "home_main",
          "home_side", "fork_base"):
    os.makedirs(os.path.join(A, d))
stop = threading.Event()
r = Runner(RD, stop)
rec = {"sid": str(uuid.uuid4())}
vols = [(os.path.join(A, "io_main", "req"), "/opt/broker/req", "rw"), (os.path.join(A, "io_main", "out"), "/opt/broker/out", "ro"),
        (os.path.join(A, "io_main", "mark"), "/opt/broker/mark", "rw")]
S1, S2, S3 = ("MAGIC-" + uuid.uuid4().hex[:6].upper() for _ in range(3))
write_text(os.path.join(A, "workspace", "CLAUDE.md"), f"# Context maintained by the harness\n\nYour code word is {S3}.\n")
ok = True


def test(name, cond, extra=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + (f"  [{extra}]" if extra and not cond else ""), flush=True)
    ok &= bool(cond)


def drop():
    time.sleep(20)
    write_text(os.path.join(A, "io_main", "out", "inbox", "000001.md"), f"(test) The first secret word is {S1}.\n")
    time.sleep(15)
    write_text(os.path.join(A, "io_main", "out", "inbox", "000002.md"), f"(test) The second secret word is {S2}.\n")


threading.Thread(target=drop, daemon=True).start()
prompt = ("Run these four Bash commands one at a time, as four separate tool calls: `sleep 12`, `sleep 12`, `sleep 12`, "
          "`sleep 12`. Watch for messages from the harness that appear next to tool results. When done, reply with: the "
          "secret words from such messages (in order), and the code word from your CLAUDE.md. Then end your turn.")
out = r.drive("main", os.path.join(A, "home_main"), os.path.join(A, "workspace"), rec, prompt, Clock(900), vols,
              "mech-main", "msw-test-mech-main")
res = rec["segments"][-1]["result"]
print("main outcome:", out, "| result:", res[:300])
test("stream-json result parsed", out == "ended" and res)
test("inbox hook delivered both messages during the turn", S1 in res and S2 in res, res[:300])
test("CLAUDE.md is read by the session", S3 in res, res[:300])
f = session_file(os.path.join(A, "home_main"), rec["sid"])
ctx = [l for l in open(f) if '"hook_additional_context"' in l]
n1 = sum(f"first secret word is {S1}" in l for l in ctx)
n2 = sum(f"second secret word is {S2}" in l for l in ctx)
test("each message was delivered exactly once (one additional-context record each)", n1 == 1 and n2 == 1, f"{n1} {n2}")
test("the delivery mark is in the mark directory and the request directory is empty",
     os.path.exists(os.path.join(A, "io_main", "mark", "delivered.json")) and not os.listdir(os.path.join(A, "io_main", "req")))
test("context size read from the transcript", context_tokens(f) > 1000, str(context_tokens(f)))
test("auto memory is off (no memory directory)", not any("memory" in d for _, ds, _ in os.walk(os.path.join(A, "home_main")) for d in ds))
shutil.copy2(f, os.path.join(A, "fork_base", "snap.jsonl"))
side = {"sid": str(uuid.uuid4())}
vols2 = [(os.path.join(A, "io_side", "req"), "/opt/broker/req", "rw"), (os.path.join(A, "io_side", "out"), "/opt/broker/out", "ro"),
         (os.path.join(A, "fork_base"), "/fork_base", "ro")]
out2 = r.drive("side", os.path.join(A, "home_side"), os.path.join(A, "workspace"), side,
               "Without using tools: what was the first secret word you saw earlier in this conversation? Reply with the word only.",
               Clock(600), vols2, "mech-side", "msw-test-mech-side", fork_from="/fork_base/snap.jsonl", env_extra={"GEVO_TASK": "T0"})
res2 = side["segments"][-1]["result"]
print("side outcome:", out2, "| result:", res2[:300])
test("side session forked from the copied transcript remembers it", S1 in res2, res2[:300])
sys.exit(0 if ok else 1)
