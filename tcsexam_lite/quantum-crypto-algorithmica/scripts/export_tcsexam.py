#!/usr/bin/env python3
"""Export a pool claim as an official TCSExam submission and grade it with the official verifier (for
the theorem and construction tracks).

usage:
  python3 -I export_tcsexam.py <pool_repo> <decl> <slot> <out_dir> [--arg <x>]... [--grade] [--tests <dir>]
                               [--basic <file>]

  <decl>  a pool declaration whose statement is the slot's proposition (see make_task_prelude.py):
          `Pool.Task.<prop>` (kind theorem), `Pool.Task.<prop> <numeral>` (kind numeral; pass the numeral as --arg),
          `Pool.Task.<prop> <certN> <certCost> <claimedAlpha>` (kind tsp; pass the three constants as --arg)
  --grade run the task's official verifier image (config task.verifier_image) on <out_dir>, with the verifier's own
          CPU and memory limits (config task.verifier_resources, from the task's [verifier.environment]).
  --tests/--basic  only for export tests: a mock verifier tests directory and a mock Basic.lean.

Why a single file. The official scorer compiles only `Task/Basic.lean`, whose fixed part must stay textually
unchanged, so every pool module the claim depends on is copied into that file. Layout of the written file:
  1. the official fixed part, verbatim (up to and including the END OF FIXED PART line);
  2. the `Pool.Task.*` definitions, exactly as in Pool/Prelude.lean (each in its own `section`);
  3. the claim's pool modules (the union of their import closures, each module once, in dependency order), without
     their import lines, each inside `section` ... `end`:
     - default (theorem tasks, tsp-gap; the default layout plus a replay): the namespaces the fixed part left open are
       closed first, so the modules elaborate at the root exactly as in the pool; afterwards the namespaces are
       re-opened and the scope commands issued inside them (`open`, `variable`, ...;
       make_task_prelude.namespace_frames) are replayed, so the rest of the official file elaborates as in the
       original (tsp-gap: its `variable {n : ℕ} [NeZero n]` would otherwise forbid a pool declaration named `n`);
     - tasks whose rules forbid closing them (config task.keep_namespaces_open: ramsey-r46, ex-c3c4-maxedges,
       kissing-d13; their fixed parts declare no section variables): the namespaces are NOT closed, so the modules'
       names get that prefix (`R46.Pool.P0042.x`); references by `Pool.P....` names still resolve, because Lean
       looks names up relative to the open namespaces;
  4. the rest of the official file, verbatim except for the claimed slots: each body becomes a proof by its claim
     (kind numeral: its free numeral becomes the claimed one; kind tsp: `certN`, `certCost` and `claimedAlpha` are
     defined as the claim's constants). Slots without a claim keep `sorry` (they do not score).
No model is involved. The official verifier (tests/) is run only here, never inside an agent container.
"""
import json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import make_task_prelude as mtp  # noqa: E402

CFG = mtp.CFG
IMPORT = re.compile(r"^\s*import\s+([\w.]+)\s*$")


def slot_spec(slot):
    for s in mtp.slots():
        if s["slot"] == slot:
            return s
    raise SystemExit(f"unknown slot {slot!r}; the slots are {[s['slot'] for s in mtp.slots()]}")


def module_path(repo, mod):
    return os.path.join(repo, *mod.split(".")) + ".lean"


def imports_of(text):
    return [m.group(1) for m in (IMPORT.match(l) for l in text.splitlines()) if m]


def strip_imports(text):
    return "\n".join(l for l in text.splitlines() if not IMPORT.match(l)) + "\n"


def closure(repo, root_mod):
    """Pool modules needed by root_mod (Pool.Prelude excluded), in dependency order. The gate refuses
    `import Pool` (the root, which imports every merged module) in PR modules, so a claim carries only what it uses;
    the root is still followed here for older pools."""
    order, seen = [], set()

    def visit(m):
        if m in seen or m == "Pool.Prelude":
            return
        seen.add(m)
        text = open(module_path(repo, m), encoding="utf-8").read()
        for d in imports_of(text):
            if d == "Pool" or d.startswith("Pool."):    # `import Pool` (the pool root) imports every merged module
                visit(d)
            elif d != "Mathlib" and not d.startswith("Mathlib."):
                raise SystemExit(f"{m} imports {d}: only Mathlib and pool modules can be exported")
        if m != "Pool":
            order.append(m)

    visit(root_mod)
    return order


def union_closure(repo, mods):
    """the import closures of several modules, each module once, in an order that keeps every dependency
    before its users (each closure is in dependency order; later closures only add modules after the earlier ones)."""
    out = []
    for m in mods:
        for x in closure(repo, m):
            if x not in out:
                out.append(x)
    return out


def find_module(repo, decl):
    """The pool module that declares `decl` (by name suffix inside its namespace block)."""
    parts = decl.split(".")
    if len(parts) < 3 or parts[0] != "Pool":
        raise SystemExit("decl must be Pool.<id>.<name>")
    pr_dir = os.path.join(repo, "Pool", parts[1])
    short = parts[-1]
    hits = []
    for dp, _, fs in os.walk(pr_dir):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(dp, f)
                if re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(?:noncomputable\s+)?"
                             r"(?:theorem|lemma|def|abbrev|instance)\s+(?:[\w.']*\.)?"
                             + re.escape(short) + r"\b", open(p, encoding="utf-8").read()):
                    hits.append(os.path.relpath(p, repo)[:-5].replace(os.sep, "."))
    if len(hits) != 1:
        raise SystemExit(f"cannot locate the module of {decl}: {hits}")
    return hits[0]


def proof_body(decl, tactic, kind, indent="  "):
    """The text that replaces the slot's `sorry` (keeping the original body's indentation). tactic: True (after
    `:= by`), None (`by` inside the markers), False (term mode). A theorem slot's proposition closes over the slot's
    variables and hypotheses, so `exact` may need them applied: `apply ... <;> assumption` fills them from the
    official theorem's own hypotheses."""
    tac = f"first | exact {decl} | (apply {decl} <;> assumption)" if kind == "theorem" else f"exact {decl}"
    if tactic is True:
        return indent + tac
    return f"{indent}by\n{indent}  {tac}"


def body_indent(body):
    for line in body.splitlines():
        if line.strip():
            return line[: len(line) - len(line.lstrip())] or "  "
    return "  "


def substitute_slot(tail, s, decl, args):
    loc = mtp.locate_slot(tail, s)
    b0, b1 = loc["body"]
    ind = body_indent(tail[b0:b1])
    out = tail[:b0] + proof_body(decl, loc["tactic"], s["kind"], ind) + "\n" + tail[b1:]
    if s["kind"] == "numeral":
        if not args or not re.fullmatch(r"\d+", str(args[0])):
            raise SystemExit("kind numeral: pass the claimed numeral as --arg")
        head = out[loc["start"]: loc["header_end"]]
        n = mtp.free_numeral(head)
        head = head[: n.start()] + str(args[0]) + head[n.end():]
        out = out[: loc["start"]] + head + out[loc["header_end"]:]
    if s["kind"] == "tsp":
        if not args or len(args) != 3:
            raise SystemExit("kind tsp: pass the claim's certN, certCost and claimedAlpha constants as --arg")
        for name, val in zip(("certN", "certCost", "claimedAlpha"), args):
            rx = re.compile(r"(?m)^(def\s+" + name + r"\b[^\n]*?:=)[^\n]*$")
            m = rx.search(out)
            if not m:
                raise SystemExit(f"kind tsp: `def {name} ... :=` line not found in the official file")
            out = out[: m.end(1)] + f" {val}" + out[m.end():]
    return out


def build_basic_multi(basic, items, modules_text):
    """items: [{"decl", "slot", "args"}], at most one per slot. modules_text: [(module, text)] in dependency order."""
    fixed = mtp.fixed_part(basic)
    tail = basic[len(fixed):]
    seen = set()
    for it in items:
        if it["slot"] in seen:
            raise SystemExit(f"two claims for the slot {it['slot']}")
        seen.add(it["slot"])
    # the official scorer locates a checkpoint theorem as the first line matching
    # `^theorem <name>`. A pool declaration with the same short name (agents name their claim after the official
    # theorem) comes earlier in the file and was read as a tampered statement. Indent such pool lines by one space:
    # Lean ignores it, and the scorer's pattern no longer matches them.
    official = set(re.findall(r"(?m)^theorem\s+([\w']+)", tail))

    def shield(text):
        return re.sub(r"(?m)^theorem(\s+)([\w']+)",
                      lambda x: (" " if x.group(2) in official else "") + x.group(0), text)
    mods = ""
    for m, text in modules_text:
        mods += f"\n-- ===== pool module {m} =====\nsection\n{shield(strip_imports(text))}end\n"
    close = reopen = ""
    if not CFG["task"].get("keep_namespaces_open"):   # every task whose rules allow closing them
        frames = mtp.namespace_frames(mtp.fixed_body(fixed))
        close = "".join(f"\nend {n}" for n, _ in reversed(frames)) + "\n"
        reopen = "".join(f"namespace {n}\n" + "".join(c + "\n" for c in cmds) for n, cmds in frames)
    for it in items:
        tail = substitute_slot(tail, slot_spec(it["slot"]), it["decl"], it.get("args"))
    return fixed + mtp.task_definitions(basic) + close + mods + "\n" + reopen + tail


def build_basic(basic, decl, slot, modules_text, args=None):
    return build_basic_multi(basic, [{"decl": decl, "slot": slot, "args": args}], modules_text)


def export_multi(repo, items, out, basic_file=None):
    """one submission file proving several slots (constructions with two claims). Returns (path, modules)."""
    basic = open(basic_file or os.path.join(mtp.task_app(), "Task", "Basic.lean"), encoding="utf-8").read()
    mods = union_closure(repo, [find_module(repo, it["decl"]) for it in items])
    texts = [(m, open(module_path(repo, m), encoding="utf-8").read()) for m in mods]
    os.makedirs(os.path.join(out, "Task"), exist_ok=True)
    path = os.path.join(out, "Task", "Basic.lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write(build_basic_multi(basic, items, texts))
    app = mtp.task_app()
    for extra in ("Task.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        src = os.path.join(app, extra)
        if os.path.exists(src):
            with open(src, "rb") as fi, open(os.path.join(out, extra), "wb") as fo:
                fo.write(fi.read())
    return path, mods


def export(repo, decl, slot, out, basic_file=None, args=None):
    return export_multi(repo, [{"decl": decl, "slot": slot, "args": args}], out, basic_file)


def overlay_repo(pool_repo, pr_dirs, dst):
    """a text-only copy of the pool repo with the given PR directories ({id: dir}) put in
    Pool/<id>/, for claims that were submitted but never merged. Nothing is built: the export only reads sources."""
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(pool_repo, dst, ignore=shutil.ignore_patterns(".git", ".lake"), symlinks=True)
    for pid, d in pr_dirs.items():
        t = os.path.join(dst, "Pool", pid)
        if os.path.exists(t):
            shutil.rmtree(t)
        shutil.copytree(d, t, ignore=shutil.ignore_patterns(".lake", "__pycache__"), symlinks=False)
    return dst


def verifier_limits():
    """docker flags for the verifier's own resources (task.toml [verifier.environment]); no swap beyond them."""
    r = CFG["task"].get("verifier_resources") or {}
    argv = []
    if r.get("cpus"):
        argv += ["--cpus", str(r["cpus"])]
    if r.get("memory_mb"):
        argv += ["--memory", f"{int(r['memory_mb'])}m", "--memory-swap", f"{int(r['memory_mb'])}m"]
    return argv


def grade(out, tests_dir=None, name=None):
    """Run the official verifier image on <out> (mounted as the submission). Returns (reward, details, rc)."""
    logs = os.path.join(out, "verifier_logs")
    os.makedirs(logs, exist_ok=True)
    argv = ["docker", "run", "--rm", "--network", "none"] + (["--name", name] if name else []) + verifier_limits() + [
            "-e", "APP_DIR=/submission", "-e", "REWARD_FILE=/logs/verifier/reward.txt",
            "-v", f"{os.path.abspath(out)}:/submission:ro", "-v", f"{os.path.abspath(logs)}:/logs/verifier:rw"]
    if tests_dir:
        argv += ["-v", f"{os.path.abspath(tests_dir)}:/tests:ro"]
    argv += [CFG["task"]["verifier_image"], "bash", "/tests/test.sh"]
    try:
        p = subprocess.run(argv, capture_output=True, text=True, errors="replace",
                           timeout=int(CFG["task"].get("verifier_timeout_s", 18000)))   # exactly the official limit
        txt, rc = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        if name:
            subprocess.run(["docker", "kill", name], capture_output=True)
        txt = (e.stdout.decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")) + "\n(timed out)"
        rc = -9
    with open(os.path.join(logs, "run.txt"), "w") as f:
        f.write(txt)
    rp = os.path.join(logs, "reward.txt")
    reward = open(rp).read().strip() if os.path.exists(rp) else None
    details = {}
    for n in ("judge_result.json", "score-details.json"):
        q = os.path.join(logs, n)
        if os.path.exists(q):
            try:
                details[n] = json.load(open(q))
            except ValueError:
                details[n] = {"unreadable": True}
    return reward, details, rc


def main(argv):
    opt_keys = ("--tests", "--basic")
    opt = {a: argv[i + 1] for i, a in enumerate(argv) if a in opt_keys}
    xs = [argv[i + 1] for i, a in enumerate(argv) if a == "--arg"]
    skip = set()
    for i, a in enumerate(argv):
        if a in opt_keys or a == "--arg":
            skip |= {i, i + 1}
    args = [a for i, a in enumerate(argv) if i not in skip and not a.startswith("--")]
    if len(args) != 4:
        print(__doc__)
        return 2
    repo, decl, slot, out = args
    path, mods = export(repo, decl, slot, out, opt.get("--basic"), xs or None)
    print(f"wrote {path} with {len(mods)} pool modules: {', '.join(mods)}")
    if "--grade" in argv:
        reward, details, rc = grade(out, opt.get("--tests"))
        print(json.dumps({"reward": reward, "rc": rc, "details": details}, indent=1)[:4000])
        return 0 if reward is not None and float(reward) > 0 else 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
