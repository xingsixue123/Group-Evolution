#!/usr/bin/env python3
"""Generate the pool template's task-specific files from the frozen TCSExam task (for the
theorem and construction tracks; no model involved).

usage: python3 -I make_task_prelude.py            (reads config.json "task"; writes image/pool/)
       python3 -I make_task_prelude.py --check    (exit 1 if the files on disk differ from a fresh generation)

Source: benchmarks/TCSExam/tasks/<track>/<id>/environment/app/, which agents also see as the task statement.
The `tests/` directory (the official verifier) is never read.

The task file `Task/Basic.lean` has a fixed part (everything up to and including the line `-- END OF FIXED PART`),
then one or more official slots. config.json `task.slots` lists them; each slot becomes one proposition
`Pool.Task.<prop>` that a `claim` PR proves:
- kind `theorem` (theorem track): the slot theorem `<theorem> <binders> : <type>` with its `-- CHECKPOINT <theorem>`
  body. `Pool.Task.<prop> : Prop := ∀ <section variables it uses> <binders>, <type>`.
- kind `numeral` (constructions with a free numeral): the claim theorem `<theorem> : <type>` with its
  `-- CLAIM <theorem>` body; the task lets the solver change only the last numeral of `<type>`.
  `Pool.Task.<prop> (pool_k : Nat) : Prop := <type with that numeral replaced by pool_k>` (`Nat`, not `ℕ`: two
  construction tasks are core Lean, where `ℕ` is not defined); a claim proves
  `Pool.Task.<prop> <numeral>`.
- kind `tsp` (tsp-gap): the agent supplies `certN`, `certCost`, `claimedAlpha` and `main : GapBound ...`.
  `Pool.Task.<prop>` is the slot's `prop_def` text from config.json; a claim proves
  `Pool.Task.<prop> <certN> <certCost> <claimedAlpha>` with three constants of its own PR.
The propositions are elaborated in the slot's own scope: the fixed part, then (inside a `section`) the scope commands
the official file runs between the fixed part and the slot (`namespace`, `open`, `variable`, ...), then the
definitions, then `end` lines.

Written:
- image/pool/Pool/Prelude.lean: the fixed part verbatim, the propositions, then `end` lines for the open namespaces.
- image/pool/lake-manifest.json: the task's manifest, root package renamed to `pool`.
- image/pool/lean-toolchain: the task's toolchain.
"""
import hashlib, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.dirname(HERE)
CFG = json.load(open(os.path.join(C, "config.json")))
MARK = "END OF FIXED PART"
MARK_RX = re.compile(r"(?m)^[ \t]*--[ \t]*END OF FIXED PART[^\n]*(?:\n|$)")
OPTIONS_LINE = ("set_option autoImplicit true\nset_option relaxedAutoImplicit true  "
                "-- the official grader's defaults (added by make_task_prelude.py)")
SCOPE_CMD = re.compile(r"^(?:noncomputable\s+)?(?:namespace|section|end|open|variable|universe|set_option|"
                       r"local\s+notation|attribute\s+\[local)\b")
# commands whose effect ends with the enclosing namespace or section, replayed after the export re-opens the
# namespaces the fixed part leaves open (theorem tasks): open, variable, universe, set_option, include/omit, export,
# local notations and local attributes. `... in` forms apply to one command only and are never replayed.
REPLAY_CMD = re.compile(r"^(?:open|variable|universe|set_option|include|omit|export|local\s+(?:notation|infixl?|"
                        r"infixr|prefix|postfix|macro|syntax)|scoped\s+(?:notation|infixl?|infixr|prefix|postfix)|"
                        r"attribute\s+\[local)\b")
NUMERAL = re.compile(r"(?<![\w.'])\d+(?![\w.'])")
OPEN_BR, CLOSE_BR = "([{⦃⟨", ")]}⦄⟩"


def task_app():
    t = CFG["task"]
    sub = os.path.join("offline", t["id"]) if t["track"] == "solver" else t["id"]
    return os.path.join(t["benchmark_root"], "tasks", t["track"], sub, "environment", "app")


def slots():
    return CFG["task"].get("slots") or []


# ---------------------------------------------------------------------------------------------------- parsing
def fixed_part(text):
    """The official verifier's fixed part: everything up to and including the line `-- END OF FIXED PART`."""
    m = MARK_RX.search(text)
    if not m:
        raise SystemExit("no `-- END OF FIXED PART` line")
    return text[: m.end()]


def fixed_body(fixed):
    """The fixed part without its marker line."""
    m = MARK_RX.search(fixed)
    return fixed[: m.start()]


def strip_comments(text):
    """Blank out line comments and (nested) block comments, keeping newlines; string literals are left alone (the
    task files have no `--` or `/-` inside strings)."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
            out.append("  ")
            continue
        if depth:
            if text.startswith("-/", i):
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def commands(text):
    """Top-level commands of a Lean text as (first line, full text) for lines starting at column 0; continuation
    lines are the following indented lines. Comments are blanked first, so only code lines count."""
    out, cur = [], None
    for line in strip_comments(text).split("\n"):
        line = line.rstrip()
        if line and not line[0].isspace() and not line.startswith("--") and not line.startswith("/-"):
            if cur is not None:
                out.append(cur)
            cur = [line]
        elif cur is not None and line.strip() and line[0].isspace():
            cur.append(line)
        else:
            if cur is not None:
                out.append(cur)
            cur = None
    if cur is not None:
        out.append(cur)
    return [(c[0], "\n".join(c)) for c in out]


def open_scopes(text):
    """Namespaces and sections still open at the end of `text` (top-level lines only), innermost last."""
    stack = []
    for line in strip_comments(text).splitlines():
        m = re.match(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([\w.']*)", line)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind == "namespace":
                stack.extend(("namespace", part) for part in name.split("."))
            else:
                stack.append(("section", name))
            continue
        m = re.match(r"^\s*end\b\s*([\w.']*)\s*$", line)
        if m and stack:
            name = m.group(1)
            n = len(name.split(".")) if name else 1
            del stack[-n:]
    return stack


def namespace_frames(body):
    """the namespaces still open at the end of `body` (outermost first, one frame per name component), each
    with the scope commands issued directly inside it (REPLAY_CMD, verbatim, in order). Closing these namespaces ends
    those commands; re-opening them does not bring them back, so the export replays them (folded-rs declares
    `variable {F : Type*} [Field F] ...` inside its namespace, negations `open Finset`). Commands at the root, outside
    every namespace, are unaffected by closing and re-opening and are not listed."""
    frames = []
    for first, full in commands(body):
        m = re.match(r"^(?:noncomputable\s+)?(namespace|section)\b\s*([\w.']*)", first)
        if m:
            if m.group(1) == "namespace" and m.group(2):
                frames += [["namespace", part, []] for part in m.group(2).split(".")]
            else:
                frames.append(["section", m.group(2), []])
            continue
        m = re.match(r"^end\b\s*([\w.']*)\s*$", first)
        if m:
            n = len(m.group(1).split(".")) if m.group(1) else 1
            del frames[max(0, len(frames) - n):]
            continue
        if frames and REPLAY_CMD.match(first) and not re.search(r"\bin\s*$", first):
            frames[-1][2].append(full)
    if any(k != "namespace" for k, _, _ in frames):
        raise SystemExit(f"the fixed part leaves a section open: {[(k, n) for k, n, _ in frames]}")
    return [(n, cmds) for _, n, cmds in frames]


def variables_in_scope(text):
    """`variable` commands of `text` still in force at its end (a variable ends with its namespace or section)."""
    frames = [[]]
    for first, full in commands(text):
        m = re.match(r"^(?:noncomputable\s+)?(namespace|section)\b\s*([\w.']*)", first)
        if m:
            n = len(m.group(2).split(".")) if m.group(1) == "namespace" and m.group(2) else 1
            frames.extend([] for _ in range(n))
            continue
        m = re.match(r"^end\b\s*([\w.']*)\s*$", first)
        if m:
            n = len(m.group(1).split(".")) if m.group(1) else 1
            for _ in range(min(n, len(frames) - 1)):
                frames.pop()
            continue
        if re.match(r"^variable\b", first):
            frames[-1].append(full[len("variable"):].strip())
    return [v for f in frames for v in f]


def binder_groups(text):
    """Split a binder list `(a b : T) {c : U} [C a] ...` into top-level bracket groups."""
    groups, depth, start = [], 0, None
    for i, ch in enumerate(text):
        if ch in OPEN_BR:
            if depth == 0:
                start = i
            depth += 1
        elif ch in CLOSE_BR:
            depth -= 1
            if depth == 0 and start is not None:
                groups.append(text[start: i + 1])
                start = None
    return groups


def group_names(g):
    """Names a binder group binds (none for an anonymous instance binder `[C x]`)."""
    inner = g[1:-1]
    if g[0] == "[" and ":" not in inner.split(":=")[0]:
        return []
    head = inner.split(":", 1)[0]
    return [x for x in head.split() if re.match(r"^[^\W\d][\w'.]*$", x)]


def idents(text):
    return set(re.findall(r"(?<![\w.'])[^\W\d][\w']*", text))


BINDER_KW = re.compile(r"(?<![\w.'])(?:∀|∃!?|fun|λ|Π|Σ)(?![\w.'])")


def bound_first(text, name):
    """True if the first occurrence of `name` in `text` lies in the
    binder list of a quantifier (∀, ∃, fun, ...) that binds `name`. The statement then binds its own `name`, and a
    section variable of that name is not mentioned free, so Lean does not include it (`theorem conj : ∀ {v : ℕ} ...`
    under `variable {v : ℕ}` has no outer `v`). Before this check the prelude added an unused outer `∀ {v : ℕ},` that
    no claim could be exported into the official slot."""
    m = re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text)
    if not m:
        return False
    for q in BINDER_KW.finditer(text, 0, m.start()):
        i, depth = q.end(), 0
        while i < len(text):            # the binder list ends at the first top-level `,`, `=>` or `↦`
            ch = text[i]
            if ch in OPEN_BR:
                depth += 1
            elif ch in CLOSE_BR:
                depth -= 1
            elif depth == 0 and (ch in ",↦" or text.startswith("=>", i)):
                break
            i += 1
        if not (q.end() <= m.start() < i):
            continue
        seg = text[q.end():i]
        bound = {n for g in binder_groups(seg) for n in group_names(g)}
        bare = re.sub(r"[(\[{⦃⟨][^)\]}⦄⟩]*[)\]}⦄⟩]", " ", seg).split(":")[0]
        bound |= {x for x in bare.split() if re.match(r"^[^\W\d][\w'.]*$", x)}
        if name in bound:
            return True
    return False


def used_variables(var_cmds, used_text):
    """The variable binder groups a theorem with this statement would include (Lean 4's rule: variables mentioned in
    the statement, the variables their types mention, then instance binders whose variables are all included).
    A name the statement binds itself before any other use (bound_first) does not count as mentioned."""
    groups = [g for v in var_cmds for g in binder_groups(v)]
    names = {n: i for i, g in enumerate(groups) for n in group_names(g)}
    inc, todo = set(), {n for n in set(idents(used_text)) & set(names) if not bound_first(used_text, n)}
    while todo:
        n = todo.pop()
        i = names[n]
        if i in inc:
            continue
        inc.add(i)
        todo |= (idents(groups[i]) & set(names)) - {x for x in group_names(groups[i])}
    for i, g in enumerate(groups):
        if not group_names(g):
            deps = idents(g) & set(names)
            if deps and all(names[d] in inc for d in deps):
                inc.add(i)
    return [g for i, g in enumerate(groups) if i in inc]


def split_signature(sig):
    """`<binders> : <type>` at the first top-level colon (not `:=`)."""
    depth = 0
    for i, ch in enumerate(sig):
        if ch in OPEN_BR:
            depth += 1
        elif ch in CLOSE_BR:
            depth -= 1
        elif ch == ":" and depth == 0 and sig[i + 1: i + 2] != "=":
            return sig[:i].strip(), sig[i + 1:].strip()
    raise SystemExit(f"no `:` in the signature {sig[:200]!r}")


def locate_slot(tail, s):
    """Positions of the slot inside the text after the fixed part: the theorem's start, the end of its `:=`, the
    body's start and end (inside the markers, or the line after `:= by` for tsp), and whether the body is tactic."""
    th = s["theorem"]
    m = re.search(r"(?m)^theorem\s+" + re.escape(th) + r"(?![\w'])", tail)
    if not m:
        raise SystemExit(f"slot theorem {th} not found")
    if s["kind"] == "tsp":
        a = re.compile(r":=\s*by[ \t]*\n").search(tail, m.end())
        if not a:
            raise SystemExit(f"{th}: no `:= by`")
        b0 = a.end()
        b1 = tail.find("\n\n", b0)
        b1 = len(tail) if b1 < 0 else b1
        sig = tail[m.end(): a.start()]
        return {"start": m.start(), "sig": sig, "assign_end": a.end(), "body": (b0, b1), "tactic": True,
                "header_end": a.start()}
    marker = s.get("marker", "CHECKPOINT")
    bm = re.compile(r"(?m)^[ \t]*--[ \t]*" + marker + r"[ \t]+" + re.escape(th) + r"[ \t]+BEGIN[^\n]*\n").search(
        tail, m.end())
    em = re.compile(r"(?m)^[ \t]*--[ \t]*" + marker + r"[ \t]+" + re.escape(th) + r"[ \t]+END\b").search(
        tail, bm.end() if bm else m.end())
    if not bm or not em:
        raise SystemExit(f"slot {th}: {marker} markers not found")
    head = tail[m.end(): bm.start()]
    k = head.rfind(":=")
    if k < 0:
        raise SystemExit(f"slot {th}: no `:=` before the {marker} BEGIN marker")
    after = head[k + 2:].strip()
    body = tail[bm.end(): em.start()]
    if after == "by":
        tactic = True
    elif after == "":
        tactic = None if body.strip().startswith("by") else False   # None: `by` inside the markers
    else:
        raise SystemExit(f"slot {th}: unexpected text between `:=` and the marker: {after!r}")
    return {"start": m.start(), "sig": head[:k], "header_end": m.end() + k, "body": (bm.end(), em.start()),
            "tactic": tactic}


def scope_replay(tail_prefix):
    """The scope commands the official file runs between the fixed part and a slot, verbatim, and the scopes they
    leave open (to be closed after the definitions)."""
    keep = [full for first, full in commands(tail_prefix) if SCOPE_CMD.match(first)
            and not re.search(r"\bin\s*$", first)]
    return keep, open_scopes("\n".join(keep))


def free_numeral(typ):
    nums = list(NUMERAL.finditer(typ))
    if not nums:
        raise SystemExit(f"no numeral in the claim statement {typ[:200]!r}")
    return nums[-1]


def slot_prop_def(s, var_cmds, sig):
    """The `def _root_.Pool.Task.<prop>` text for a slot."""
    name = f"_root_.Pool.Task.{s['prop']}"
    if s["kind"] == "tsp":
        return (f"/-- The official interface `{s['theorem']} : {sig.strip().lstrip(':').strip()}` as a proposition on "
                f"the instance. A claim PR proves it for constants of its own. -/\n{s['prop_def']}\n")
    binders, typ = split_signature(sig)
    if s["kind"] == "numeral":
        if binders:
            raise SystemExit(f"numeral slot {s['theorem']} has binders: {binders!r}")
        n = free_numeral(typ)
        body = typ[: n.start()] + "pool_k" + typ[n.end():]
        return (f"/-- The official claim `{s['theorem']}` with its free numeral as the argument `pool_k` (the task "
                f"lets you change only that numeral). A claim PR proves `Pool.Task.{s['prop']} <numeral>`. -/\n"
                f"def {name} (pool_k : Nat) : Prop :=\n  {body}\n")   # Nat: the core name (ℕ is Mathlib notation)
    vs = used_variables(var_cmds, binders + " " + typ)
    allb = " ".join(vs + ([binders] if binders else []))
    stmt = f"∀ {allb},\n    {typ}" if allb.strip() else typ
    return (f"/-- The statement of the official slot `{s['theorem']}`, verbatim (with the section variables it uses "
            f"and its hypotheses as `∀` binders). A claim PR proves this proposition. -/\n"
            f"def {name} : Prop :=\n  {stmt}\n")


def task_definitions(basic):
    """Text placed right after the fixed part (both in the pool prelude and in the export): one `section` per slot
    with the scope replay and the slot's proposition."""
    fixed = fixed_part(basic)
    body = fixed_body(fixed)
    tail = basic[len(fixed):]
    out = ""
    for s in slots():
        loc = locate_slot(tail, s)
        replay, opened = scope_replay(tail[: loc["start"]])
        var_cmds = variables_in_scope(body + "\n" + "\n".join(replay))
        out += "\nsection\n" + "".join(r + "\n" for r in replay)
        out += "\n" + slot_prop_def(s, var_cmds, loc["sig"])
        out += "".join(f"\nend {n}" if k == "namespace" else f"\nend {n}".rstrip() for k, n in reversed(opened))
        out += "\nend\n"
    return out


def generate(basic_path=None):
    """basic_path: only for the export tests (a mock task file); the run always uses the frozen task."""
    app = task_app()
    basic_path = basic_path or os.path.join(app, "Task", "Basic.lean")
    basic = open(basic_path, encoding="utf-8").read()
    fixed = fixed_part(basic)
    body = fixed_body(fixed)
    scopes = open_scopes(body)
    if any(k != "namespace" for k, _ in scopes):
        raise SystemExit(f"the fixed part leaves a section open: {scopes}")
    sha = hashlib.sha256(basic.encode()).hexdigest()
    head = (f"/- Pool prelude, generated from the task statement (Task/Basic.lean, sha256 {sha}).\n"
            f"   Do not edit: owned by the harness.\n   Below: the task's fixed part verbatim, then the official "
            f"slots as propositions {', '.join('`Pool.Task.' + s['prop'] + '`' for s in slots())}. -/\n")
    closing = "".join(f"\nend {name}" for _, name in reversed(scopes)) + "\n"
    # The official grader elaborates Task/Basic.lean with Lean's default options (autoImplicit and
    # relaxedAutoImplicit true), while the pool's lakefile sets autoImplicit = false for agents' modules.
    lines = body.split("\n")
    imports = [i for i, l in enumerate(lines) if l.startswith("import ")]
    last_import = max(imports) if imports else -1     # some construction tasks are core Lean (no imports)
    body = "\n".join(lines[: last_import + 1] + [OPTIONS_LINE] + lines[last_import + 1:])
    prelude = head + body + task_definitions(basic) + closing
    manifest = json.load(open(os.path.join(app, "lake-manifest.json")))
    manifest["name"] = "pool"
    return {
        os.path.join("Pool", "Prelude.lean"): prelude,
        "lake-manifest.json": json.dumps(manifest, indent=1) + "\n",
        "lean-toolchain": open(os.path.join(app, "lean-toolchain")).read(),
        "lakefile.toml": pool_lakefile(uses_mathlib(app), root_options(body)),
    }


def uses_mathlib(app):
    """Whether the task's own Lake package requires Mathlib (some construction tasks are core Lean only)."""
    return bool(re.search(r'(?m)^\s*name\s*=\s*"mathlib"', open(os.path.join(app, "lakefile.toml")).read()))


def root_options(body):
    """the `set_option` commands the fixed part issues at the root (outside every namespace and section). They
    hold for the rest of the official file, so also for the pool modules that the export copies into it; the pool's
    lakefile sets them for every pool module too (ramsey-r46's `synthInstance.maxSize 512`, for example, is what lets
    `native_decide` find the decision procedure of `MonoFree`), so a module behaves the same in the pool and in the
    official file."""
    opts, depth = [], 0
    for first, full in commands(body):
        if re.match(r"^(?:noncomputable\s+)?(namespace|section)\b", first):
            depth += 1
            continue
        if re.match(r"^end\b", first):
            depth = max(0, depth - 1)
            continue
        m = re.match(r"^set_option\s+([\w.]+)\s+(\S+)\s*$", first)
        # maxHeartbeats is left at Lean's default in the pool: with 0 a looping tactic would hang a gate thread until
        # the build timeout instead of failing at once, and the error message names the option to raise per
        # declaration (`set_option maxHeartbeats N in`, which the gate allows); the export, where the official 0
        # holds, accepts every module the pool accepts.
        if depth == 0 and m and m.group(1) not in ("autoImplicit", "relaxedAutoImplicit", "maxHeartbeats"):
            v = m.group(2)
            opts.append((m.group(1), v if v in ("true", "false") or re.fullmatch(r"\d+", v) else json.dumps(v)))
    return opts


def pool_lakefile(mathlib, options=()):
    req = ('# The dependency set is fixed and identical to the task\'s: Mathlib 5b3f719 (Lean v4.33.0-rc1) as a path\n'
           '# dependency at the image\'s /opt/lean-lib/mathlib4, with the package revisions of the task\'s '
           'lake-manifest.json.\n# The harness owns this file; a PR may not change it.\n'
           '[[require]]\nname = "mathlib"\npath = "/opt/lean-lib/mathlib4"\n\n') if mathlib else (
        '# The task is core Lean only (its Lake package has no dependencies), so the pool has none either: pool\n'
        '# modules import only pool modules. The harness owns this file; a PR may not change it.\n\n')
    extra = "".join(f'{k} = {v}\n' for k, v in options)   # unquoted: a dotted key is the hierarchical option name
    return ('name = "pool"\ndefaultTargets = ["Pool"]\n\n[leanOptions]\nautoImplicit = false\n'
            'relaxedAutoImplicit = false\n'
            + ("# the official file's own options, which hold for the pool modules there too (make_task_prelude.root_options)\n"
               + extra if extra else "") + '\n' + req +
            '# The shared pool: Pool.lean (generated by the harness) imports every merged module Pool/P<id>/*.lean.\n'
            '[[lean_lib]]\nname = "Pool"\n\n'
            '# Private drafts of each agent (never merged): Scratch/*.lean, built with `lake build Scratch.<Module>`.\n'
            '[[lean_lib]]\nname = "Scratch"\n')


def main(argv):
    if CFG["task"]["track"] == "solver":
        print("solver track: no Lean prelude")
        return 0
    out = os.path.join(C, "image", "pool")
    files = generate()
    if "--check" in argv:
        bad = [p for p, s in files.items() if open(os.path.join(out, p), encoding="utf-8").read() != s]
        print("prelude files: " + ("OK" if not bad else "DIFFER: " + ", ".join(bad)))
        return 1 if bad else 0
    for p, s in files.items():
        os.makedirs(os.path.dirname(os.path.join(out, p)) or out, exist_ok=True)
        with open(os.path.join(out, p), "w", encoding="utf-8") as f:
            f.write(s)
        print("wrote", os.path.join("image", "pool", p))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
