"""PR rules shared by the harness gate (scripts/gate.py) and the agents' `lean-check` tool: parsing PR.md, the
structure checks and the command whitelist (layers 1 and 2 of the pool gate). Standard library
only; nothing here runs or elaborates Lean code.

Violations are dicts {"code", "msg"}. Every code has a class (CHECK_CLASS), as in Choir's gate (Weber-GeoML/Choir,
Apache-2.0, `gate/checks.py` and `orchestrator/salvage.py`): a TRUST failure means the submission is unsound or evades
the rules and may never seed a rescue; a QUALITY failure is a fixable shape problem. Unregistered codes count as
TRUST (fail safe)."""
import hashlib, json, os, re

PR_TYPES = ["lemma", "definition", "claim", "conditional", "bridge", "note", "challenge", "rescue"]
BIG_TYPES = ("claim", "conditional")          # the only types that may exceed the line limit
HEADER_KEYS = ["type", "title", "tags", "depends", "revises", "rescues", "challenges"]
ID_RX = re.compile(r"^P\d{4}$")
MOD_PART = re.compile(r"^[A-Z][A-Za-z0-9_]*$")
# the official slots of this task (task_slots.json next to this file, written by the builder). A
# claim names the slot it proves; `prop` is its proposition in Pool/Prelude.lean and `kind` how the claimed
# statement is matched (theorem: exactly `Pool.Task.<prop>`; numeral: `Pool.Task.<prop> <numeral>`; tsp:
# `Pool.Task.<prop>` applied to three constants).
TASK = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "task_slots.json")))
TRACK = TASK["track"]
SLOTS = {s["slot"]: s for s in TASK.get("slots", [])}
SLOT_PROP = {k: "Pool.Task." + s["prop"] for k, s in SLOTS.items()}
SLOT_WORDS = " or ".join(SLOTS) or "(none)"
CLAIM_RX = re.compile(r"^\s*[-*]?\s*CLAIM:\s*([^|\s]+)\s*\|\s*slot:\s*("
                      + ("|".join(map(re.escape, SLOTS)) or "-") + r")\s*(?:\|(.*))?$", re.M)
RESERVED_FILES = {"claude.md", "claude.local.md", "agents.md"}
# only Mathlib. The official grader compiles a single Task/Basic.lean whose only import is `import Mathlib`,
# and the claim's modules are copied into it (by the harness), so nothing else can be imported.
# per task (task_slots.json): Mathlib, or nothing for the construction tasks that are core Lean only
ALLOWED_IMPORT_ROOTS = tuple(TASK.get("import_roots", ["Mathlib"]))
# Attributes allowed on the PR's own declarations. Attributes that register a declaration with a tactic or with
# type class resolution (simp, ext, norm_cast, gcongr, aesop, instance, ...) change how other agents' proofs and
# statements elaborate, so they are allowed only as `local` or `scoped`.
ALLOWED_ATTRS = {"reducible", "irreducible", "semireducible", "inline", "noinline", "specialize", "nolint",
                 "inherit_doc", "deprecated", "elab_as_elim", "induction_eliminator", "cases_eliminator",
                 "pp_nodot", "match_pattern"}
LOCAL_ONLY_ATTRS = {"simp", "ext", "norm_cast", "push_cast", "gcongr", "fun_prop", "measurability", "continuity",
                    "mono", "bound", "positivity_nonneg", "congr", "symm", "refl", "trans", "instance", "aesop",
                    "simps", "default_instance", "field_simps", "norm_num", "positivity", "grind", "grind_norm"}
OK_SET_OPTION = re.compile(r"^(maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats|synthInstance\.maxSize"
                           r"|linter\.[\w.]+|pp\.[\w.]+|trace\.[\w.]+|profiler(\.[\w.]+)?|tactic\.hygienic"
                           r"|autoImplicit|relaxedAutoImplicit|maxSynthPendingDepth|backward\.[\w.]+)$")
# The token list of mini-lean-agent's source policy (TomasOrtega/mini-lean-agent, MIT, paper-experiments/lean/
# Policy.lean: sorry, admit, axiom, unsafe, run_tac, run_elab, run_meta, elab, macro, initialize, set_option,
# implemented_by), plus the commands that run code at elaboration time or change elaboration globally. set_option
# is allowed for a short list instead (large proofs need maxHeartbeats).
FORBIDDEN_WORDS = {
    "prelude": "`prelude` files are not allowed", "axiom": "new axioms are not allowed",
    "opaque": "`opaque` declarations are not allowed", "unsafe": "`unsafe` is not allowed",
    "partial": "`partial` definitions are not allowed", "implemented_by": "`implemented_by` is not allowed",
    "extern": "`extern` is not allowed", "native_decide": "`native_decide` is not allowed",
    "ofReduceBool": "`ofReduceBool` is not allowed", "ofReduceNat": "`ofReduceNat` is not allowed",
    "run_cmd": "`run_cmd` is not allowed", "run_elab": "`run_elab` is not allowed", "run_meta": "`run_meta` is not allowed",
    "run_tac": "`run_tac` is not allowed", "by_elab": "`by_elab` is not allowed",
    "initialize": "`initialize` is not allowed", "builtin_initialize": "`builtin_initialize` is not allowed",
    "elab": "`elab` is not allowed", "elab_rules": "`elab_rules` is not allowed",
    "macro": "`macro` is not allowed", "macro_rules": "`macro_rules` is not allowed",
    "syntax": "`syntax` is not allowed", "declare_syntax_cat": "`declare_syntax_cat` is not allowed",
    "simproc": "`simproc` is not allowed", "dsimproc": "`dsimproc` is not allowed",
    "simproc_decl": "`simproc_decl` is not allowed", "dsimproc_decl": "`dsimproc_decl` is not allowed",
    "unif_hint": "`unif_hint` is not allowed", "notation3": "`notation3` is not allowed (use `local notation`)",
    "export": "`export` is not allowed", "sorry": "`sorry` is not allowed", "admit": "`admit` is not allowed",
    "addDecl": "`addDecl` is not allowed", "modifyEnv": "`modifyEnv` is not allowed",
    # tokens of the task's official verifier (its lean_security.py FORBIDDEN, and score.py
    # FORBIDDEN_ANYWHERE and META_DECL) that the list above did not have, and `private` (the claim's modules are
    # copied into one file, where private names of different modules would clash).
    "sorryAx": "`sorryAx` is not allowed", "skipKernelTC": "`skipKernelTC` is not allowed",
    "admitGoal": "`admitGoal` is not allowed", "byAsSorry": "`byAsSorry` is not allowed",
    "command_elab": "`command_elab` is not allowed", "term_elab": "`term_elab` is not allowed",
    "tactic_elab": "`tactic_elab` is not allowed", "builtin_command_elab": "`builtin_command_elab` is not allowed",
    "builtin_term_elab": "`builtin_term_elab` is not allowed", "builtin_tactic": "`builtin_tactic` is not allowed",
    "builtin_macro": "`builtin_macro` is not allowed", "notation": "`notation` is not allowed (the official "
    "verifier rejects every notation declaration)", "private": "`private` is not allowed (use a "
    "`protected` declaration or a distinct name inside `Pool.<id>`)",
}
# The official verifier's patterns, verbatim (the task verifier's lean_security.py and score.py). They are applied to
# the comment- and string-stripped source as a final check: a merged module must pass them when it is copied into
# the official Task/Basic.lean.
OFFICIAL_FORBIDDEN = re.compile(
    r"\b(?:axiom|sorryAx|run_cmd|run_tac|run_elab|by_elab|elab|elab_rules|"
    r"macro|macro_rules|syntax|notation|initialize|builtin_initialize|"
    r"unsafe|extern|implemented_by|skipKernelTC|admitGoal|byAsSorry|"
    r"command_elab|term_elab|tactic_elab|builtin_command_elab|"
    r"builtin_term_elab|builtin_tactic|builtin_macro)\b|#\s*(?:eval|exec|exit|compile)\b")
OFFICIAL_ANYWHERE = re.compile(r"\b(axiom|sorryAx|native_decide|admitGoal|byAsSorry|skipKernelTC|implemented_by)\b")
OFFICIAL_META_DECL = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(scoped\s+|local\s+|private\s+)?"
                               r"(notation|macro|syntax|elab|macro_rules|initialize)\b")
if TASK.get("native_decide"):
    # this task's official rules allow `native_decide` (the judge whitelists Lean.ofReduceBool and
    # Lean.trustCompiler, which config "allowed_axioms" then lists too).
    for _w in ("native_decide", "ofReduceBool"):
        FORBIDDEN_WORDS.pop(_w, None)
    OFFICIAL_ANYWHERE = re.compile(r"\b(axiom|sorryAx|admitGoal|byAsSorry|skipKernelTC|implemented_by)\b")
CHECK_CLASS = {
    "path": "trust", "symlink": "trust", "reserved_file": "trust", "file_type": "trust", "whitelist": "trust",
    "import": "trust", "kernel": "trust", "axiom": "trust", "namespace": "trust", "decl_kind": "trust",
    "fingerprint": "trust", "official": "trust",
    "header": "quality", "structure": "quality", "size": "quality", "lines": "quality", "build": "quality",
    "timeout": "quality", "claim_missing": "quality", "scope": "quality", "claim_slot": "quality", "link": "quality", "dependency": "quality",
}


def V(code, msg):
    return {"code": code, "msg": msg}


def failure_class(violations):
    """Choir's classification (orchestrator/salvage.py classify_failure): any TRUST failure, or any unregistered
    code, makes the submission unsafe to seed a rescue from; only all-QUALITY failures are a near miss."""
    codes = {v["code"] for v in violations}
    if not codes:
        return "near_miss"
    if all(CHECK_CLASS.get(c) == "quality" for c in codes):
        return "near_miss"
    return "trust"


# ---------------------------------------------------------------------------------------------------- parsing
IDENT_CHAR = re.compile(r"[\w'!?₀-₉ₐ-ₜᵢ-ᵪⱼͰ-Ͽἀ-῿℀-⅏]")
CHAR_LIT = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")


def strip_comments(code):
    """Remove line comments, (nested) block comments and the contents of string and character literals (raw strings
    included); keep newlines and lengths, so positions still point at the right line. The `{...}` parts of
    interpolated strings (`s!"..."`, `m!"..."`, ...) are kept: they are code."""
    out, i, n, depth = [], 0, len(code), 0

    def blank(seg):
        return "".join("\n" if ch == "\n" else " " for ch in seg)
    while i < n:
        c = code[i]
        if depth:
            if code.startswith("/-", i):
                depth, i = depth + 1, i + 2
                out.append("  ")
            elif code.startswith("-/", i):
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        prev = code[i - 1] if i else " "
        if code.startswith("/-", i):
            depth, i = 1, i + 2
            out.append("  ")
            continue
        if code.startswith("--", i):
            j = code.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        if c == "'" and not IDENT_CHAR.match(prev):
            m = CHAR_LIT.match(code, i)
            if m:
                out.append("'" + blank(m.group(0)[1:-1]) + "'")
                i = m.end()
                continue
        if c == "r" and not IDENT_CHAR.match(prev) and re.match(r'r#*"', code[i:i + 40]):
            m = re.match(r'r(#*)"', code[i:])
            close = '"' + m.group(1)
            j = code.find(close, i + len(m.group(0)))
            j = n if j < 0 else j + len(close)
            seg = code[i:j]
            out.append(seg[:len(m.group(0))] + blank(seg[len(m.group(0)):]))
            i = j
            continue
        if c == '"':
            interp = prev == "!"
            j = i + 1
            buf = ['"']
            while j < n and code[j] != '"':
                if code[j] == "\\" and j + 1 < n:
                    buf.append(blank(code[j:j + 2]))
                    j += 2
                    continue
                if interp and code[j] == "{":
                    k, d = j, 0
                    while k < n:
                        if code[k] == "{":
                            d += 1
                        elif code[k] == "}":
                            d -= 1
                            if d == 0:
                                break
                        k += 1
                    buf.append(code[j:k + 1])
                    j = k + 1
                    continue
                buf.append("\n" if code[j] == "\n" else " ")
                j += 1
            buf.append('"' if j < n else "")
            out.append("".join(buf))
            i = j + 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def parse_pr_md(text):
    """Header: `key: value` lines at the top (until the first blank line); the rest is the description."""
    lines = text.splitlines()
    head, i = {}, 0
    while i < len(lines) and lines[i].strip():
        m = re.match(r"^\s*([A-Za-z_]+)\s*:\s*(.*)$", lines[i])
        if m and m.group(1).lower() in HEADER_KEYS:
            head[m.group(1).lower()] = m.group(2).strip()
        i += 1
    body = "\n".join(lines[i:]).strip()
    for k in ("tags", "depends", "challenges"):
        head[k] = [x for x in re.split(r"[\s,]+", head.get(k, "")) if x]
    claims = []
    for m in CLAIM_RX.finditer(body):
        claims.append({"decl": m.group(1).strip().strip("`"), "slot": m.group(2),
                       "text": (m.group(3) or "").strip()[:500]})
    return head, body, claims


def pr_files(pr_dir):
    """Relative paths of the files of a PR directory. Symbolic links (to files or directories) are listed too, so the
    structure check can refuse them; they are never followed."""
    files = []
    for root, dirs, fs in os.walk(pr_dir, followlinks=False):
        keep = []
        for d in dirs:
            if d in (".lake", "__pycache__"):
                continue
            if os.path.islink(os.path.join(root, d)):
                files.append(os.path.relpath(os.path.join(root, d), pr_dir))
            else:
                keep.append(d)
        dirs[:] = keep
        for f in fs:
            files.append(os.path.relpath(os.path.join(root, f), pr_dir))
    return sorted(files)


def normalise(text, pr_id):
    """The PR's own id is replaced by a placeholder, so that the same content under a new PR id (a resubmission, a
    rescue) has the same hash."""
    return re.sub(r"\b" + re.escape(pr_id) + r"\b", "PSELF", text) if pr_id else text


def content_hash(pr_dir, pr_id=None):
    """Hash of the Lean files and the PR description (whitespace-normalised, own PR id replaced), ignoring the
    header (title, tags, links)."""
    pr_id = pr_id or os.path.basename(os.path.normpath(pr_dir))
    if not ID_RX.match(pr_id):
        pr_id = None
    h = hashlib.sha256()
    for rel in pr_files(pr_dir):
        p = os.path.join(pr_dir, rel)
        if os.path.islink(p):
            h.update(b"LINK\0" + rel.encode() + b"\0")
        elif rel.endswith(".lean"):
            txt = normalise(open(p, errors="replace").read(), pr_id)
            h.update(rel.encode() + b"\0" + re.sub(r"\s+", " ", txt).encode() + b"\0")
        elif rel == "PR.md":
            _, body, _ = parse_pr_md(open(p, errors="replace").read())
            h.update(b"PR.md\0" + re.sub(r"\s+", " ", normalise(body, pr_id)).encode() + b"\0")
    return h.hexdigest()


def modules_of(pr_id, pr_dir):
    return [f"Pool.{pr_id}." + rel[:-5].replace(os.sep, ".") for rel in pr_files(pr_dir)
            if rel.endswith(".lean") and not os.path.islink(os.path.join(pr_dir, rel))]


# ---------------------------------------------------------------------------------------------------- layer 1+2
def check_structure(pr_id, pr_dir, merged_ids, pool_status, gcfg, prs=None, author=None):
    """Layers 1 and 2. gcfg: limits (max_file_bytes, max_files, max_pr_bytes, max_lines). prs (harness only):
    {id: {author, status, near_miss, failure_class}} of all PRs, to check `revises:` / `rescues:`. Returns
    (violations, info)."""
    v = []
    if not ID_RX.match(pr_id):
        v.append(V("path", f"bad PR id {pr_id}"))
    if os.path.islink(pr_dir):
        return [V("symlink", f"Pool/{pr_id} is a symbolic link")], {}
    if not os.path.isdir(pr_dir):
        return [V("path", f"PR directory Pool/{pr_id}/ not found")], {}
    files = pr_files(pr_dir)
    total, lean_lines = 0, 0
    for rel in files:
        p = os.path.join(pr_dir, rel)
        if os.path.islink(p):
            v.append(V("symlink", f"{rel}: symbolic links are not allowed"))
            continue
        if os.path.basename(rel).lower() in RESERVED_FILES:
            v.append(V("reserved_file", f"{rel}: this file name is reserved"))
            continue
        sz = os.path.getsize(p)
        total += sz
        if sz > gcfg["max_file_bytes"]:
            v.append(V("size", f"{rel}: {sz} bytes (limit {gcfg['max_file_bytes']})"))
        if rel.endswith(".lean"):
            parts = rel[:-5].split(os.sep)
            if not all(MOD_PART.match(x) for x in parts):
                v.append(V("file_type", f"{rel}: module path components must look like `Name` (letters, digits, _; "
                                        "capitalised)"))
            lean_lines += open(p, errors="replace").read().count("\n") + 1
        elif not rel.endswith(".md"):
            v.append(V("file_type", f"{rel}: only .lean modules and .md files are allowed in a PR"))
    if len(files) > gcfg["max_files"]:
        v.append(V("size", f"{len(files)} files (limit {gcfg['max_files']})"))
    if total > gcfg["max_pr_bytes"]:
        v.append(V("size", f"{total} bytes in total (limit {gcfg['max_pr_bytes']})"))
    if "PR.md" not in files:
        return v + [V("header", "PR.md is missing")], {}
    head, body, claims = parse_pr_md(open(os.path.join(pr_dir, "PR.md"), errors="replace").read())
    typ = head.get("type", "").lower()
    if typ not in PR_TYPES:
        v.append(V("header", f"PR.md: `type:` must be one of {', '.join(PR_TYPES)} (got {typ!r})"))
    if not head.get("title"):
        v.append(V("header", "PR.md: `title:` is missing"))
    if not head.get("tags") or len(head["tags"]) > 6:
        v.append(V("header", "PR.md: `tags:` needs 1 to 6 short words naming the direction of the work"))
    if len(body) < 40:
        v.append(V("header", "PR.md: the description (after the header and a blank line) is missing or too short"))
    if re.search(r"\bA\d{2}\b", head.get("title", "")) or re.search(r"(?i)\b(agent|author)\s+A\d{2}\b", body):
        v.append(V("header", "PR.md: do not name agents (A01, A02, ...); reviews are anonymous"))
    lean = [f for f in files if f.endswith(".lean") and not os.path.islink(os.path.join(pr_dir, f))]
    if typ not in BIG_TYPES and lean_lines > gcfg.get("max_lines", 800):
        v.append(V("lines", f"{lean_lines} lines of Lean (limit {gcfg.get('max_lines', 800)} for a {typ} PR; only "
                            "claim and conditional PRs may be larger): split it into smaller PRs"))
    if typ in ("definition", "bridge") and "Tests.lean" not in lean:
        v.append(V("structure", f"a {typ} PR needs Tests.lean: examples showing the definitions behave as intended "
                                "(positive and negative controls)"))
    if typ in BIG_TYPES:
        if "Statement.lean" not in lean:
            v.append(V("structure", f"a {typ} PR needs Statement.lean: the definitions it relies on and the main "
                                    "statements, separate from the proofs"))
        if not claims:
            v.append(V("structure", f"a {typ} PR needs CLAIM lines in PR.md: `CLAIM: <Lean name> | slot: {SLOT_WORDS} | <text>`"))
    elif claims:
        v.append(V("header", f"CLAIM lines are only for claim and conditional PRs (this one is a {typ} PR); remove "
                             "them from PR.md"))
    if typ != "note" and not lean:
        v.append(V("structure", f"a {typ} PR needs at least one Lean module"))
    if typ == "note" and lean:
        v.append(V("structure", "a note PR contains Markdown only"))
    if typ == "challenge" and not head.get("challenges"):
        v.append(V("header", "a challenge PR needs `challenges:` (the merged PR ids or Lean names it disputes)"))
    for k in ("revises", "rescues"):
        if head.get(k) and not ID_RX.match(head[k]):
            v.append(V("link", f"PR.md: `{k}:` must be one PR id like P0012"))
    if typ == "rescue" and not head.get("rescues"):
        v.append(V("link", "a rescue PR needs `rescues:` (the rejected PR id)"))
    if prs is not None:
        r = head.get("revises")
        if r and ID_RX.match(r):
            x = prs.get(r)
            if not x or x.get("author") != author:
                v.append(V("link", f"revises: {r} is not one of your PRs"))
            elif x.get("status") not in ("rejected", "conflict", "withdrawn", "gate_failed"):
                v.append(V("link", f"revises: {r} is {x.get('status')}; only a rejected, conflicting or withdrawn PR "
                                   "can be revised by a new PR"))
            elif x.get("failure_class") == "trust":
                v.append(V("link", f"revises: {r} failed for an integrity reason; start from scratch instead"))
            else:
                depth, cur, seen = 1, x, {r}
                while cur.get("revises") and cur["revises"] in prs and cur["revises"] not in seen:
                    seen.add(cur["revises"])
                    cur = prs[cur["revises"]]
                    depth += 1
                if depth > gcfg.get("max_resubmits", 3):
                    v.append(V("link", f"revises: {r} already has {depth - 1} revision(s) after rejections; a line of "
                                       f"work may be resubmitted at most {gcfg.get('max_resubmits', 3)} times. "
                                       "Change the approach (a new PR without `revises:`)"))
        r = head.get("rescues")
        if r and ID_RX.match(r):
            x = prs.get(r)
            if not x or x.get("status") != "rejected":
                v.append(V("link", f"rescues: {r} is not a rejected PR"))
            elif x.get("failure_class") not in ("near_miss", "text"):
                v.append(V("link", f"rescues: {r} cannot be rescued (an integrity failure, or a defect shown by "
                                   "valid compiled evidence: change the statement and submit a new PR instead)"))
    for t in head.get("challenges", []):
        if ID_RX.match(t) and t not in merged_ids:
            v.append(V("link", f"challenges: {t} is not a merged PR"))
    # layer 2: command whitelist
    for rel in lean:
        v += whitelist(pr_id, rel, open(os.path.join(pr_dir, rel), errors="replace").read(), merged_ids, pool_status)
    return v, {"type": typ, "head": head, "body": body, "claims": claims, "files": files,
               "modules": modules_of(pr_id, pr_dir), "bytes": total, "lines": lean_lines}


def _pre(s, lines, pos):
    ln = lines[s.count("\n", 0, pos)]
    return ln[: pos - (s.rfind("\n", 0, pos) + 1)]


def whitelist(pr_id, rel, code, merged_ids, pool_status, evidence=False):
    """Command whitelist on the comment- and string-stripped source. evidence=True: a reviewer's evidence file
    (may import the PR under review; may not declare anything outside its own namespace rules)."""
    v = []
    s = strip_comments(code)
    lines = s.split("\n")

    def where(pos):
        return f"{rel}:{s.count(chr(10), 0, pos) + 1}"
    for w, why in FORBIDDEN_WORDS.items():
        for m in re.finditer(r"(?<![\w.'])" + re.escape(w) + r"(?![\w'!?])", s):
            v.append(V("whitelist", f"{where(m.start())}: {why}"))
    for m in re.finditer(r"(?<![\w.'])#(eval|exit|compile|reduce|exec)\b", s):
        v.append(V("whitelist", f"{where(m.start())}: `#{m.group(1)}` is not allowed"))
    for m in re.finditer(r"(?m)^[ \t]*(module|meta|public)\b", s):
        v.append(V("whitelist", f"{where(m.start())}: the module system (`{m.group(1)}`) is not used in the pool"))
    # instances: only local / scoped (or `deriving instance`)
    for m in re.finditer(r"(?<![\w.'])instance(?![\w'])", s):
        pre = _pre(s, lines, m.start())
        if re.search(r"\b(local|scoped)\s+$", pre) or re.search(r"\bderiving\s+$", pre):
            continue
        if re.search(r"\[[^\]]*$", pre):     # inside an attribute list: handled below
            continue
        v.append(V("whitelist", f"{where(m.start())}: global `instance` declarations are not allowed (use `local "
                                "instance` or `scoped instance`): they would change how later statements of other "
                                "agents elaborate"))
    for m in re.finditer(r"(?<![\w.'])(infix|infixl|infixr|prefix|postfix)(?![\w'])", s):
        if re.search(r"\b(local|scoped)\s+$", _pre(s, lines, m.start())):
            continue
        v.append(V("whitelist", f"{where(m.start())}: global `{m.group(1)}` is not allowed (use `local "
                                f"{m.group(1)}`)"))
    # attributes: @[...] and `attribute [...] names`
    for m in re.finditer(r"@\[([^\]]*)\]|(?<![\w.'])attribute\s*\[([^\]]*)\]([^\n]*)", s):
        standalone = m.group(1) is None
        targets = (m.group(3) or "").split() if standalone else []
        for a in (m.group(2) if standalone else m.group(1)).split(","):
            a = a.strip()
            if not a:
                continue
            scoped = bool(re.match(r"^(local|scoped)\b", a))
            name = re.split(r"[\s(]", re.sub(r"^(local|scoped)\s+", "", a))[0].lstrip("-")
            if scoped and (name in ALLOWED_ATTRS or name in LOCAL_ONLY_ATTRS):
                continue
            if name in LOCAL_ONLY_ATTRS:
                v.append(V("whitelist", f"{where(m.start())}: attribute `{name}` is allowed only as `local` or "
                                        f"`scoped` (e.g. `attribute [local {name}] ...`, or pass the lemma to the "
                                        "tactic directly): globally it changes other agents' proofs"))
            elif name not in ALLOWED_ATTRS:
                v.append(V("whitelist", f"{where(m.start())}: attribute `{name}` is not allowed (allowed: "
                                        f"{', '.join(sorted(ALLOWED_ATTRS))}; and as local/scoped: "
                                        f"{', '.join(sorted(LOCAL_ONLY_ATTRS))})"))
            elif standalone and not scoped:
                for t in targets:
                    if not t.startswith((f"Pool.{pr_id}.", f"_root_.Pool.{pr_id}.")) and "." in t:
                        v.append(V("whitelist", f"{where(m.start())}: `attribute [{name}] {t}` changes a "
                                                "declaration outside this PR; only this PR's own declarations "
                                                "(or `local`) may get attributes"))
    for m in re.finditer(r"(?<![\w.'])set_option\s+([\w.]+)", s):
        if not OK_SET_OPTION.match(m.group(1)):
            v.append(V("whitelist", f"{where(m.start())}: `set_option {m.group(1)}` is not allowed"))
    # imports
    pool_import = False
    for m in re.finditer(r"(?m)^[ \t]*import\s+([^\n]+)", s):
        for mod in m.group(1).split():
            if re.match(r"^[\w.]+$", mod) and mod.split(".")[0] in ALLOWED_IMPORT_ROOTS:
                continue
            mm = re.match(r"^Pool\.(P\d{4})(\.[\w.]+)?$", mod)
            if mod == "Pool" and not evidence:   # a claim is exported with every module it imports
                v.append(V("import", f"{where(m.start())}: import the pool modules you use (for example "
                                     "`Pool.P0042.Main`), not the root `Pool`: a claim is exported into one file "
                                     "together with every module it imports, and the root imports all merged "
                                     "modules"))
                continue
            if mod in ("Pool.Prelude", "Pool"):
                pool_import = True
                continue
            if mm and (mm.group(1) == pr_id or mm.group(1) in merged_ids):
                pool_import = True
                if mm.group(1) != pr_id and pool_status.get(mm.group(1)) in ("retracted",):
                    v.append(V("dependency", f"{where(m.start())}: {mm.group(1)} has been retracted; do not build on "
                                             "it"))
                continue
            v.append(V("import", f"{where(m.start())}: import `{mod}` is not allowed (Mathlib modules, Pool.Prelude, "
                                 "merged pool modules, and this PR's own modules)"))
    if not pool_import and not evidence:
        v.append(V("import", f"{rel}: every module must import `Pool.Prelude` (or another pool module, which imports "
                             "it)"))
    # every namespace/section must be closed in the same file (the module is copied into Task/Basic.lean
    # inside its own `section ... end`), and the official verifier's own patterns must not match.
    depth = 0
    for m in re.finditer(r"(?m)^[ \t]*(?:(?:noncomputable\s+)?(namespace|section|mutual)\b([ \t]+[\w.']+)?|(end)\b"
                         r"([ \t]+[\w.']+)?)[ \t]*$", s):
        if m.group(1) == "namespace":
            depth += len(m.group(2).split(".")) if m.group(2) else 1
        elif m.group(1) in ("section", "mutual"):   # `mutual ... end` closes with a bare `end` too
            depth += 1
        else:
            depth -= len(m.group(4).split(".")) if m.group(4) else 1
    if depth != 0 and not evidence:
        v.append(V("scope", f"{rel}: every `namespace` and `section` (including `noncomputable section`) must be "
                            "closed by `end` in the same file"))
    for rx, what in ((OFFICIAL_FORBIDDEN, "a token the official verifier forbids"),
                     (OFFICIAL_ANYWHERE, "a token the official verifier forbids"),
                     (OFFICIAL_META_DECL, "a notation/macro/syntax/elab declaration, which the official "
                                         "verifier forbids")):
        for m in rx.finditer(s):
            v.append(V("official", f"{where(m.start())}: `{m.group(0).strip()}` is {what}"))
    return v


def fmt(violations):
    return [x["msg"] for x in violations]
