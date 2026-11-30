"""The pool gate: machine checks a PR must pass before peers review it, and again at merge time.

A PR is the directory Pool/<id>/ of its author's workspace: Lean modules Pool.<id>.*, plus PR.md (header + description).
Nothing else of the author's workspace is taken, so a PR can only add files (layer 1 of the design).

Layers:
1. Structure: PR.md header (type, title, tags, links), file names and sizes, type-specific files (definition ->
   Tests.lean, claim -> Statement.lean and CLAIM lines, challenge -> targets), line limit for small PRs.
2. Command whitelist on the comment- and string-stripped sources (no Lean elaboration, nothing of the PR runs).
3. Build: a copy of the pool at HEAD (with its prebuilt outputs) plus the PR, offline, read-only root; then a check
   file importing the pool root and every PR module, so name clashes with merged modules surface.
4. Trusted check (fresh container, workspace read-only): kernel replay of every PR module, then an inventory of its
   constants: all must be in the namespace Pool.<id> (auxiliary constants Lean realizes for other declarations,
   such as `List.length.eq_def`, excepted), none may be an axiom, and none may depend on an axiom outside config
   "allowed_axioms" (this catches sorryAx).
5. Fingerprints: recorded at merge (pool.py) and recomputed after every merge.
Identical resubmissions (same content hash, own PR id normalised, as any earlier submission) are refused before
building. Every report records the gate version (hash of the gate code and its configuration), so results can be
re-scored after a verifier fix (EinsteinArena's practice).
"""
import hashlib, json, os, re, shutil, subprocess, sys, time, uuid

import sandbox
from common import C, CFG, CHECK_DIR, TOOLS

sys.path.insert(0, TOOLS)
from gate_rules import (V, check_structure, content_hash, failure_class, fmt,  # noqa: E402,F401
                        modules_of, pr_files, whitelist)   # modules_of, pr_files: used through gate.* elsewhere

# Auxiliary constants that Lean realizes on demand for an existing declaration, inside the module that needs them
# (`unfold`, `fun_induction`, `simp`, `split`, ...); their base may live anywhere.
REALIZED = re.compile(r"\.(eq_def|eq_\d+|eq_unfold|induct|induct_unfolding|mutual_induct|fun_cases|fun_cases_unfolding"
                      r"|congr_simp|congr_eq_\d+|splitter|match_\d+\.(eq_\d+|splitter|congr_eq_\d+))$")
AUTO_SUFFIX = re.compile(r"\.(rec|recOn|casesOn|noConfusion|noConfusionType|ctorIdx|below|brecOn|binductionOn|ibelow"
                         r"|inj|injEq|sizeOf_spec|mk\.inj|mk\.injEq|mk\.sizeOf_spec|ext_iff|eq_\d+|eq_def|match_\d+"
                         r"|proof_\d+|_sizeOf_\d+|_sizeOf_inst|toCtorIdx|ofNat|toNat|induct|induct_unfolding"
                         r"|mutual_induct|fun_cases|fun_cases_unfolding|congr_simp|congr_eq_\d+|splitter|eq_unfold)$|\._")


def gate_version():
    h = hashlib.sha256()
    for p in (os.path.join(C, "scripts", "gate.py"), os.path.join(TOOLS, "gate_rules.py"),
              os.path.join(CHECK_DIR, "TrustedCheck.lean")):
        h.update(open(p, "rb").read())
    h.update(json.dumps([CFG["gate"], CFG["allowed_axioms"], CFG["image"]], sort_keys=True).encode())
    return h.hexdigest()[:16]


def realized_elsewhere(name, pr_id):
    return bool(REALIZED.search(name)) and not name.startswith(f"Pool.{pr_id}.")


def unique(name):
    return f"{name}-{uuid.uuid4().hex[:6]}"


def run_container(argv_fn, name, timeout):
    """docker_run with a unique container name (a container left over from a crash cannot collide)."""
    n = unique(name)
    subprocess.run(["docker", "rm", "-f", n], capture_output=True)
    out, rc, to = sandbox.docker_run(argv_fn(n), timeout, n)
    subprocess.run(["docker", "rm", "-f", n], capture_output=True)
    return out, rc, to


def docker_failed(out, rc):
    """The container itself failed (could not start, was killed for memory): a harness problem, not a verdict."""
    return rc in (125, 126, 127, 137) or "Error response from daemon" in out or "docker: " in out[:300]


# ---------------------------------------------------------------------------------------------------- layer 3+4
def copy_tree(src, dst):
    if os.path.exists(dst):
        subprocess.run(["chmod", "-R", "u+w", dst], capture_output=True)
        shutil.rmtree(dst)
    subprocess.run(["cp", "-a", "--reflink=auto", src, dst], check=True)


def prepare_ws(pool_repo, pr_id, pr_dir, work):
    """Copy the pool at HEAD (with prebuilt outputs, without .git) and the PR into work/ws."""
    ws = os.path.join(work, "ws")
    os.makedirs(work, exist_ok=True)
    copy_tree(pool_repo, ws)
    shutil.rmtree(os.path.join(ws, ".git"), ignore_errors=True)
    for e in ("packages", "config"):
        p = os.path.join(ws, ".lake", e)
        if os.path.islink(p) or os.path.isfile(p):
            os.remove(p)
        elif os.path.isdir(p):
            shutil.rmtree(p)
    dst = os.path.join(ws, "Pool", pr_id)
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(pr_dir, dst, symlinks=True, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
    return ws


def build_and_check(ws, pr_id, modules, name):
    """Layer 3 (build) and layer 4 (trusted check). Returns a dict."""
    t0 = time.time()
    rep = {"modules": modules, "built": True, "build_errors": [], "build_tail": "", "replay": {}, "inventory": [],
           "checker_errors": [], "violations": []}
    if not modules:
        rep["wall_s"] = 0
        return rep
    gc = "import Pool\n" + "".join(f"import {m}\n" for m in modules)
    open(os.path.join(ws, "GateCheck.lean"), "w").write(gc)
    bt = CFG["gate"]["build_timeout_s"]
    cmd = (f"timeout {bt} lake build Pool {' '.join(modules)} 2>&1 | grep -v '^trace:' | tail -c 60000; "
           f"r=${{PIPESTATUS[0]}}; echo \"__BUILD_RC=$r\"; "
           f"timeout 900 lake env lean GateCheck.lean 2>&1 | tail -c 20000; echo \"__CHECKFILE_RC=${{PIPESTATUS[0]}}\"")
    out, rc, to = run_container(lambda n: sandbox.gate_command(n, ws, cmd, check=False), f"{name}-build", bt + 1200)
    m1 = re.search(r"__BUILD_RC=(\d+)", out)
    m2 = re.search(r"__CHECKFILE_RC=(\d+)", out)
    rep["build_tail"] = out[-12000:]
    if not to and (not m1 or not m2) and docker_failed(out, rc):
        rep["checker_errors"].append(f"build container failed (rc {rc}): {out[-300:]}")
        rep["wall_s"] = round(time.time() - t0, 1)
        return rep
    rep["build_errors"] = re.findall(r"^.*error:.*$", out, re.M)[:60]
    rep["built"] = bool(m1 and m1.group(1) == "0" and m2 and m2.group(1) == "0" and not to)
    if to:
        rep["build_errors"].append(f"build timed out after {bt} s")
        rep["timeout"] = True
    if not rep["built"]:
        rep["wall_s"] = round(time.time() - t0, 1)
        return rep
    os.remove(os.path.join(ws, "GateCheck.lean"))
    script = "; ".join(f"lake env lean --run /check/TrustedCheck.lean --replay {m} 2>&1 | tail -c 20000; "
                       f"echo '{{\"exited\": \"{m}\", \"code\": '${{PIPESTATUS[0]}}'}}'" for m in modules)
    script += ("; lake env lean --run /check/TrustedCheck.lean --inventory " + " ".join(modules) + " -- Pool"
               + " 2>&1; echo '{\"exited\": \"inventory\", \"code\": '$?'}'")
    out, rc, to = run_container(lambda n: sandbox.gate_command(n, ws, script, workspace_ro=True), f"{name}-check",
                                900 + 300 * len(modules))
    done = None
    for line in out.splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if not isinstance(j, dict):
            continue
        if "replay" in j:
            rep["replay"][j["replay"]] = j
        elif "const" in j:
            rep["inventory"].append(j)
        elif j.get("done"):
            done = j
        elif j.get("module") and j.get("error"):
            rep["checker_errors"].append(f"inventory: module {j['module']}: {j['error']}")
    for m in modules:
        if m not in rep["replay"]:
            rep["checker_errors"].append(f"{m}: no replay result (checker crashed or ran out of memory)")
        elif not rep["replay"][m].get("ok"):
            rep["violations"].append(V("kernel", f"{m}: REJECTED by the kernel re-check: "
                                                 f"{str(rep['replay'][m].get('error'))[:500]}"))
    if done is None:
        rep["checker_errors"].append("inventory: no result (checker crashed or ran out of memory)")
    elif done.get("count") != len(rep["inventory"]):
        rep["checker_errors"].append(f"inventory: {len(rep['inventory'])} constants read, {done.get('count')} "
                                     "reported (output lost)")
    allowed = set(CFG["allowed_axioms"])
    ns = (f"Pool.{pr_id}.", f"_private.Pool.{pr_id}.")
    for c in rep["inventory"]:
        n = c["const"]
        if not n.startswith(ns) and not realized_elsewhere(n, pr_id):
            rep["violations"].append(V("namespace", f"{n}: every constant of the PR must be in the namespace "
                                                    f"Pool.{pr_id}"))
        if c.get("kind") in ("axiom", "opaque"):
            rep["violations"].append(V("decl_kind", f"{n}: {c['kind']} declarations are not allowed"))
        bad = sorted(set(c.get("axioms") or []) - allowed)
        if bad:
            rep["violations"].append(V("axiom", f"{n}: depends on {', '.join(bad)} (only "
                                                f"{', '.join(sorted(allowed))} are allowed)"))
    rep["wall_s"] = round(time.time() - t0, 1)
    return rep


def user_decls(inventory):
    return [c for c in inventory if not AUTO_SUFFIX.search(c["const"]) and c.get("kind") != "recursor"]


def run(pr_id, pr_dir, pool, work, name, prior_hashes, prs=None, author=None):
    """Full gate for one submission. pool: the Pool object. prior_hashes: {hash: "<pr>/<attempt>"} of earlier
    submissions. prs/author: for checking `revises:` and `rescues:` (see gate_rules.check_structure)."""
    t0 = time.time()
    rep = {"pr": pr_id, "t": time.time(), "gate_version": gate_version()}
    h = content_hash(pr_dir, pr_id)
    rep["hash"] = h
    if h in prior_hashes:
        rep.update(status="identical", stage="hash", violations=[V("identical", "identical to an earlier submission "
                                                                                f"({prior_hashes[h]})")], wall_s=0)
        return rep
    gcfg = dict(CFG["gate"])
    with pool.lock:
        merged, status = set(pool.merged_ids()), pool.status_map()
    viol, info = check_structure(pr_id, pr_dir, merged, status, gcfg, prs=prs, author=author)
    rep.update({k: info.get(k) for k in ("type", "claims", "files", "modules", "bytes", "lines")})
    rep["header"] = info.get("head")
    if viol:
        rep.update(status="failed", stage="structure", violations=viol, wall_s=round(time.time() - t0, 1))
        rep["failure_class"] = failure_class(viol)
        return rep
    with pool.lock:   # a merge never runs while the pool is being copied
        rep["head"] = pool.head()
        ws = prepare_ws(pool.repo, pr_id, pr_dir, work)
    b = build_and_check(ws, pr_id, info["modules"], name)
    rep.update({k: b[k] for k in ("built", "build_errors", "build_tail", "replay", "checker_errors")})
    rep["inventory"] = b["inventory"]
    viol = list(b["violations"])
    if not b["built"] and not b["checker_errors"]:
        viol.append(V("timeout" if b.get("timeout") else "build", "the PR does not build on the current pool"))
    if b["built"] and not b["checker_errors"]:
        names = {c["const"] for c in b["inventory"]}
        for cl in info["claims"] or []:
            cl["present"] = cl["decl"] in names
            if not cl["present"]:
                viol.append(V("claim_missing", f"CLAIM {cl['decl']}: no such declaration in this PR"))
        with pool.lock:
            viol += [V("dependency", x) for x in pool.dependency_violations(b["inventory"])]
    if b["checker_errors"]:
        status, stage = "harness_error", "check"
    elif not b["built"]:
        status, stage = "failed", "build"
    elif viol:
        status, stage = "failed", "check"
    else:
        status, stage = "passed", "done"
    rep.update(status=status, stage=stage, violations=viol, ws=ws, wall_s=round(time.time() - t0, 1))
    if status == "failed":
        rep["failure_class"] = failure_class(viol)
    return rep


def render(rep):
    """The machine report the author (and later the reviewers) read."""
    L = [f"=== Gate report for {rep['pr']} (pool HEAD {str(rep.get('head', ''))[:10]}; gate version "
         f"{rep.get('gate_version', '?')}) ==="]
    st = rep.get("status")
    if st == "identical":
        L.append("REFUSED: " + fmt(rep["violations"])[0] + ". Identical resubmissions (same Lean files and description, "
                 "whatever the PR id) are not checked or reviewed.")
        return "\n".join(L)
    L.append(f"type: {rep.get('type')}; files: {', '.join(rep.get('files') or [])}")
    if rep.get("stage") == "structure":
        L.append("FAILED at the structure / whitelist stage (nothing was built):")
        L += [f"  - {x}" for x in fmt(rep["violations"])[:60]]
        return "\n".join(L)
    if rep.get("modules"):
        L.append(f"build (pool HEAD + this PR, offline): {'OK' if rep.get('built') else 'FAILED'}")
        for e in (rep.get("build_errors") or [])[:20]:
            L.append(f"  {e[:400]}")
    if rep.get("checker_errors"):
        L.append("The checker itself failed (a harness problem, not a verdict on your PR; it will be retried): "
                 + "; ".join(rep["checker_errors"])[:1500])
    if rep.get("violations"):
        L.append("Violations:")
        L += [f"  - {x}" for x in fmt(rep["violations"])[:60]]
    inv = user_decls(rep.get("inventory") or [])
    if inv:
        L.append(f"Declarations ({len(inv)}; statements printed without notations; axioms walked):")
        for c in inv[:80]:
            ax = ", ".join(c.get("axioms") or []) or "none"
            L.append(f"  [{c['kind']}] {c['const']}   axioms: {ax}")
            L.append("      " + c["statement"].replace("\n", "\n      ")[:2500])
    for cl in rep.get("claims") or []:
        L.append(f"  CLAIM {cl['decl']} ({cl['direction']} bound: {cl['bound']}): "
                 f"{'found' if cl.get('present') else 'NOT FOUND'}")
    L.append(f"RESULT: {st.upper() if st else '?'}")
    L.append("Note: the gate checks compilation, the kernel re-check, axioms and the PR rules. Whether a statement "
             "means what its description says is for the peer reviewers.")
    return "\n".join(L)


# ---------------------------------------------------------------------------------------------------- evidence
EV_HEADER = re.compile(r"^\s*--\s*evidence:\s*(same|negation|other)\s+(\S+)(?:\s+(\S+))?\s*$", re.M)


def parse_evidence_header(text):
    m = EV_HEADER.search(text)
    if not m:
        return None
    kind, decl, target = m.group(1), m.group(2), m.group(3)
    if kind in ("same", "negation") and not target:
        return None
    return {"kind": kind, "decl": decl.strip("`"), "target": (target or "").strip("`") or None}


def check_evidence(gate_ws, pr_id, label, text, work, name, merged_ids, pool_status):
    """Compile one evidence file (a reviewer's, or an author's) against the PR's built workspace, as the module
    Pool.<pr>.Ev<label>, then check it with TrustedCheck --evidence. Returns a dict; `valid` means: it compiles, its
    declaration exists, uses no axiom beyond the standard ones, and its relation to the PR is the claimed one."""
    res = {"compiles": False, "valid": False, "t": time.time(), "gate_version": gate_version()}
    hd = parse_evidence_header(text)
    if not hd:
        res["output"] = ("no valid header line: the file must contain `-- evidence: same <decl> <target>`, "
                         "`-- evidence: negation <decl> <target>` or `-- evidence: other <decl>`")
        return res
    res.update(hd)
    wl = whitelist(pr_id, f"Evidence/{label}.lean", text, merged_ids | {pr_id}, pool_status, evidence=True)
    if wl:
        res["output"] = "refused by the whitelist: " + "; ".join(fmt(wl))[:1500]
        return res
    os.makedirs(work, exist_ok=True)
    ws = os.path.join(work, "ws")
    copy_tree(gate_ws, ws)
    mod = f"Pool.{pr_id}.Ev{label}"
    open(os.path.join(ws, "Pool", pr_id, f"Ev{label}.lean"), "w").write(text)
    out, rc, to = run_container(lambda n: sandbox.gate_command(
        n, ws, f"timeout 1200 lake build {mod} 2>&1 | grep -v '^trace:' | tail -c 8000; exit ${{PIPESTATUS[0]}}",
        check=False), f"{name}-evb", 1500)
    res["output"] = out[-6000:]
    if docker_failed(out, rc) and not to:
        res["harness_error"] = True
        return res
    if rc != 0 or to:
        return res
    res["compiles"] = True
    tgt = hd["target"] or "-"
    out2, rc2, _ = run_container(lambda n: sandbox.gate_command(
        n, ws, f"lake env lean --run /check/TrustedCheck.lean --evidence {mod} {hd['kind']} {hd['decl']} {tgt} "
               f"Pool.{pr_id} 2>&1 | tail -c 20000", workspace_ro=True), f"{name}-evc", 900)
    j = None
    for line in out2.splitlines():
        try:
            x = json.loads(line)
        except ValueError:
            continue
        if isinstance(x, dict) and "evidence" in x:
            j = x
    if j is None:
        res["harness_error"] = True
        res["output"] += "\nchecker: " + out2[-1500:]
        return res
    res["check"] = j
    bad = sorted(set(j.get("axioms") or []) - set(CFG["allowed_axioms"]))
    want = {"same": "same", "negation": "negation", "other": "mentions"}[hd["kind"]]
    problems = []
    if not j.get("found"):
        problems.append(f"declaration {hd['decl']} not found")
    if j.get("found") and j.get("kind") != "theorem":
        problems.append(f"{hd['decl']} is a {j.get('kind')}, not a theorem")
    if bad:
        problems.append(f"{hd['decl']} depends on {', '.join(bad)}")
    if hd["kind"] in ("same", "negation") and not j.get("target_found"):
        problems.append(f"target {hd['target']} not found")
    if j.get("found") and j.get("relation") != want:
        problems.append({"same": f"its statement is not the statement of {hd['target']} (write it as `theorem "
                                 f"{hd['decl']} : type_of% @{hd['target']} := ...`)",
                         "negation": f"its statement is not the negation of {hd['target']}",
                         "other": f"its statement does not mention any declaration of {pr_id}"}[hd["kind"]])
    res["problems"] = problems
    res["valid"] = not problems
    shutil.rmtree(work, ignore_errors=True)
    return res


def render_evidence(res):
    if not res:
        return "not yet compiled"
    if res.get("harness_error"):
        return "the harness could not check it (a harness problem; it will be retried)"
    if not res.get("compiles"):
        return "does NOT compile (or was refused): " + str(res.get("output", ""))[-800:]
    if res.get("valid"):
        rel = {"same": f"proves exactly the statement of {res.get('target')}",
               "negation": f"proves the negation of {res.get('target')}",
               "other": "mentions the PR's declarations"}[res["kind"]]
        return f"VALID: compiles, standard axioms only, {rel}"
    return "compiles but is NOT valid evidence: " + "; ".join(res.get("problems") or [])
