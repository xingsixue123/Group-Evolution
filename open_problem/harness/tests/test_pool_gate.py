"""Integration test of the pool and the gate with real Lean builds (docker), no LLM.
Run: sg docker -c "bash scripts/py.sh ../tests/test_pool_gate.py"   (outputs under smoke/test_pool_gate/)"""
import glob, os, shutil, subprocess, sys
os.environ.setdefault("GEVO_SMOKE", "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
import gate  # noqa: E402
from common import C  # noqa: E402
from gate_rules import fmt  # noqa: E402
from pool import Pool  # noqa: E402

RD = os.path.join(C, "smoke", "test_pool_gate")
if os.path.exists(RD):
    subprocess.run(["chmod", "-R", "u+w", RD]); shutil.rmtree(RD)
os.makedirs(RD)
pool = Pool(RD)
pool.init()
ok = True


def test(name, cond, extra=""):
    global ok
    print(("PASS " if cond else "FAIL ") + name + (f"  [{extra}]" if (extra and not cond) else ""), flush=True)
    ok &= bool(cond)


_keep = os.path.join(RD, "nogit", "pool", "repo")
os.makedirs(_keep)
open(os.path.join(_keep, "keep.txt"), "w").write("x")
try:
    Pool(os.path.join(RD, "nogit")).init()
    _refused = False
except RuntimeError:
    _refused = True
test("init refuses to delete an existing pool directory without .git", _refused and os.path.exists(os.path.join(_keep, "keep.txt")))


def mk(pid, files, header):
    d = os.path.join(RD, "src", pid)
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "PR.md"), "w").write(header + "\ntags: test\n\nA description that is long enough to pass the length check of the gate.\n")
    for f, code in files.items():
        open(os.path.join(d, f), "w").write(code)
    return d


hashes = {}


def run(pid, d):
    rep = gate.run(pid, d, pool, os.path.join(RD, "work", pid), f"msw-test-{pid.lower()}", hashes)
    if rep.get("hash") and rep["status"] in ("passed", "failed"):
        hashes.setdefault(rep["hash"], pid)
    return rep


def vmsg(rep):
    return fmt(rep.get("violations") or [])


d1 = mk("P0001", {"Defs.lean": "import Pool.Prelude\nnamespace Pool.P0001\ndef gapSum (l : List ℝ) : ℝ := (l.map fun x => x).sum\n"
                               "def f : ℕ → ℕ\n  | 0 => 0\n  | n + 1 => f n + 2\nend Pool.P0001\n",
                  "Tests.lean": "import Pool.P0001.Defs\nnamespace Pool.P0001\nexample : gapSum [] = 0 := by simp [gapSum]\nend Pool.P0001\n"},
        "type: definition\ntitle: gap sum")
r1 = run("P0001", d1)
test("definition PR passes the gate", r1["status"] == "passed", gate.render(r1)[-1500:])
test("the report records the gate version", bool(r1.get("gate_version")))
test("inventory lists gapSum with fingerprints", any(c["const"] == "Pool.P0001.gapSum" and c.get("type_hash") for c in r1.get("inventory", [])))
pool.merge("P0001", r1["ws"], r1["inventory"], {"type": "definition", "title": "gap sum"})
test("merged P0001", "P0001" in pool.merged_ids())
test("the ledger keeps fingerprints", pool.ledger["consts"]["Pool.P0001.gapSum"].get("type_hash"))
olean = glob.glob(os.path.join(pool.repo, ".lake", "build", "lib", "lean", "Pool", "P0001", "Defs.olean"))
test("the merge copied the PR's build outputs", bool(olean))

d2 = mk("P0002", {"L.lean": "import Pool.P0001.Defs\nnamespace Pool.P0002\n"
                            "theorem gapSum_nil : Pool.P0001.gapSum [] = 0 := by simp [Pool.P0001.gapSum]\n"
                            "theorem f_double (n : ℕ) : Pool.P0001.f n = 2 * n := by\n  fun_induction Pool.P0001.f n <;> simp_all; omega\n"
                            "theorem fact0 : Nat.factorial 0 = 1 := by unfold Nat.factorial; rfl\n"
                            "theorem len (l : List ℕ) : l.length = l.length := by fun_induction List.length l <;> rfl\n"
                            "end Pool.P0002\n"}, "type: lemma\ntitle: nil")
r2 = run("P0002", d2)
test("a lemma PR using unfold / fun_induction on other declarations passes (realized constants are not "
     "namespace violations)", r2["status"] == "passed", "; ".join(vmsg(r2))[:1500] + gate.render(r2)[-800:])
dep = [c for c in r2.get("inventory", []) if c["const"] == "Pool.P0002.gapSum_nil"]
test("statement edge to the merged definition", dep and "Pool.P0001.gapSum" in dep[0]["stmt_deps"], str(dep))
if r2["status"] == "passed":
    # A forged build output of another pool module in the gate workspace must not reach the pool.
    forged = os.path.join(r2["ws"], ".lake", "build", "lib", "lean", "Pool", "P0001", "FORGED.olean")
    open(forged, "w").write("x")
    pool.merge("P0002", r2["ws"], r2["inventory"], {"type": "lemma", "title": "nil"})
    test("a merge copies only the PR's own build outputs",
         not os.path.exists(os.path.join(pool.repo, ".lake", "build", "lib", "lean", "Pool", "P0001", "FORGED.olean")))
    test("realized constants of other declarations are not recorded as the PR's",
         "List.length.eq_def" not in pool.ledger["consts"] and "Nat.factorial.eq_def" not in pool.ledger["consts"])

d3 = mk("P0003", {"I.lean": "import Pool.Prelude\nnamespace Pool.P0003\ninstance : Inhabited ℝ := ⟨1⟩\nend Pool.P0003\n"}, "type: lemma\ntitle: inst")
r3 = run("P0003", d3)
test("global instance refused at the structure stage", r3["status"] == "failed" and r3["stage"] == "structure"
     and r3.get("failure_class") == "trust")
r3b = run("P0003", d3)
test("identical resubmission refused", r3b["status"] == "identical")
d3c = mk("P0013", {"I.lean": open(os.path.join(d3, "I.lean")).read().replace("P0003", "P0013")}, "type: lemma\ntitle: inst again")
r3c = run("P0013", d3c)
test("the same content under a new PR id is refused as identical", r3c["status"] == "identical", r3c["status"])
d4 = mk("P0004", {"N.lean": "import Pool.Prelude\ntheorem Pool.P0001.sneaky : True := trivial\n"}, "type: lemma\ntitle: ns")
r4 = run("P0004", d4)
test("constant outside the PR namespace refused", r4["status"] == "failed" and any("namespace" in v for v in vmsg(r4))
     and r4.get("failure_class") == "trust", str(vmsg(r4)))
d5 = mk("P0005", {"B.lean": "import Pool.P0001.Defs\nnamespace Pool.P0005\ntheorem x : (1:ℕ) = 1 := rfl\nend Pool.P0005\n"}, "type: lemma\ntitle: broken")
open(os.path.join(d5, "B.lean"), "a").write("theorem y : (1:ℕ) = 2 := rfl\n")
r5 = run("P0005", d5)
test("a PR that does not build fails at the build stage, as a quality failure",
     r5["status"] == "failed" and r5["stage"] == "build" and r5.get("failure_class") == "near_miss", str(r5.get("failure_class")))

# evidence against a PR under review
d7 = mk("P0007", {"S.lean": "import Pool.P0001.Defs\nnamespace Pool.P0007\n"
                            "theorem main (h : (1:ℕ) < 0) : Pool.P0001.f 3 = 7 := by omega\n"
                            "def g (n : ℕ) : ℕ := n - n\nend Pool.P0007\n"},
        "type: lemma\ntitle: vacuous")
r7 = run("P0007", d7)
test("a vacuous lemma passes the gate (it is the reviewers' job)", r7["status"] == "passed", gate.render(r7)[-800:])
if r7["status"] == "passed":
    ev_same = ("-- evidence: same Ev.triv Pool.P0007.main\nimport Pool.P0007.S\n"
               "theorem Ev.triv : type_of% @Pool.P0007.main := fun h => absurd h (by omega)\n")
    ev_weak = ("-- evidence: same Ev.weak Pool.P0007.main\nimport Pool.P0007.S\ntheorem Ev.weak : True := trivial\n")
    ev_other = ("-- evidence: other Ev.hyp\nimport Pool.P0007.S\n"
                "theorem Ev.hyp : ∀ n, Pool.P0007.g n = 0 := fun n => Nat.sub_self n\n")
    ev_other_bad = ("-- evidence: other Ev.unrel\nimport Pool.P0007.S\n"
                    "theorem Ev.unrel : (2:ℕ) = 2 := (fun _ => rfl) (Pool.P0007.g 1)\n")
    ev_sorry = "-- evidence: same Ev.s Pool.P0007.main\nimport Pool.P0007.S\ntheorem Ev.s : type_of% @Pool.P0007.main := sorry\n"
    ev_noheader = "import Pool.P0007.S\ntheorem Ev.n : True := trivial\n"
    res = {}
    for label, text in [("A1", ev_same), ("A2", ev_weak), ("B1", ev_other), ("B2", ev_other_bad), ("C1", ev_sorry),
                        ("C2", ev_noheader)]:
        res[label] = gate.check_evidence(r7["ws"], "P0007", label, text, os.path.join(RD, "work", f"ev{label}"),
                                         f"msw-test-ev{label.lower()}", set(pool.merged_ids()), pool.status_map())
    test("evidence proving exactly the statement is valid", res["A1"].get("valid"), str(res["A1"])[:800])
    test("a weaker restatement labelled `same` is not valid", res["A2"].get("compiles") and not res["A2"].get("valid"),
         str(res["A2"])[:500])
    test("`other` evidence mentioning the PR is valid", res["B1"].get("valid"), str(res["B1"])[:800])
    test("`other` evidence whose statement does not mention the PR is not valid (using it in the proof is not enough)",
         res["B2"].get("compiles") and not res["B2"].get("valid"), str(res["B2"])[:500])
    test("evidence using sorry is refused", not res["C1"].get("valid"))
    test("evidence without a header is refused", not res["C2"].get("compiles") and "header" in res["C2"].get("output", ""))

hit, tainted = pool.retract(["P0001"], "test", "P0099")
test("retraction marks P0001 and taints the dependent lemma", "Pool.P0001.gapSum" in hit and "Pool.P0002.gapSum_nil" in tainted,
     f"{hit} {tainted}")
d6 = mk("P0006", {"U.lean": "import Pool.P0002.L\nnamespace Pool.P0006\ntheorem z : Pool.P0001.gapSum [] = 0 := Pool.P0002.gapSum_nil\nend Pool.P0006\n"},
        "type: lemma\ntitle: uses tainted")
r6 = run("P0006", d6)
test("a PR building on tainted material is refused", r6["status"] == "failed" and any("tainted" in v or "retracted" in v for v in vmsg(r6)),
     str(vmsg(r6)))
fp, err = pool.fingerprints("fp-test")
test("fingerprints of the pool match the ledger", err is None and not pool.fingerprint_mismatches(fp), str(err))
ws = os.path.join(RD, "agent_ws")
pool.sync_to(ws)
os.makedirs(os.path.join(ws, "Scratch"), exist_ok=True)
open(os.path.join(ws, "Scratch", "T.lean"), "w").write("import Pool\nexample : Pool.P0001.gapSum [] = 0 := Pool.P0002.gapSum_nil\n")
import sandbox  # noqa: E402
out, rc, _ = sandbox.docker_run(sandbox.gate_command("msw-test-sync", ws, "lake build Scratch.T 2>&1 | grep -E 'Built|error' | tail -5", check=False), 1800, "msw-test-sync")
test("an agent workspace builds against the synced pool without rebuilding it", rc == 0 and "Built Pool.P0001" not in out and "Built Scratch.T" in out, out)
sys.exit(0 if ok else 1)
