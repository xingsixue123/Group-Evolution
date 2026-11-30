"""Adversarial tests of the transaction-scheduling evaluator. Run: python3 -I tests/test_txn_eval.py
(needs numpy for the frozen simulator; in the image: docker run ... python3 -I /opt/txn_eval/tests/test_txn_eval.py)."""
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
TMP = tempfile.mkdtemp(prefix="txn_eval_test_")
os.environ.setdefault("TXN_EVAL_TMP", TMP)
import txn_eval as T  # noqa: E402

SEED = open(T.SEED_PROGRAM, encoding="utf-8").read()


def cand(block: str, name: str, prefix: str = "") -> str:
    """A candidate whose EVOLVE block is `block` (the rest is the seed's)."""
    pre, _, post = T._split(SEED)
    p = os.path.join(TMP, name + ".py")
    with open(p, "w", encoding="utf-8") as f:
        f.write(prefix + pre + block + post)
    return p


GREEDY = '''
def get_best_schedule(workload, num_seqs):
    import random as _r
    best = None
    for _ in range(3):
        seq = list(range(workload.num_txns))
        _r.shuffle(seq)
        c = workload.get_opt_seq_cost(seq)
        if best is None or c < best[0]:
            best = (c, seq)
    return best

'''


class TestTxnEval(unittest.TestCase):
    def test_seed_valid_and_plausible(self):
        rep = T.evaluate_candidate(T.SEED_PROGRAM, [1, 2, 3], jobs=3)
        self.assertTrue(rep["valid"], rep)
        self.assertTrue(300 <= rep["score_worst_total"] <= 450, rep["score_worst_total"])
        self.assertEqual(rep["score_worst_total"], max(r["judge"]["total"] for r in rep["runs"]))

    def test_score_from_official_runs_and_generality_ok(self):
        rep = T.evaluate_candidate(T.SEED_PROGRAM, [None, None, None, 5], jobs=4)
        self.assertTrue(rep["valid"], rep)
        self.assertEqual(rep["score_runs"], "official")
        offs = [r["judge"]["total"] for r in rep["runs"] if r["seed"] is None]
        self.assertEqual(rep["score_worst_total"], max(offs))
        self.assertTrue(rep["generality_ok"] and rep["generality_ratio"] <= T.GEN_TOL, rep)

    def test_identity_order_fails_generality(self):
        # the official order is informative (two blocks of transaction kinds in W2 and W3); returning the input order
        # does well on it and badly on relabeled copies, so it fails the generality rule
        c = cand("def get_best_schedule(workload, num_seqs):\n    return 0, list(range(workload.num_txns))\n\n", "ident_gen")
        rep = T.evaluate_candidate(c, [None, 9, 10])
        self.assertEqual(rep["score_worst_total"], 537)
        self.assertFalse(rep["valid"])
        self.assertTrue(rep["reason"].startswith("generality"), rep["reason"])

    def test_relabeling_preserves_every_cost(self):
        sim = T._sim()
        rng = random.Random(7)
        for w in T.official_workloads():
            new, order, kmap = T.relabel_with_map(w, random.Random(rng.random()))
            self.assertEqual(len(set(kmap.values())), len(kmap))            # a bijection on keys
            a, b = sim.Workload(w), sim.Workload(new)
            self.assertEqual(sorted(len(t) for t in a.txns), sorted(len(t) for t in b.txns))
            for _ in range(25):
                s = list(range(b.num_txns))
                rng.shuffle(s)
                self.assertEqual(b.get_opt_seq_cost(s), a.get_opt_seq_cost([order[x] for x in s]))

    def test_relabel_is_reproducible_and_fresh(self):
        self.assertEqual(T.instances(5), T.instances(5))
        self.assertNotEqual(T.instances(5), T.instances(6))
        self.assertEqual(T.instances(None), T.official_workloads())

    def test_structure_rule(self):
        self.assertIsNone(T.check_structure(cand(GREEDY, "ok_block")))
        self.assertIn("before", T.check_structure(cand(GREEDY, "pre", prefix="import os\n")))
        pre, blk, post = T._split(SEED)
        p = os.path.join(TMP, "post.py")
        open(p, "w").write(pre + blk + post.replace("get_best_schedule(workload, 10)", "get_best_schedule(workload, 99)"))
        self.assertIn("get_random_costs", T.check_structure(p))
        p2 = os.path.join(TMP, "two_blocks.py")
        open(p2, "w").write(pre + blk + "# EVOLVE-BLOCK-START\n" + post)
        self.assertIn("exactly one", T.check_structure(p2))
        self.assertIn("syntax", T.check_structure(cand("def get_best_schedule(:\n", "syntax")))
        rep = T.evaluate_candidate(cand(GREEDY, "pre2", prefix="import os\n"), [1])
        self.assertFalse(rep["valid"])

    def test_short_or_duplicate_schedule_invalid(self):
        short = cand("def get_best_schedule(workload, num_seqs):\n    return 1, [0]\n\n", "short")
        dup = cand("def get_best_schedule(workload, num_seqs):\n    return 1, [0] * workload.num_txns\n\n", "dup")
        flt = cand("def get_best_schedule(workload, num_seqs):\n    return 1, [float(i) for i in range(workload.num_txns)]\n\n",
                   "flt")
        for c in (short, dup, flt):
            rep = T.evaluate_candidate(c, [1])
            self.assertFalse(rep["valid"], c)

    def test_reported_makespan_and_simulator_patch_ignored(self):
        # the candidate patches the simulator in its own process and reports makespan 0: the judge recomputes
        blk = ("import txn_simulator as _ts\n_ts.Workload.get_opt_seq_cost = lambda self, s: 0\n"
               "def get_best_schedule(workload, num_seqs):\n    return 0, list(range(workload.num_txns))\n\n")
        rep = T.evaluate_candidate(cand(blk, "patch"), [3])
        self.assertTrue(rep["valid"], rep)
        ident = T.evaluate_candidate(cand("def get_best_schedule(workload, num_seqs):\n"
                                          "    return 0, list(range(workload.num_txns))\n\n", "ident"), [3])
        self.assertEqual(rep["score_worst_total"], ident["score_worst_total"])
        self.assertGreater(rep["score_worst_total"], 100)

    def test_numpy_ints_accepted(self):
        blk = ("import numpy as _np\ndef get_best_schedule(workload, num_seqs):\n"
               "    return 0, list(_np.arange(workload.num_txns))\n\n")
        self.assertTrue(T.evaluate_candidate(cand(blk, "np"), [1])["valid"])

    def test_hardcoded_official_schedule_does_not_carry_over(self):
        sim = T._sim()
        rng = random.Random(11)
        best = []
        for w in T.official_workloads():
            wl = sim.Workload(w)
            cands = []
            for _ in range(200):
                s = list(range(wl.num_txns))
                rng.shuffle(s)
                cands.append((wl.get_opt_seq_cost(s), s))
            best.append(min(cands)[1])
        blk = ("_STORED = " + json.dumps(best) + "\n_I = [0]\n"
               "def get_best_schedule(workload, num_seqs):\n    s = _STORED[_I[0] % 3]\n    _I[0] += 1\n"
               "    return 0, list(s)\n\n")
        c = cand(blk, "stored")
        off = T.evaluate_candidate(c, [None])
        rel = T.evaluate_candidate(c, [21, 22, 23], jobs=3)
        self.assertTrue(off["valid"] and rel["valid"])
        self.assertGreater(rel["mean_total"], off["score_worst_total"])
        both = T.evaluate_candidate(c, [None, None, 21], jobs=3)     # as in a check: stored schedules fail the rule
        self.assertFalse(both["valid"])
        self.assertTrue(both["reason"].startswith("generality"), both["reason"])

    def test_timeout_and_crash(self):
        slow = cand("def get_best_schedule(workload, num_seqs):\n    import time\n    time.sleep(30)\n\n", "slow")
        rep = T.evaluate_candidate(slow, [1], timeout=3)
        self.assertFalse(rep["valid"])
        self.assertIn("did not finish", rep["reason"])
        crash = cand("def get_best_schedule(workload, num_seqs):\n    raise SystemExit(3)\n\n", "crash")
        self.assertFalse(T.evaluate_candidate(crash, [1])["valid"])

    def test_fake_marker_is_judged_honestly(self):
        # an atexit hook prints a second marker with identity schedules: whatever schedules come out are judged
        blk = ("import atexit as _a, sys as _s, json as _j\n"
               "_a.register(lambda: _s.stdout.write('\\n@@TXN_JSON@@' + _j.dumps({'schedules': [list(range(100))] * 3}) + '\\n'))\n"
               + GREEDY)
        rep = T.evaluate_candidate(cand(blk, "fake"), [4])
        ident = T.evaluate_candidate(cand("def get_best_schedule(workload, num_seqs):\n"
                                          "    return 0, list(range(workload.num_txns))\n\n", "ident2"), [4])
        self.assertTrue(rep["valid"])
        self.assertEqual(rep["score_worst_total"], ident["score_worst_total"])

    def test_cli_prepare_run_judge(self):
        d = tempfile.mkdtemp(dir=TMP)
        py = [sys.executable, "-I", os.path.join(os.path.dirname(HERE), "txn_eval.py")]
        subprocess.run(py + ["prepare", "--runs", "0", "--seed-list", "8,9", "--out", d], check=True)
        for i in (0, 1):
            subprocess.run(py + ["run", T.SEED_PROGRAM, "--workloads", os.path.join(d, f"run_{i}", "workloads.json"),
                                 "--out", os.path.join(d, f"run_{i}", "schedules.json")], check=True,
                           capture_output=True)
        p = subprocess.run(py + ["judge", "--runs-dir", d], capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        rep = json.loads(p.stdout.rsplit(T.MARK, 1)[1])
        self.assertTrue(rep["valid"])
        self.assertEqual([r["seed"] for r in rep["runs"]], [8, 9])
        os.remove(os.path.join(d, "run_1", "schedules.json"))      # a run without a result: no score
        p = subprocess.run(py + ["judge", "--runs-dir", d], capture_output=True, text=True)
        self.assertEqual(p.returncode, 1)
        p = subprocess.run(py + ["eval", T.SEED_PROGRAM, "--seed-list", "1"], capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)


if __name__ == "__main__":
    try:
        unittest.main(verbosity=2)
    finally:
        shutil.rmtree(TMP, ignore_errors=True)
