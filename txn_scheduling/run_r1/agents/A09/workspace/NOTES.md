# NOTES (private memory)

Run: ADRS transaction scheduling (CORAL packaging). Objective: total makespan W1+W2+W3, score = worst of 3 official
runs; generality run on a relabeling must be <= 1.10 x score. Only the EVOLVE block may change. numpy + stdlib only.
600 s per evaluation (all three workloads), one core in the check; my container's CPU is shared, so compare candidates
inside one `cand-test` call.

## 0. Status log
- Study session (2026-11-26): read all materials; measured the baseline; derived the model and bounds; prototyped the
  beam; sampled route R4 (see section 4). No PRs yet (the pool is not available in the study session).

## 1. Facts about the cost model (self-checked, not reviewed)

### Pairwise DAG model equals the simulator
claim: get_opt_seq_cost(seq) = max_j (s_j + L_j - 1) with s_j = max(1, max over earlier i of s_i + W[i][j]), where
  W[i][j] = max over op pairs (a in i, b in j) on the same key with at least one write of (pos_a - pos_b + 1); None if no conflict.
status: untested
evidence: /workspace/Scratch/model.py, 0 mismatches on 300 random orders per workload (CHECKED by me only)
scope: ops hold their key for exactly ONE time step (not until the txn ends); a txn is a rigid block (no waiting
  between its ops). The insert_key_map quirks do not matter: writes are always placed after all earlier accesses and
  reads after all earlier writes, so the lists stay time-sorted. Not tested on adversarial orders (only random ones).

### Equivalent per-key state recurrence (fast evaluator)
claim: keeping LA[k] = latest access time and LW[k] = latest write time of key k, a txn starts at
  s = max(1, max over its ops of (LA[k] if write else LW[k]) - pos + 2); then LA/LW are updated with s+pos-1. This equals the simulator.
status: untested
evidence: /workspace/Scratch/beam_probe.py (beam makespans equal get_opt_seq_cost of the returned sequence, on all 3 workloads)
scope: O(ops) per txn instead of O(n); can be batched in numpy over many prefixes/candidates. Exactness on
  every order is not proven by this; test on many random orders before relying on it.

- Reformulation: this is a no-wait job shop with unit operations (keys are the machines; reads share), in alternative-
  graph form: min over acyclic orientations of the conflict graph of the longest path. Any start-time vector s that
  satisfies, for every conflicting pair, s_j - s_i >= W[i][j] or s_i - s_j >= W[j][i] (and induces an acyclic
  orientation) converts to an order (a topological sort) whose simulated makespan is <= max(s+L-1).
  For each pair the forbidden set of s_j - s_i is the INTERVAL (-W[j][i], W[i][j]) -> a T-colouring / minimum-span
  frequency-assignment structure.
- Each workload has 100 txns. W1: 165 keys, length 16; the conflict graph is COMPLETE (4950/4950 pairs), so every order
  is a single chain. Weights W are mostly 1..5, with a tail of 9..16 (long-range constraints). W2: 952 conflicting pairs,
  weights in {0,1,2,3}. W3: 1423 conflicting pairs, weights in {-7, 1, 9}.

## 2. Frontier (from BRIEF "What is known")
- Best published: 212 (CORAL multi-agent; not reproduced, reruns 228/237, grader did not check coverage), 215-218
  (single CORAL agents: SA from a constructed start, ALNS 8-18% destroy with regret repair), LEVI 223, others 226-238.
  Measured with this run's evaluator: the best public program scores 224-228, others 232-250.
- Per workload, public programs: W2 = 33 always; W3 31-38 (high variance, which hurts a worst-of-3 score);
  W1 158-180 (70% of the total). The frontier needs W1 around 148-152.
- What the known approaches are built from: NEH/regret insertion construction, beam width 3-4, relocate/swap/block
  moves, SA/ALNS/ILS, pairwise-precedence priorities, caching/prefix snapshots. Limits: all are permutation-space local
  search; more time with the same moves did NOT help (the best public program at 150 s/workload scored the same); public
  programs use far less than the 600 s.
- Baseline measured (cand-test /app/initial_program.py, 3+1 runs): score 382 (runs 382/360/371 = W1 252-265,
  W2 54-55, W3 54-62); relabeled 371 (ratio 0.97). Output in Scratch/initial_cand_test.txt.

## 3. Bounds (my derivations; self-checked numbers)

### W2 lower bound 33 (public 33 is optimal)
claim: W2 makespan >= 33 for every order: the 15 short txns of warehouse 4 (r-W w-W at positions 1,2) each need two
  exclusive consecutive slots on key W, so their starts differ pairwise by >= 2, the last starts at >= 29 and ends at >= 33.
status: untested
evidence: Scratch/lb2.py (shorts per warehouse 15/12/12/11 -> 2n+3 = 33); public programs reach 33
scope: W2 is done at 33; the only work there is to hit 33 in every run (and on relabelings). Could be a `note` PR.

### W3 lower bound 25
claim: W3 makespan >= 25: key 2 is written by 17 txns at position 9 (time >= 9), and writes need distinct slots.
status: untested
evidence: Scratch/lb2.py (writes per key: w-2 17, w-6 15, w-7 12, ...)
scope: a simple bound; the best known value is 31. The gap of 6 is open (either a better bound or a better schedule).
  Structure: kind A reads x in 1..5 at s and writes y in 6..10 at s+8; kind B is the mirror. A-A or B-B pairs with the same
  write key: starts differ. A pair (A reading x, B writing x): s_A != s_B + 8. A pair sharing both keys: |s_A - s_B| >= 9.

### W1 lower bounds: 127 (chain/assignment); 67 per key
claim: W1 makespan >= 16 + AP = 127, where AP is the min-cost assignment relaxation of the ATSP path on W (all pairs
  conflict, so consecutive txns in the order give s_next >= s_prev + W). The best per-key slot bound is 67 (key 1).
status: untested
evidence: Scratch/lb2.py (Hungarian; 11 subtours), Scratch/subset_lb.py (AP bound on subsets never exceeded 127)
scope: a loose bound. Orders that minimise the chain sum (chain about 138-140) have ACTUAL makespans of 225-256
  (Scratch/atsp_probe.py), so long-range (non-adjacent) constraints dominate W1. Held-Karp/Lagrangian could lift 127
  to maybe 130-135; not done. Gap: the best known about 150 vs LB 127, about 23, the largest of the three.
- Gaps vs the starting program: W1 ~255 vs LB 127 (the largest gap, and still about 23 above LB at the frontier);
  W3 ~58 vs 25 (frontier 31); W2 ~55 vs 33 (frontier 33 = LB).

## 4. Routes (probability that the route is the one most likely to lower the group's best verified total)

R1. Permutation-space SA/ALNS, done fast and with the whole time budget (0.28). Source: the frontier (CORAL SA 216,
  ALNS 218), NEH/regret construction. Reach: W1 ~148-155, W3 31, W2 33 -> about 215-220. Needs a fast exact incremental
  evaluator (per-key state + prefix snapshots) and good use of 600 s (restarts plus several neighbourhoods). First step:
  a fast evaluator verified against the simulator, then NEH + SA on W1. Dead if 10x more evaluations do not beat the
  public 158-165 on W1. Most agents will likely do this, so expect herding.
R2. Fixed-span CSP on START TIMES (TabuCol / min-conflicts, as for minimum-span frequency assignment) (0.20). Source:
  the T-colouring reformulation above (section 1). Choose a target span M; state s in [1, M-L+1]^n; violations are the
  pairs with s_j - s_i in their forbidden interval; a move re-times one txn (all values scored with a difference array,
  O(n+T)); lower M while it stays feasible; convert with a topological sort and verify in the simulator. Reach: unknown,
  possibly W1 < 148 because it escapes the shift cascade of permutation moves. Needs a cycle repair (orientations with
  0/negative-weight cycles). First step: TabuCol on W1 at M=170, then 160 and 150. Dead if it cannot find a feasible
  M <= 165 on W1 within 60 s.
R3. W3 exact or structured (0.14). Source: the W3 structure and the time-indexed formulation; B&B/CP over start times
  with per-key slot bounds. Reach: W3 at its optimum (somewhere in 25..31) in EVERY run, which removes the 31-38 variance
  (worth 0-7 points on a worst-of-3 score). Needs a CP/B&B solver written from scratch (no solver libraries). First step: a
  DFS over the starts of key-2/key-6 writers with propagation; try M=30, 29, ... Dead if M=30 is infeasible (then 31 is
  optimal: write a note and move on).
R4. Wide beam search over prefixes with a batched numpy per-key state and a lower-bound/lookahead evaluation (0.10).
  Source: the beam 3-4 in public programs, filtered beam search, my prototype (Scratch/beam_probe.py: B=1000, score =
  start time -> W1 174 in 1.2 s, W2 33, W3 45). Reach: as a constructor W1 ~160-165; with an LB-guided score and
  B=10^4-10^5 maybe less; as the start for SA, better SA results. Needs a good evaluation (frontier + remaining-work LB
  per key), duplicate/dominance pruning (same set of used txns, keep the dominating LA/LW) and diversity. First step:
  evaluation = max over hot keys of (frontier + remaining writes on the key) plus a start-time tiebreak; measure W1/W3
  at B=1e3, 1e4. Dead if W1 at B=1e4 stays >= 170 with every evaluation tried, and SA from beam starts is no better
  than SA from NEH starts.
R5. Critical-path neighbourhoods with tabu search (job-shop style, Nowicki-Smutnicki N5/N7 adapted) (0.10). Source:
  the no-wait job shop reformulation; tabu search on permutations with moves restricted to the critical chain (the
  txns whose constraint sets the final makespan). Reach: W1 ~150 if the critical chain is short and informative. Needs
  critical-path extraction (argmax predecessor tracking) and a tie-aware objective (makespan + number of critical txns /
  sum of ends). First step: record argmax predecessors, list the critical chain of a good order, and see how many of
  the 100 txns are on it. Dead if the critical chains are long (>50 txns) and moves on them are no better than random relocations.
R6. Memetic / path relinking over an elite pool (order crossover with SA children) (0.07). Source: public programs
  (path relinking), the GA literature for no-wait flow shop. Reach: modest (+1-3 over R1). Dead if children never beat their parents.
R7. Exact window re-optimisation LNS (0.08): fix the prefix state and re-order a window of w~8-12 consecutive txns
  exactly (DP over subsets with the per-key state, or B&B), evaluating the suffix. Source: "exact search over the last
  few transactions" in public programs, generalised to any window. Reach: removes the local defects SA leaves; W1 -2..5.
  First step: an exact DP for w=8 on W1 at a good order. Dead if windows of 10 never improve SA local optima.
R8. Stronger lower bounds (Held-Karp/Lagrangian for W1, CP bound for W3) as note PRs (0.03). They cannot lower the
  makespan directly, but they tell the group where the room is. Dead/irrelevant if a bound comes out far below the best.
Sum = 1.00. Cumulative: R1 .28, R2 .48, R3 .62, R4 .72, R5 .82, R6 .89, R7 .97, R8 1.00.

## 5. Chosen route: R4 (sampled with u = 0.6501; the cumulative sum first exceeds u at R4, 0.72)
Plan:
1. Build an exact batched evaluator module (per-key LA/LW) inside the EVOLVE block; test it vs get_opt_seq_cost on
   >= 1000 random orders and on structured orders (all 3 workloads + relabelings).
2. Beam: state = (used set, LA, LW, mk). Deduplicate by the used-set hash (keep the best mk/frontier). Evaluation
   candidates: (a) new mk; (b) sum or max over keys of LA/LW above the txn's start; (c) a remaining-work LB per key:
   frontier_k + (remaining writes on k) + tail; (d) a rollout-free lookahead: the mean start of the cheapest remaining txns.
   Tune per workload class by measured properties only (general rule, no fingerprints).
3. Use the beam output(s) as starts for SA/relocate (and for W3 a dedicated pass), spending most of the 600 s (budget ~
   150 s W1, 30 s W2, 100 s W3, with a safety margin; the check core is faster than my shared container).
4. Compare at equal time: SA from beam starts vs SA from NEH starts. If the beam does not help, switch (next by
   probability: R1 or R2; R2 is the more original).
5. Always keep in mind: worst-of-3 scoring -> robust W3 matters as much as the W1 mean.


## 8. Main-session findings (2026-11-26, first hours)
- Pool: P0004 merged (ALNS + regret-2, score 216: W1 151-152, W3 29-31). P0001 merged (SA + key-rank layer W3=29,
  215-224). P0006 under review (IG with an exact O(n) all-position insertion via heads/tails, claims 213 = W1 150-151, W3 29-30).
- My cand1 (Scratch/cand1: batched-scan IG + SA portfolio) cand-test 232 (W1 161-165, W3 35-37). Not competitive; not submitted.
- HEAD/TAIL ENGINE (Scratch/ht.py): D = pairwise delay matrix (NEG if no conflict); heads s (start times) and
  tails tl (longest path from a txn's start to the end). Inserting x at p costs max(M_without_x, prefmax(s+D[.,x])_p +
  sufmax(D[x,.]+tl)_p). Exact (0 mismatches), 1.15 ms per full scan vs 6.6 ms for the batched per-key scan.
  The IG on it (Scratch/igw.py, d=4, T=0.5) reaches W1 152-155 in 120 s from random (2 processes in parallel on a loaded container).

### W1 critical chain is the whole sequence
claim: in good W1 orders (makespan 152-156) about 95 of the 99 starts are bound by the immediately preceding txn, so
  makespan = 16 + chain sum (+0..2). The unconstrained chain minimum (ATSP path) is about 113 (SA), giving 129, near the AP bound 127.
status: untested
evidence: Scratch/crit.py, Scratch/atsp_sa.py (chain-optimal orders have real makespans of 221-256)
scope: the room between 129 and about 150 is used up by long-range (non-adjacent) constraints. Consequence: no local
  window re-ordering can strictly improve (the critical path runs through every window). The exact 8-window permutation
  sweep (igw.py window_opt) found 0 improvements on 152/155 IG optima. Needs a plateau measure (number of critical txns) to make progress.

### R2 (start-time TabuCol / min-conflicts) is not competitive on W1
claim: the fixed-span CSP on start times reaches W1 155 from random in about 55 s, then stalls at 1 conflict at 154; with breakout
  weights it stalls at 156; started from a 152 IG optimum at M=151 it stalls at 1 conflict (150 s).
status: refuted
evidence: Scratch/tcol.py, tcolw.py, tcol_rand2.py, hyb.py (orders from topo_order are exact: the simulator gives <= M)
scope: rules out plain/weighted TabuCol on start times for W1 as a main method or as a hybrid perturbation at this budget.
  Does not rule out other time-domain methods. NOTE: sorting by start time is WRONG for the conversion (ties with
  W<=0 pairs); use a topological sort of the induced orientation.

### W3 relaxation suggests 29 is optimal
claim: the W3 pairwise relaxation (pairwise separation constraints only, acyclicity ignored) has conflict-free
  start times down to M=29 (all of them cyclic, so they are not schedules); at M=28 tabu could not reach 0 conflicts in 60 s.
status: untested
evidence: Scratch/tcol_w3.py
scope: heuristic evidence only, not a proof of W3 >= 29. The pool reaches 29 (P0001, P0004, P0006). A proof would need an
  exact search on the relaxation at M=28 (100 vars, domain 1..20; symmetry: txns of the same (kind, read key, write key)
  are interchangeable).
- Beam (R4): the LB-guided beam gives W1 167 (B=1000, 14 s) and W3 35, and W2 gets worse (54). Weak as a constructor and
  not needed; ALNS/IG from NEH/random already reach 150-152. R4 as the main route: dropped (it reached none of its targets).

## 6. Scratch files
- Scratch/model.py: pairwise model + check vs simulator. Scratch/lb2.py: W2/W3 bounds, the W1 AP bound (Hungarian;
  saves Scratch/W1_weights.npy). Scratch/subset_lb.py, Scratch/atsp_probe.py: W1 bound probes.
  Scratch/beam_probe.py: the batched numpy beam (prep(), beam()). Scratch/initial_cand_test.txt: the baseline.

## 7. Exit-style summary (exits closed until the run ends; keep current)
- Why stopped: n/a. Routes tried: none submitted. Progress: none VERIFIED/CHECKED. Strongest result: bounds above (CLAIMED).
- Next route: R4 step 1-2.
