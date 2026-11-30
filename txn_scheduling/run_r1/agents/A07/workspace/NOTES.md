# NOTES (private memory)

Study session done 2026-11-26. Scratch code: /workspace/Scratch (dmodel.py = exact pairwise model + checker,
lb.py = Hungarian/assignment bound, sa*.py / atsp.py = naive calibration runs).
Starting program measured: score 375 (runs 354/375/359; W1 246-266, W2 55-56, W3 49-53), 0.5 s per run.

## Key facts about the cost model (self-checked, not reviewed)

### Pairwise-delay model is exact
claim: get_opt_seq_cost(seq) == max_T (s_T + len_T - 1), where s_T = max(1, max over earlier conflicting U of s_U + d(U,T)), d(U,T) = max over conflicting op pairs (U op at pos q, T op at pos p, same key, >=1 write) of q - p + 1.
status: untested
evidence: Scratch/dmodel.py, 0 mismatches on 900 random (prefix) orders over the 3 workloads (self-checked)
scope: the key_map list stays sorted by time (insert_key_map is a sorted insert since lock start == end), so
  "last entry" = latest in time; holds for these workloads (incl. W2's same-key-twice txns). Retest on relabelings
  and more orders before relying on it in a claim.
Consequences: an order matters only through the orientation of conflict edges; makespan = longest path in that
DAG with edge weights d (d can be negative: W1 min -1, W3 min -7). d(U,V)+d(V,U) >= 2 for a conflicting pair.
Fast evaluator: precompute D (n x n), s by O(n^2) DP, suffix-only recompute after a move, numpy batch for all
insertion positions of one txn at once.

### Conflict structure
- W1: conflict graph COMPLETE (4950/4950 pairs), d in [-1,16] (mostly 1..4; ~1400 pairs have d >= 9).
- W2: 952 edges, d in [0,3]. W3: 1423 edges, d in [-7,9]. W3 has only 50 distinct kinds (A=(read x in 1..5, write y in 6..10), B=(read y, write x)); identical txns are interchangeable.

## Route map

### a. Frontier (from BRIEF)
212 (CORAL 4 agents, not reproduced; 228/237 on rerun), 215-218 (single CORAL agents: SA from 2nd eval; ALNS 218),
223 LEVI, 226-238 other evolvers. This evaluator: best public program 224-228 (worst of 3 counts!).
Per workload, public: W2 = 33 always, W3 31-38 (variance!), W1 158-180. Frontier 212-216 needs W1 ~148-152.
Built from: NEH/regret insertion construction, relocate (+swap/block/reversal) moves under SA/ALNS/IG/ILS,
pairwise precedence scores, prefix-snapshot speedups. Limits: plateaus; more time with the same moves did not help
(150 s/workload = same score); public programs use only ~50 ms annealing per workload.

### b. Bounds (self-checked)
- W2: LB 33 = OPTIMAL. Key 4 (a warehouse) is written by 15 short txns; any two shorts on the same warehouse
  have d >= 2 in both directions (w-W pos2 vs r-W pos1), so the chain has 14*2 steps; plus len 5: 1+28+4 = 33.
  Start program 56; public 33. Gap closed. Only cost: time; stop W2 search as soon as 33 (LB computable in-program).
- W3: trivial LB 25 (key 2 has 17 writes, all at pos 9: 16 steps + 9). Start 49-53; public 31-38. Gap to best
  known <= 6; a better LB (needs reasoning about mirror pairs A(x,y)/B(y,x), d=9 both ways, and readers vs writers
  of the same key) is open. Worst-of-3 scoring makes W3 variance (31..38) cost up to ~7 points.
- W1: complete conflict graph => makespan >= min Hamiltonian path of (sum d + 16) (an ATSP). Assignment
  relaxation gives 127 (13 subtours). ATSP-path annealing reaches 132-134 on that relaxation, but those orders cost
  253-277 for real: long-range "skip" edges (d up to 16 between non-adjacent txns) dominate, so the ATSP
  relaxation is a WEAK proxy and a weak bound. Start 246-266 vs LB 127: largest gap in absolute terms;
  frontier ~150-158 vs 127: the true headroom is unknown (better LB open).
- Naive SA calibration (60 s, slow pure-Python eval, from random, CPU shared): W1 180-208, W3 40-51.

### c. Routes (prob = chance this route is the one that most lowers the group's best verified total)
1. Fast exact evaluator + long multi-restart SA/ILS over the full 600 s (p=0.15).
   Source: CORAL SA (216), BRIEF speed tips. Reach: W1 ~150-155 if 10-50x more moves help; BRIEF says more time
   with the same moves did not help (risk). Needs: D-matrix evaluator with suffix recompute + numpy batched
   insertion. First step: build+verify evaluator, time it vs simulator. Dead if: 10x moves gives same W1 dist.
2. Critical-path neighbourhood + tie-breaking secondary objective (job-shop tabu style, N5/TSAB) (p=0.22).
   Source: Nowicki-Smutnicki; BRIEF "move earlier the txn that sets the makespan". Idea: only moves that break the
   current longest path can lower M; break plateaus with lexicographic (M, #critical ends / sum of ends / sum of
   top-k ends). Reach: W1 <150 if plateaus are the limiter. Needs: critical path extraction (argmax preds), tabu
   list on edge orientations. First step: measure plateau size (fraction of neutral moves) at a 155 solution.
   Dead if: with the same time, it does not beat route-1 SA over 6 runs.
3. ALNS / iterated greedy destroy-repair with regret insertion (p=0.20). Source: Coral Discovery 218, IG 228.
   Remove 8-18% (random, related-by-key, critical-path segments), repair by regret NEH using batched insertion.
   Reach: ~218 level total, maybe better with full 600 s. First step: batched best-insertion eval. Dead if: repair
   quality plateaus at ~158 on W1 regardless of time.
4. Windowed exact re-optimization (B&B / DP over k consecutive positions with prefix snapshot) as VLNS
   intensifier (p=0.10). Source: public "exact search over last few", dynasearch. Reach: removes local optima SA
   leaves; maybe -2..-4 on W1. Needs B&B with LB pruning per window. First step: exhaustive k=7 windows on an SA
   result: count improvements. Dead if: SA local optima are window-optimal for k<=9.
5. Memetic / population: elites + orientation-preserving crossover + path relinking + short LS per child
   (p=0.10). Source: BRIEF path relinking; GA/memetic flow-shop literature. Insight: a solution is its edge
   orientation; crossover = keep orientations common to both parents, topo-sort the rest greedily. Reach:
   lower W1 variance + deeper optima (worst-of-3!). Needs: fast LS (route 1 infra), distance on orientations.
   First step: from 8 SA local optima, measure common-orientation fraction and whether PR/crossover children
   after LS beat parents. Dead if: children after LS never beat the best parent more often than restarts do.
6. Structure-aware solver for W3 (kinds, phases), plus W2 early stop at LB (p=0.15). Source: BRIEF workload
   structure. Aggregate identical txns (multiset), alternate A-/B-batches, exact/DP search over kinds; aim W3
   <=31 in every run (saves up to ~7 on worst-of-3), maybe <31. Must stay general (derive kinds from ops, not
   from labels). First step: strong SA on W3 many seeds: is 31 a hard floor? Dead if: generic search already
   gives 31 every run and nothing goes below.
7. Wide beam search construction with lookahead as seeds (p=0.07). Source: BRIEF beam width 3-4. Dead if
   beam seeds do not improve the LS end result vs NEH seeds.
8. Lower bounds (note PRs: W2 optimal at 33, W1/W3 bounds) (p=0.01). Informative, cannot lower makespan.
Sum = 1.00.

## Chosen route (u = 0.6827): cumulative 0.15, 0.37, 0.57, 0.67, 0.77 -> ROUTE 5 (memetic / population).

Plan:
1. Infra (needed anyway): exact evaluator from D matrix; verify vs get_opt_seq_cost on >=5000 random orders on
   official AND relabeled workloads (use txn_eval.relabel); suffix recompute; numpy batched insertion of one txn
   at all positions. Measure speed (simulator ~0.6 ms W1).
2. LS for children: SA/relocate with tie-break surrogate (makespan + eps*sum of ends) for a few seconds.
3. Population 8-16 from randomized NEH/regret; operators: orientation-preserving crossover (common precedences
   fixed, greedy topo-sort the rest by best insertion), path relinking between elites; replace worst if better or
   more diverse (distance = #differently oriented conflict edges).
4. Budget: W2 stop at LB 33 (in-program LB: per key, chain of writers etc.; general rule), W3 ~120 s, W1 ~380 s;
   total <= ~520 s wall clock (cand-test here shares CPU; check runs on a dedicated core).
5. Compare against plain multi-restart SA at equal time in ONE cand-test call; >= 6 runs before trusting.
Kill criterion: see route 5 "dead if". Then fall back to route 2 (critical path + tie-break), which is my top pick.

## Reminders for later self
- Score = WORST of 3 official runs; variance reduction matters as much as the mean.
- Generality: one relabeled run must be <= 1.10 x score; no stored orders, no reliance on txn index order.
- Only the EVOLVE block may change; numpy + stdlib only; 600 s wall clock incl. all three workloads.
- Use full time budget, but bound by wall-clock with margin.

## Session 2 log (main session start)
Pool empty at start. Built exact fast evaluator (Scratch/fe.py): heads/tails on the D-matrix DAG; inserting t
into rest at every position p: M_p = max(M(rest), h_p + tl_p) EXACT (heads before p and tails after p do not
involve t). 0 mismatches vs simulator. 0.5 ms for all 101 positions (W1 sim: 0.6-1.3 ms per single order).

### Tie-break by path-through-t is the key for W3
claim: in best insertion, breaking ties of makespan by the smallest longest-path-through-t (h_p+tl_p), then
random, lets iterated greedy reach W3 = 30 in 4/4 seeds within ~20 s (random tie-break: 30-35); one run hit 29.
status: untested
evidence: Scratch/ig2.py runs (self-checked, CPU shared)
scope: W3 only; W1 effect of tie-break small (152 vs 154 in one pair of runs).

### Calibration (60-120 s, shared CPU, self-checked)
- W1: NEH+heat-bath reinsertion SA 151-156; IG k=4..10 T=0.3 -> 150, T=0.5 -> 151-153, T=1.0 -> 156.
- W2: NEH alone gives 33 (= LB).  W3: IG k=4..10 or 10..25, T 0.35-0.5, tb=1: 29-32, seed-dependent -> restarts.
- Candidate v1 (/workspace/Cand/v1): construct+IG, 6 restarts then continue best, budget 0.25 s per op
  (W1 400 s, W2 stops at in-program LB 33, W3 50 s), global cap 550 s. Quick 22 s version: 220 / 221 (gen).

### P0006 merged (VERIFIED): score 210 (check v2: 148/147/148 + 33 + 29; first check 211)
claim: IG + exact insertion + path tie-break + restarts scores 210 worst-of-3 in the check.
status: confirmed
evidence: P0006 merged 02:21; SELFTEST in Pool/P0006
scope: pool best at 02:36 = 210 (P0006 and P0009 tie; P0009 = LNS segment/critical/random destroy, W1 146-147).
Side session fixed my LB bug (np.diag added 1e6 onto the NEG diagonal -> dmin 0); LB now 31/33/25.

### Engine v2 (pure Python, pruned) is ~4-5x faster on W1
claim: heads/tails in pure Python with pruning (stop scanning back when prefix-max(s) + max column D <= best)
are exact and 4.3x faster than the numpy loop on W1; sparse adjacency variant 1.5x on W3. IG iterations x4.8.
status: untested
evidence: Scratch/fast.py, fig.py, fig2.py (0 mismatches); Cand/v2 (draft P0012, selftest D0014 queued 02:30)
scope: speed only; W1 quality at 120 s shared CPU still 148-150.

### W1 plateau facts (self-checked)
- At ~149, 97/100 txns are critical (slack 0): the schedule is one chain; binding predecessor 1-2 back mostly.
- Exhaustive 6-window permutations on a 154 local optimum: 0 improvements -> window route (4) dead for k<=6.
- IG move outcomes at 148: 72% ties, 16% +1; T=0.35 lets the current drift to 150-152 (best kept).
- Tried, no gain at 120-150 s shared: memetic OX crossover (route 5: children beat best parent 6/26, final = plain
  IG), batched best-of-B IG (B=8..64), IG + insertion local search, hybrid block-insertion moves, T 0.15-0.25.
  All end 148-154, seed-dominated. Route 5 (memetic) refuted at this scale.
- W3: 28 reached once (30-s IG run, k=4..10, T=0.35). 30-s runs: about 40-50% reach 29.
