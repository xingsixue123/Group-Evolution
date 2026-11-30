# NOTES (private memory)

Study session done 2026-11-26. Pool and pr commands were unavailable then; nothing submitted.

## 0. Facts about the cost model (self-checked, Scratch/)

- `get_opt_seq_cost` equals a longest path in the DAG that the order induces. For i before j in the order with a conflict
  (same key, at least one write): s_j >= s_i + d(i,j), where d(i,j) = max over conflicting op pairs of (p_i - p_j + 1).
  s >= 1, makespan = max(s_i + L_i - 1). The txn's index in the order is NOT a time; no backfilling limits apart from these.
  Check: Scratch/dagmodel.py, 0 mismatches on 900 random orders. The fast evaluator also matched the simulator on SA-optimised
  orders (assert in Scratch/quicksa.py), so the insert_key_map quirks did not show up there.
- Equivalent per-key frontier: a read at pos p needs start >= lastW[k]-p+2, a write needs start >= lastAccess[k]-p+2.
  Scratch/fasteval.py `cost()`: 0.18 ms on W1 against 1.38 ms for the simulator (7.5x), 0.05 against 0.28 on W2, 0.03 against 0.19 on W3.
- Time-space view: for every conflicting pair, the offset s_j - s_i must avoid the open interval (-d(j,i), d(i,j));
  d(i,j)+d(j,i) >= 2 always, so exactly one orientation holds. PLUS the orientation must be acyclic (realisable by an order).
  Acyclicity matters: on W3 the CSP without acyclicity is feasible at H=28 (Scratch/csp.py), but every solution was cyclic.
  Given acyclic times, a topological order (Scratch/csp.py to_order) reproduces makespan <= H (seen: H=36 gives cost 36).
- W1: all 4950 pairs conflict, so the order is a single chain. d values in -1..16 (mostly 1..4, but many 9..16).
- W2: 50 long `r-W r-D w-D` + 18 `*` (L=21), 50 short `r-W w-W r-D w-D *` (L=5). Shorts per warehouse: 11,12,12,15.
- W3: d in {-7, 1, 9}. Classes (read key, write key) in Scratch output: max class 6 (9 reads, 2 writes). Writers per key: key2=17, key6=15.
  Forbidden offsets: same write key gives s_i != s_j; A writes y read by B gives s_B - s_A != 8; "mutual" pair (A=(a->b), B=(b->a)) gives |diff| >= 9.

## 1. Frontier (from BRIEF "What is known")

- Published totals: 212 (CORAL 4 agents, not reproduced: 228/237, no coverage check), 215, 216 (SA from 2nd eval),
  218 (CORAL 3h; also Coral Discovery's ALNS, 8-18% destroy + regret repair), 223 LEVI, 226-238 other systems; SeaEvo 196 unchecked.
- This run's evaluator: the best public program scores 224-228 (worst of 3); the others 232-250. Starting program: 371 (my cand-test: runs 369/364/371, gen 376).
- Per workload: W2 = 33 always; W3 = 31-38; W1 = 158-180. A total of 212-216 needs W1 at about 148-152.
- Recipe: NEH/regret insertion construction, relocate/swap/block moves, SA / ALNS / ILS, pairwise precedence scores,
  prefix snapshots for fast insertion probing.
- What limits it: more time with the same moves did not help (150 s per workload gave the same score); searches from random orders plateau;
  W3 variance (31-38) hurts the worst-of-3 score; most of the 600 s is unused.

## 2. Bounds (my derivations; self-checked, not VERIFIED)

| WL | longest txn | key/chain bound | other | frontier | start prog | my quick SA |
|---|---|---|---|---|---|---|
| W1 | 16 | per key: <= ~66 (key 4: 58 writes) | ATSP chain: M >= 16 + minHamPath(d) >= 16 + AP(111) = **127** | 148-158 | 250-260 | 158 (90 s, random start) |
| W2 | 21 | warehouse 4: 15 shorts, d(short->short same W) = 2: 1 + 2*14 + 5 - 1 = **33** | (tight) | 33 | 55-57 | 33 |
| W3 | 9 | key 2: 17 writers at pos 9: **25** | the CSP without acyclicity is feasible at 28, so it cannot prove more | 31-38 | 55-64 | 35 (45 s) |

- W2: the bound of 33 is attained, so W2 is at its lower bound (self-checked; nothing more to gain).
- W1: the ATSP relaxation is tight as a relaxation (an SA finds a path sum of 114; AP gives 111), so it cannot certify more than ~130.
  But the orders that are optimal for the ATSP have true makespans of 225-266: long-range constraints dominate (Scratch/atsp.py).
  For an SA order with M=160: 16 + sum of consecutive d = 153; 7 more comes from non-consecutive constraints (Scratch/gapcheck.py).
- W3: with the time order forced to match the orientation (Scratch/csp_mono.py), H=29 was infeasible. That is NOT a valid bound (the restriction can cut optima).
  The acyclic DFS (Scratch/csp_acyc.py) finds 36 at once, but times out at H <= 34 (50 s each): naive DFS is too weak.
- Largest gap: W1 in absolute terms (frontier ~150 against a bound of 127, which is probably loose; the start program is about 100 above).
  W3: frontier 31 against bound 25; its run-to-run spread (31-38) costs points in a worst-of-3 score.

## 3. Routes (probability that the route is the one that lowers the group's best verified total; sum 1)

R1 Order-space metaheuristic done properly (0.24). Idea: regret-NEH construction, then SA/ALNS with relocate/swap/block moves,
   fast incremental evaluation (prefix snapshots), a secondary tie-break objective (sum of ends), the whole 600 s spent with restarts.
   Source: CORAL 216/218, Coral Discovery ALNS. Reach: W1 150-155, W3 31-33, so 214-221. Needs: the fast evaluator (prototype exists) and snapshots.
   First step: port fasteval + SA to a candidate and measure the worst of 3. Dead if 5 min of SA stalls at W1 >= 155 in every run.
R2 Batched numpy evaluation and exhaustive neighbourhoods (0.14). Idea: evaluate every insertion position (or many candidate orders) at once,
   vectorised over candidates (state array of shape cand x keys), which makes full best-improvement relocate sweeps, VND and ILS affordable.
   Source: BRIEF speed notes. Reach: W1 ~150 if deeper local optima help. Needs: a batched evaluator that matches exactly.
   First step: write it and time it against 0.18 ms per eval. Dead if it is < 5x faster per eval, or exhaustive sweeps end at the same optima as SA.
R3 Time-indexed / forbidden-offset search with acyclicity (0.12). Idea: search over start times directly (s_j - s_i not in the forbidden
   interval), with the orientation kept acyclic (reachability bitsets); moves place a txn in a time hole, or eject and repair in time space;
   convert to an order by topological sort. Source: my reformulation (job-shop / T-colouring analogy). Reach: W3 optimum (unknown, in 26..31)
   on every run; perhaps W1 holes that order-space moves cannot reach. Needs: a strong time-space solver (min-conflicts/tabu or LNS, not plain DFS).
   First step: W3 time-space LNS seeded from an SA order, fixed H decreasing, aiming for <= 31 every run in <= 60 s. Dead if it cannot match
   order-space SA on W3 (<= 33) and gives W1 nothing beyond the polish.
R4 Prefix beam search / B&B with state dominance (0.14). Idea: the state after a prefix is (lastW[k], lastAccess[k]) plus the remaining multiset;
   use wide beams (1e3-1e4) with dominance pruning (componentwise frontier) and identical-txn classes (W3: about 40 classes). Exact for W3?
   Source: the beam width 3-4 seen in public programs; DP with dominance. Reach: W3 optimal, W1 a strong start (~155?). Needs: a good beam score
   (frontier sum, a remaining-work bound). First step: beam on W3 with class counts. Dead if beam width 1e4 does not beat SA.
R5 Memetic / elite pool and recombination (0.12). Idea: a population of locally optimised orders, crossover (OX/precedence-preserving,
   path relinking), local search on children. Source: path relinking in public programs. Reach: W1 1-3 below SA plateaus.
   Needs: a fast LS (R1). First step: elite of 8 SA runs with path relinking. Dead if children never beat their parents after LS.
R6 Surrogate-guided search (0.12). Idea: SA on a cheap surrogate (window-K longest path: only the last K predecessors, O(K) deltas;
   or consecutive-d plus a penalty), then polish on the true cost. Makespan is about 16 + consecutive d + small, but long-range terms matter.
   Source: pairwise-precedence ideas, ATSP view. Reach: many more evaluations, maybe W1 150. Dead if surrogate optima polish to no better than plain SA.
R7 Robustness and allocation for worst-of-3 (0.12). Idea: spend the budget where it pays (W1); stop W2 at its computed lower bound
   (a general rule: compute LB = max(longest txn, key-chain bounds) and stop when it is reached); run several restarts and keep the best;
   reduce W3 variance. Source: scoring rule. Reach: removes 2-6 of variance points. First step: a per-workload time profile. Dead if the worst-of-3 already equals the mean.

Cumulative: R1 0.24, R2 0.38, R3 0.50 (first > u = 0.4397), so the sampled route is **R3**.

## 4. Chosen route: R3 time-indexed / forbidden-offset search (sampled with u=0.4397)

Plan:
1. Build a time-space state: starts s_i, a per-pair orientation, reachability bitsets (Python ints) for acyclicity, horizon H.
   A move: take txn i out, place it at any time v that violates no forbidden offset and creates no cycle; min-conflicts/tabu when H is tightened.
2. W3 first: seed with an order-space SA result (35), compute times, set H = M-1, and repair conflicts by tabu over (txn, time).
   Goal: <= 31 on every run in <= 60 s. Then try to prove or approach the optimum (and a valid lower bound: acyclic B&B with class symmetry).
3. Then W1: time-space LNS (remove the k txns around the critical path, re-place them by a time-indexed DFS/beam with acyclicity),
   alternating with order-space SA. Measure against plain SA at an equal time.
4. A candidate = the general solver: R1 SA as the base, plus the R3 time-space refinement; generic rules only (no instance fingerprints).
   The program must work on relabelings (check with cand-test --gen-runs).
Fallback if R3 dies (the dead-signal in R3): move to R4 (beam + dominance) for W3 and R1 for W1.

## 5. Practical notes for later

- cand-test shares CPU with other agents; compare candidates within one call. The check gives one whole core; the limit is 600 s total across 3 workloads.
- Scratch files: dagmodel.py (d-matrix, DAG cost), fasteval.py (fast exact evaluator), quicksa.py (SA calibration), bounds.py (Hungarian AP bound),
  atsp.py, gapcheck.py, csp.py / csp_mono.py / csp_acyc.py (time-indexed DFS).
- Status words: nothing VERIFIED or CHECKED yet. All numbers above are self-checked.

### W2 lower bound 33
claim: every order of WORKLOAD_2 has makespan >= 33 (15 shorts on warehouse 4 pairwise need start offsets >= 2, last ends >= 1+28+4).
status: untested
evidence: own derivation; the forbidden-offset model checked against the simulator in Scratch/dagmodel.py
scope: W2 only; together with SA reaching 33 it means W2 needs no further work. Not reviewed.

### W1 chain lower bound 127
claim: every order of WORKLOAD_1 has makespan >= 127 (all pairs conflict; M >= 16 + min Hamiltonian path over d >= 16 + assignment bound 111).
status: untested
evidence: Scratch/bounds.py
scope: a valid but loose bound; the ATSP relaxation cannot give more than ~130 (a heuristic found a path sum of 114). Says nothing about whether 148 is near optimal.

### W3 acyclicity is binding
claim: on WORKLOAD_3 the forbidden-offset relaxation without acyclicity is feasible at horizon 28, but its solutions are cyclic (not realisable).
status: untested
evidence: Scratch/csp.py output (H=28 feasible, cyclic)
scope: time-space methods must enforce acyclicity; it does not bound the true optimum (which lies in [25, 31]).

## 6. Main-session log (2026-11-26)

- Pool empty at start. Side session reviewed P0003 (relocate descent + exact O(n) all-position insertion scan, ~220: W1 ~152, W3 31-37).
- Exact insertion: M(R+t at p) = max(M(R), H_p + T_p); H_p = prefix max(s_i + d(i,t)), T_p = suffix max(d(t,j) + q_j), q = tail.
  Mine: Scratch/c1/lns.py (dmatrix, heads_tails, scan; 0 mismatches against the simulator).
- v1 (plain SA, Scratch/c1/initial_program.py): cand-test 223 (W1 152-156, W2 33, W3 34-35). Superseded.
- R3 attempts on W3: the acyclic time DFS (csp_acyc) and the class B&B with per-key Jackson LB (Scratch/bb3.py) both time out at H<=34. Plain DFS is dead.
- SA tie-break weights on W3: 35-37 for all alpha. Order-space SA is weak on W3.
- **Ruin & recreate (LNS) with exact regret/greedy reinsertion** (Scratch/c1/lns.py `lns`): W3 30/31/33 in 60 s, W1 149 in 120 s (loaded machine).
  This is the time-space "eject and repair" of R3 (best insertion = best time hole that keeps acyclicity). Candidate v2 = Scratch/c1/v2.py.
- Pool news: P0004 216 (ALNS + regret, batched probes), P0001 215 (SA on insertion + key-rank layer construction: W3=29 in seconds),
  **P0006 210** (iterated greedy + exact all-position insertion, restarts; W1 147-148, W3 29). Bar = 210 (as of 02:30).
- P0010 (my v3 = plateau-accept LNS, Scratch/c1/v3.py) selftest D0012: 214 (151+33+30, 151+33+29, 148+33+32). Would NOT merge; not submitted.
- W3: LNS started from P0001's layer-29 schedule stays at 29 over 3x150 s (never 28). 29 may be optimal (unproved).
  My LNS alone on W3: 29-32. Weighted secondary objective and kicks: no help.
- W1 analysis (148 solution): 97/100 txns critical; 16 + sum of consecutive d = 144; long-range adds about 4. The four common keys
  determine d for only 61% of pairs; 95 distinct profiles, so no exploitable structure.
- Block (Or-opt) exact scan, Scratch/c1/block.py: through-block cost = max_{u<=v} H_p(b_u) + P[u][v] + T_p(b_v); exact (0 mismatches).
  Block moves: 148/149 at 150 s, no clear gain.
- **SA acceptance on LNS** (f = M + crit/n, T 0.5 -> 0.05 over 450 s): W1 **146 and 147** (best reached at ~90 s, while T was still ~0.3).
  The temperature schedule looks like the lever. Experiments: Scratch/c1/w1_temp.txt.
