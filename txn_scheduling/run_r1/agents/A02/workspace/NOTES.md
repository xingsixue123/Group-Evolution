# NOTES (private memory)

Study session done 2026-11-26. No PRs yet. Run end time: see /workspace/CLAUDE.md (absent during study).

## 0. Cost model, as I understand it (self-checked)
- `get_opt_seq_cost(order)`: list scheduler. Txn i gets start s_i = max(1, max over its ops (k,p) of key_start(k)-p+1),
  where for a WRITE key_start = (max time of any earlier op on k)+1, for a READ key_start = (time of last earlier
  write on k)+1 (no constraint if no write yet). Op at position p runs at s_i+p-1. Makespan = max_i s_i+L_i-1.
- `insert_key_map` (keys have s==e) is just a stable sorted insert by time, so key_map[k][-1] is the max-time op;
  writes are always the new max. No other quirk matters. Own ops of the same txn never constrain each other.
- Equivalent: makespan = longest path in the DAG "i before j in order and they conflict" with weight
  delta_ij = max over conflicting shared keys of (p_i(k) - p_j(k) + 1)   (can be negative), sources s>=1, +L-1.
- Exact fast evaluator: /workspace/Scratch/fasteval.py (`compile_wl`, `cost`), matches the simulator on 900 random
  orders/prefixes; ~0.18 ms on W1 unloaded (simulator ~0.6 ms), ~0.025 ms on W3. Under load in this container it is
  ~5x slower (shared CPUs: other agents) -> compare candidates in one cand-test call.

## 1. Frontier (from BRIEF "What is known")
- Best published totals: 212 (CORAL 4 agents, not reproduced: reruns 228/237, coverage unchecked), 215 (best single
  CORAL agent), 216 (SA from eval 2, Coral Discovery), 218 (3h agent; ALNS remove 8-18% + regret repair), 223 LEVI,
  226-238 other evolvers. SeaEvo 196 unverified grader. Starting program 340-390 (I measured 381 worst: 348/365/381,
  W1 239-267, W2 55-56, W3 53-59).
- In THIS evaluator (worst of 3): best public program 224-228, others 232-250.
- Per workload public: W2 = 33 always; W3 31-38 (variance!); W1 158-180. W1 ~70% of total. 212-216 needs W1 ~148-152.
- Built from: NEH/regret insertion construction, beam (3-4), relocate moves + swaps/blocks/reversals, SA / ALNS /
  IG / ILS, pairwise precedence scores, caching + prefix snapshots.
- Limits: more time with same moves did NOT help (150 s/workload = same score as 50 ms). Random-start searches
  plateau. Time only pays with stronger search (bigger neighbourhoods/restarts/destroy-repair) - untested.
- Score = WORST of 3 runs -> variance is as important as the mean (esp. W3 31..38).

## 2. Bounds (self-checked, CLAIMED level; scripts in /workspace/Scratch)
- W2: LB 33 = achieved -> W2 is at its bound. Proof: 15 short txns `r-W w-W r-D w-D *` on warehouse key 4 (only
  shorts write W keys). Consecutive shorts on the same W: second's read must follow first's write -> s' >= s+2.
  So last starts >= 1+2*14 = 29, ends >= 33. (Long txns only add constraints.)
- W1: every ordered pair of txns conflicts (9900/9900; keys 1-4 in every txn). Chain bound: for any order,
  M >= 16 + sum of delta over consecutive pairs (valid since every consecutive pair conflicts; checked on 300 random
  orders). min over orders >= assignment relaxation (Hungarian with a dummy start/end node) = 111 -> **W1 >= 127**.
  Heuristic ATSP on the chain objective reaches 130, so this chain-type bound cannot exceed ~130 (ATSP opt in
  [127,130]). Chain-optimal orders have REAL makespan 235-262: skip edges (capacity of hot keys) dominate, so the
  ATSP surrogate is useless as a heuristic. Single-key bounds are weaker (max 67, key 1: 55 writes, head 9, tail 3).
  Gap: best known ~150 vs 127 -> W1 has the largest absolute gap and the bound is weak; true opt unknown.
- W3: txn = read a at s, write b at s+8 (A: a in 1..5, b in 6..10; B: reverse). Pair weights: RAW +9, WAW +1,
  WAR -7. Key 2 has 17 writers -> 17 distinct write times >= 9 -> **W3 >= 25**. Best known 31, my SA 31-32.
  Acyclicity matters: txns i=(x->y), j=(y->x) (opposite kinds, reading each other's write key) with |s_i-s_j|<9
  cannot both avoid the +9 -> within any 9-wide window the txns' key arcs must form a DAG. A stronger W3 bound
  (time-indexed + acyclicity) is open; needs a custom B&B (no LP/MIP solver available: no scipy/ortools/pulp).
- W3 read/write-key table (rows read key 1..10, cols write key):
  low->high block rows1-5 cols6-10: [2 2 4 2 2],[4 1 3 2 0],[3 4 0 0 1],[2 4 0 0 2],[4 1 2 2 3];
  high->low rows6-10 cols1-5: [3 2 0 2 1],[1 3 0 0 4],[2 3 3 0 2],[2 4 6 1 0],[2 5 1 1 2].
- Totals: LB 127+33+25 = 185 vs best known ~212-216. Gap largest on W1 (127 vs ~150; public reach 158-180).

## 3. Measurements (my scratch, loaded machine)
- Plain SA (relocate 70% / swap 30%, T 2->0.05, random start, full eval): W1 60 s: 159,162; 240 s (~500k iters,
  loaded): 155,156,157,160. W3 60 s: 37,37 (plateau: makespan is a max -> flat).
- SA with objective M + lam*sum(end times): W3 lam 0.01: 40 s: 32,34; 120 s: 31,32. lam 0.002 worse (34,37).
  W1 lam 0.002 40 s (6 procs): 169,169 (worse, fewer iters; untested properly).

## 4. Routes (core idea | source | reach | missing | first step | dead if | P)
R1 Strong SA on the exact cost, full 600 s budget | CORAL 216 SA | W1 ~150-154, W3 31, W2 33 -> ~214-218 worst-of-3 |
   fast incremental eval (prefix snapshots / batched), tie-break objective, time split, restarts from good
   constructions | port fasteval + SA with secondary objective, measure 6 seeds per workload | 10x more effective
   iterations do not move W1 below 156 | P=0.25
R2 ALNS destroy/repair with regret insertion (remove 8-18%, related removal by shared hot-key positions) | Coral
   Discovery 218 | W1 ~150 | fast best-insertion over all positions (prefix snapshots) | implement regret repair
   with snapshot insertion; compare against R1 at equal time | stuck >= R1 at equal time | P=0.12
R3 Decision version in time space: fix target M, assign start times s_i, min-conflicts/tabu search on conflict
   penalty (per-key WAW/RAW collisions + acyclicity), order by s, then verify with simulator; lower M on success |
   graph-colouring/tabucol, CP-style scheduling | could break the permutation plateau (smooth penalty landscape) |
   a penalty model whose zero-penalty states the list scheduler reproduces (order consistency) | prototype on W3
   (2 ops/txn) then W1 | cannot find zero-conflict at M below R1's result on W3 or W1 | P=0.12
R4 Bounds / exact search: tighter LBs (W3 time-indexed B&B, W1 Lagrangian), exact search over last k txns, use bounds
   to stop early / prune | AP bound here | gives certificates, small gains (exact tail) | B&B code | W3 B&B for M=30 |
   B&B doesn't finish in minutes | P=0.04
R5 Beam search / NEH-regret construction with wide beams + multistart, then short polish | Cheng et al. NEH, public
   beam 3-4 | W1 ~155? good starts for R1 | fast insertion eval | beam width 10-50 on W1, measure | constructions
   + polish no better than SA from random at equal time | P=0.07
R6 Population: elite pool + path relinking / order crossover (OX, precedence-preserving) between SA results |
   public path relinking, GA lit. | W1 maybe -2 vs single SA | elite diversity measure | relink two 155 orders,
   polish | children never beat parents after polish | P=0.08
R7 Budget/variance engineering for worst-of-3: adaptive time allocation (W2 stops at 33 = LB, W3 until 31 or
   bound, rest to W1), restarts with keep-best, robust parameters | scoring rule analysis | shaves the worst-run tail
   (W3 38->31 is 7 units) | stats over many runs | measure per-workload run distributions | spread already
   minimal | P=0.15
R8 Critical-path-guided neighbourhood (job-shop N5/N7 style): compute the longest path of the current order, only
   move txns on/near it (move critical txn earlier/later across critical arcs), tabu search | JSP Nowicki-Smutnicki,
   brief's "move earlier the txn setting the makespan" | W1 below SA plateau via focused moves | critical path
   extraction from the scheduler (track argmax predecessor per txn) | implement path tracking + tabu | no gain vs
   R1 at equal time | P=0.17
Sum = 0.25+0.12+0.12+0.04+0.07+0.08+0.15+0.17 = 1.00

## 5. Chosen route (sampled, u=0.1132): R1 (cumulative 0.25 > 0.1132)
Plan:
1. Candidate skeleton in /workspace/Scratch/cand/: EVOLVE block with compiled fast evaluator, per-workload SA with
   objective M + lam*sum_end (lam tuned per workload: W3 needs it), relocate/swap/block moves, time budget (total
   ~450-500 s measured with time.perf_counter, leave margin; check runs get a full core, mine are ~5x slower).
2. Make insert moves cheaper: prefix state snapshots (lw/mx arrays per prefix) so a move from i to j only re-sims
   from min(i,j); early exit when partial makespan already exceeds current+threshold.
3. Budget: W2 stop at 33 (it is the LB; general rule: stop at a computed lower bound such as max-key chain bound),
   W3 restarts until no improvement, W1 the rest; seeds from time-independent RNG.
4. Measure with cand-test --runs 6; target worst-of-3 <= 218 first, then push W1.
5. Generality: nothing workload-specific beyond parameters chosen from measured properties; the relabeling test
   permutes txns and keys -> random-start search is invariant in distribution.
Side ideas to keep: R8 critical-path moves as an R1 move type; R7 budget logic is part of step 3.

## 5b. Progress log (main session)
- P0002 submitted 01:39 (SA baseline, Scratch/cand/block.py -> v1.py). Selftest full check: score 218
  (153+33+32, 151+33+31, 153+33+31), relabel 217. Loaded cand-test here said 228: the check core is ~3-5x faster.
- R3 time-space tabu (Scratch/tspace.py): state = start times s_i; pair (i,j) conflicting ok iff
  s_j-s_i>=D[i,j] or s_i-s_j>=D[j,i]; penalty = #violated pairs; tabucol-style best move over conflicted txns
  (numpy, ~9k it/s loaded). Decrease M by 1 after each zero-penalty state. ORDER MUST BE A TOPOLOGICAL SORT of
  forced orientations (order_from_starts), not sort-by-s (D can be 0/-1 -> ties wrong). With it real makespan <= M.
  W1 from random: 151 in ~4.5 min loaded (152 took 1.9M its). Very promising vs SA (151-153 on a full core).

- 02:00 pool: P0004 merged (ALNS regret-2, score 216). P0002 withdrawn (218 > 216).
- 02:17 P0001 merged (SA + key-rank layer construction, 215, W3 = 29 every run).
- 02:21 P0006 merged: SCORE 210 (148+33+29, 147+33+29, 148+33+29). IG with exact O(n) all-position insertion
  via heads/tails on pairwise D. THE BAR: need W1 <= 147 in all 3 runs (W3 29, W2 33).
- Loaded equal-time W1 400 s: ALNS(P0004) alone 155,156; ALNS 50% + tabu 50% 152,153; 25/75 153,153.
- tabu speedup: precomputed per-txn templates tmpl[j][i, u+V0] (penalty window depends only on s_i - s_j):
  1.45x more it/s (verified equal to the old bad()).
- v5 = P0006 + tabu phase (_TABU_SHARE of each budget at the end; falls back to IG when model not exact,
  e.g. W3). Files Scratch/v5/v5block.py, drive5.py (sets _SEC_PER_OP to give a workload N seconds).

## 6. Scratch inventory
- fasteval.py (exact evaluator + test), sa.py (plain SA), sa2.py (SA with sum-of-ends tie-break, cost2),
  delta.py (delta matrix, Hungarian, AP bound), atsp.py (chain surrogate experiment), stats.py (per-key stats).

### W2 lower bound 33
claim: Every order of WORKLOAD_2 has makespan >= 33 (15 short txns on warehouse key 4 force start gaps of 2).
status: untested
evidence: own derivation in section 2; public programs reach exactly 33
scope: W2 only; says W2 cannot improve below 33, nothing about W1/W3

### W1 chain/assignment lower bound 127
claim: Every order of WORKLOAD_1 has makespan >= 127 (16 + assignment relaxation of consecutive-pair deltas = 111).
status: untested
evidence: /workspace/Scratch/delta.py (Hungarian verified by brute force), chain bound checked on 300 random orders
scope: W1 only; chain-type bounds cannot exceed ~130 (heuristic ATSP 130); does not say 127 is reachable

### W3 lower bound 25
claim: Every order of WORKLOAD_3 has makespan >= 25 (17 writers of key 2, write at position 9, distinct times).
status: untested
evidence: own derivation in section 2
scope: W3 only; weak; acyclicity-based stronger bound open
