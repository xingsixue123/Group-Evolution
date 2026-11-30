# NOTES (private memory)

Study session done 2026-11-26.

## STATUS (update me)
- Pool best: P0006 = 210 (iterated greedy, head/tail exact insertion, through-path tie-break, T=0.35, restarts;
  W1 147-148, W3 29). P0001 215, P0004 (mine) 216. P0009 (other, LNS head/tail) 211-212 under review.
- KEY PRIMITIVE (from P0009/P0006, verified myself): start = longest path with pairwise lag D; inserting x at p
  costs max(M(P), head_p(x)+tail_p(x)) via prefix/suffix maxima -> probe 0.035 ms vs 5-8 ms numpy sim.
- Mine: block_v5.py (ALNS on this primitive: regret-2, block relocation exact via in-block heads/tails,
  crit-gap destroy, tiek=0) selftest D0013 pending in draft P0005. v4 selftest D0008: 215 (W1 150, W3 30-32).
- block_v6.py = v5 + exact best permutation of a random window of 7 (all 5040 perms vectorised, 1.9 ms).
- Local CPU ~6-10% of a core per process; selftest-check is the real measurement (one at a time).
- Workflow: Cands/assemble.py block.py out.py; Cands/verify5.py (exactness incl. probes/window),
  Cands/smalltest.py, Cands/lbtest.py; Scratch/exp.py block W secs seed [k=v] (CPU-time budget).

## 0. The cost model, restated (self-checked; Scratch/fastsim.py matches get_opt_seq_cost on 900 random (partial) orders, 0 mismatches)
- Locks are held for ONE time step only. Per key k keep W[k] = latest write time, A[k] = latest access time
  (insert_key_map keeps the list sorted by time, so key_map[k][-1] is the max; find_earliest_read returns the
  latest write + 1). A write at time t needs t > A[k]; a read needs t > W[k]. txn start s >= 1; op at pos p runs
  at s+p-1; makespan = max(s + L - 1). Earlier txns in the order are never displaced; no gap filling.
- Equivalent pairwise form: s_j = max(1, max over earlier i conflicting with j of s_i + d(i,j)),
  d(i,j) = max over conflicting op pairs (same key, >=1 write) of p_i - p_j + 1. Makespan = longest path in the
  order-DAG with weights d, + L - 1.
- W1: EVERY pair of txns conflicts (complete graph), d in [-1,16], mostly 1..4, but 9..16 for ~1300 ordered pairs
  (late write in i, early access in j). W2: 19% of pairs conflict, d in {0,1,2,3}. W3: 29%, d in {-7,1,9}
  (w->w 1, w->r 9 i.e. a full serialisation, r->w -7 free).
- Speed: pure-Python fastsim ~5.8k full W1 evals/s inside a plain SA loop.

## 1. Frontier (from BRIEF "What is known")
- Best reported totals: 212 (CORAL 4 agents, not reproduced, grader didn't check coverage), 215, 216 (single
  agent SA from 2nd eval), 218 (ALNS, remove 8-18%, regret repair), 223 LEVI; others 226-238. Best public program
  measured with this evaluator: 224-228 (worst of 3 matters here!).
- Per workload in public programs: W2 = 33 always; W3 31..38; W1 158..180. W1 ~ 70% of total. A total of
  212-216 needs W1 ~148-152 with W3 ~31.
- Built from: NEH/regret insertion construction, relocate (+swap/block/reversal) moves under SA/ALNS/ILS,
  pairwise precedence scores for a start order, prefix snapshots for speed.
- Limits: "more time with the same moves did not help" (best public program, 150 s/workload, same score);
  random-start searches plateau; nobody used most of the 600 s with a stronger neighbourhood.

## 2. Bounds (self-checked; scripts in Scratch; CLAIMED, not reviewed)
| workload | max len | per-key window bound | other bound | best known | starting prog | my plain SA |
|---|---|---|---|---|---|---|
| W1 | 16 | 67 (key with 54 writes, releases/tails) | **127**: all pairs conflict => ms >= 16 + sum of d over consecutive pairs; assignment relaxation of that ATSP (with a 0-cost dummy) = 111 | ~150-158 (est.) | 255-262 | 164 (60 s), 159-163 (240 s) |
| W2 | 21 | 24 | **33 = tight**: 15 short txns `r-W w-W r-D w-D *` on warehouse W=4 pairwise have d = 2 in both orders => starts span >= 28, end >= 1+28+4 = 33 | 33 | 55-56 | 33 |
| W3 | 9 | **25**: a key with 17 writes, all at pos 9 => writes at distinct times >= 9 | — | 31-38 | 61-71 | 37 (60 s), 35 (120 s) |
- Per-key window bound: for ops on key k with pos >= a and tail L-pos >= b: C >= a + b + (#writes + [any read]) - 1.
- W1 ATSP view: SA on the chain-sum surrogate reaches sum 117 (surrogate 133), so the ATSP relaxation cannot give
  more than ~127-133. But the chain-optimal order has TRUE makespan 226: long-range edges (d 9..16 between
  non-adjacent txns) dominate. A stronger W1 bound must capture long-range edges (open).
- Gaps: W1 ~25-30 above LB 127 (largest, and the bound may be weak); W3 ~6 above 25; W2 none.
- Critical path of a 164 W1 schedule: 76 txns, 62 of the 75 edges between order-neighbours, start gaps mostly
  1-2, but THREE jumps of 10, 10, 13 cost 33 of the 164. Avoiding big jumps is where W1 gains are.
- W3 structure: txn = edge (read key -> write key), 40 distinct edge types (identical txns!), bipartite
  {1..5}<->{6..10}. Key-order "two-wave" layering (forward edges first, then backward, each sorted by decreasing
  key rank) + SA over key orders gives only 36 by itself (Scratch/w3layer.py).

## 3. Routes (order fixed before sampling; probabilities = chance it is the route that lowers the group's best)
R1. Fast SA engine. Idea: SA on relocate/swap/block moves with threshold-accept early abort (draw the acceptance
  threshold first; prefix makespan is monotone, so stop the evaluation as soon as it exceeds it) + prefix
  snapshots, ~5-10x more evals; start from NEH; full ~480 s budget, reheats. Source: CORAL SA (216), brief 2/4.
  Reach: W1 ~152-156, W3 ~32. Needs: exact fast evaluator with abort. First step: build + verify evaluator,
  measure evals/s. Dead if: at >=5x evals W1 stays >= 158 over 3 seeds. p = 0.22
R2. ALNS / iterated greedy destroy-repair. Idea: remove 8-18% (random, related = sharing hot keys / around the
  big critical-path jumps, segment), repair by regret-2 best insertion with prefix-snapshot probing, SA-type
  acceptance, adaptive operator weights; polish with relocate. Source: Coral Discovery ALNS (218), NEH (Cheng et
  al. VLDB'24). Reach: W1 ~150-155 (large moves cross the barriers that relocate SA cannot). Needs: fast
  insertion probing (all positions of one txn) — batch or abort-pruned. First step: insertion probe for one txn
  at all positions, timed. Dead if: per-iteration cost forces <2000 iterations and W1 >= 160 at 400 s. p = 0.18
R3. Critical-path-guided tabu search (job-shop N5/N7 analogue): moves only on critical-path txns, especially
  breaking the large-gap edges (move the successor before the predecessor, or move blocks across the jump).
  Source: Nowicki-Smutnicki job-shop tabu; brief "move earlier the txn that sets the makespan". Reach: W1 ~150.
  Needs: critical-path extraction with the evaluator (Scratch/crit.py has it). First step: measure how often a
  random improving relocate involves a critical txn. Dead if: CP-restricted moves are no better than random
  relocates per second. p = 0.15
R4. Wide beam search construction with a state potential (prefix W/A arrays; score = makespan + lambda*sum of key
  frontier times / slack), width 100-1000, numpy-batched; then polish (R1). Source: public beam width 3-4. Reach:
  good starts (~160?), unclear final gain. Needs: a potential that predicts the future. First step: beam width
  100 on W1 vs NEH. Dead if: beam start + polish equals NEH + polish. p = 0.12
R5. Surrogate-guided search: cheap O(1)-delta SA on a surrogate (chain sum + penalties for long-range d within a
  window), then polish with the true cost. Source: pairwise precedence (brief 3), ATSP view above. Reach:
  unclear; the pure chain surrogate gives true 226 (bad). Needs: a surrogate correlated with the true cost.
  First step: measure rank correlation of windowed surrogate vs true on SA trajectories. Dead if: correlation
  < 0.7. p = 0.05
R6. W3 structure solver: txns as key edges, identical txns, two/three-wave layering from a key order, exact-ish
  search (B&B over waves / key orders) + true-cost refinement; general rule (applies to any workload; only pays on
  read-then-write ones). Reach: W3 28-30 vs 31 (gain 1-3, maybe 6 vs a weak group W3). Needs: a construction
  that beats 31. First step: SA over (key order + within-wave order) seeds into true-cost SA. Dead if: W3 never
  below 31 after this. p = 0.10
R7. Memetic / path relinking: elite pool of SA/ALNS orders, precedence-preserving crossover (OX/PMX-like on
  relative order), relinking moves. Source: public path relinking; PFSP memetic algorithms. Reach: W1 ~150?
  Needs: diverse good elites cheaply. First step: measure common-precedence share between two 160 orders.
  Dead if: crossover children polished never beat parents. p = 0.10
R8. Exact window optimisation: B&B over permutations of w=6-8 consecutive txns (prefix snapshot + suffix
  evaluation with abort), sliding windows as intensification at the end. Source: public "exact search over the
  last few txns". Reach: small polish (1-3 on W1). Needs: fast suffix eval. First step: try on a 160 order.
  Dead if: no improvement on SA local optima. p = 0.08
Sum = 1.00.

## 4. Chosen route (sampled with u = 0.2909: cumulative 0.22 (R1), 0.40 (R2) > u) => **R2: ALNS destroy-repair**
Plan:
1. Shared infrastructure (needed by every route): compiled ops, fast exact evaluator (verify against
   get_opt_seq_cost on >=1000 random orders and on relabeled workloads), early-abort variant, prefix snapshots;
   general lower bounds (max len, per-key window bound, pairwise-clique bound like the W2 one) to stop early
   (W2 reaches 33 = LB in well under a second).
2. Insertion probe: for txn x and partial order P, makespan of inserting x at every position; prefix snapshots +
   abort at best-so-far; possibly numpy batch across positions. Time it on W1.
3. ALNS loop: destroy operators (random q; related: txns sharing written hot keys; segment; around the largest
   critical-path start gaps), repair (greedy best insertion, regret-2, random order of insertion with noise),
   acceptance SA-like on true cost, adaptive weights; periodic relocate polish (R1 style moves) on the incumbent.
4. Budget: wall-clock per call, total <= ~480 s over 3 calls (check gives a whole core; here CPU is shared, so
   compare candidates within one cand-test call). Do not fingerprint workloads; allocate time by a general rule
   (e.g. stop when LB reached; budget proportional to n * ops).
5. Compare against plain SA (sa.py: W1 159-163 at 240 s) with equal time; W1 is the target. Then submit a claim
   when cand-test shows a valid score below the pool's best.
Fallback if R2 is dead (criterion above): R1 (fast SA with abort), which shares the infrastructure.

## 5. Things my later self should know
- Score = WORST of 3 official runs; plus 1 relabeled run must be <= 1.10x. Variance matters: robust > lucky.
- get_best_schedule is called 3 times with no workload index; module-level state is allowed but don't
  fingerprint workloads. A module-level wall clock started at the first call is a general way to share budget.
- Do not trust gains of 1-2 without re-running.
- No scipy in the container (wrote my own Hungarian in Scratch/dmat.py).

## Files (Scratch)
fastsim.py (compiled ops + exact cost), dmat.py (d matrix, Hungarian), lb1.py (assignment LB W1), keylb.py
(per-key window bound), crit.py (critical path), sa.py (plain relocate SA), atsp_sa.py (chain surrogate),
w3layer.py (W3 layering), stats.py, w2.py.

### W2 lower bound 33
claim: every order of WORKLOAD_2 has makespan >= 33 (15 short txns on warehouse 4 pairwise have d = 2 both ways).
status: untested
evidence: self-checked reasoning + Scratch/w2.py counts; plain SA reaches 33
scope: W2 only; says W2 cannot improve below 33, nothing about W1/W3

### W1 lower bound 127
claim: every order of WORKLOAD_1 has makespan >= 127 (all pairs conflict; assignment relaxation of consecutive-d ATSP = 111, +16).
status: untested
evidence: Scratch/lb1.py (own Hungarian; cross-checked vs brute force on 200 random matrices n<=6)
scope: W1 only; likely far from tight (best known ~150); does not capture long-range edges

### W3 lower bound 25
claim: every order of WORKLOAD_3 has makespan >= 25 (a key written by 17 txns, all at pos 9).
status: untested
evidence: Scratch/keylb.py
scope: W3 only; per-key bound, ignores the cycle structure; best known 31

### ALNS with regret insertion beats plain SA on W1
claim: ALNS (destroy 4-12, regret-2 insertion, tie-break by sum of ends, SA acceptance) reaches W1 151-152 in 300 s on one core, vs plain relocate SA 159-163 in 240 s (contended).
status: untested
evidence: selftest D0004 of P0004 (213/216/214); Scratch/sa.py runs
scope: W1/W3 with this budget; says nothing about longer budgets or other neighbourhoods

### Sum-of-ends tie-break matters on W3
claim: lexicographic (makespan, sum of ends) in repair + acceptance on ms + se/(n ms) lowers W3 from 34-35 to 29-32 (same time).
status: untested
evidence: Scratch a3s1_*/a3s0_* (2 seeds each, contended)
scope: W3 (also used on W1); count-at-makespan objectives gave similar results (r3c/r3d)

### W1 good schedules are tight chains
claim: in a W1 order of makespan 153, every start but one equals predecessor start + d(prev, cur); true makespan 153 vs chain bound 16 + sum of consecutive d = 152.
status: untested
evidence: Scratch analysis of r1_regret.txt order
scope: one W1 schedule; suggests O(1) chain filtering of moves, not that the optimum is a chain
