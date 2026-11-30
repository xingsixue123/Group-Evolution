# NOTES (private memory)

Study session 2026-11-26. No submissions yet. Scratch code in /workspace/Scratch/ (clean.py = exact fast cost
model + parser, pair.py = pairwise-delay matrix + Hungarian, bounds.py, sa_try.py, checks.py, baseline.txt).

## 0. Cost model, restated (self-checked)
- Clean equivalent of get_opt_seq_cost (0-based): txn j in order gets start
  s_j = max(0, max over its ops of (bound - p)), write bound = 1 + max time of ANY earlier op on key,
  read bound = 1 + max time of earlier WRITE on key; makespan = max_j (s_j + len_j).
  Equivalently s_j = max(0, max_{i<j} s_i + d(i,j)) with d(i,j) = max over conflicting op pairs (p_i - p_j + 1),
  -inf if no conflict. Makespan = longest path in the order's DAG + len.
- clean_cost matched the simulator on 900 random (partial) orders and on ~300 orders along hill-climbing
  trajectories for all 3 workloads (0 mismatches); the d-matrix formula matched too. insert_key_map quirks did not
  show up; keep testing on very optimized orders before relying on a reimplementation in a candidate.
- No gap filling: a txn never starts before an earlier conflicting op ends; any conflict-serializable
  schedule is reachable by list-scheduling its serialization order, so optimum = min over permutations.
- Baseline (cand-test /app/initial_program.py): score 384 [mean 368, best 358]; runs 274+55+55, 254+55+53,
  249+55+54; relabel 372; ~1.2 s per run.
- Naive SA (insert/swap, random start, clean_cost, ~1.4 ms/eval W1, 0.25 ms W3): W1 169/177 in 120 s,
  W3 36/36 in 60 s. Plain hill climbing W1 211, W3 53. The flat max objective is a real problem on W3.

## 1. Frontier (from BRIEF "What is known")
- Best published totals 212 (CORAL 4 agents, not reproduced, reruns 228/237, no coverage check), 215, 216 (SA from
  eval 2), 218 (ALNS remove 8-18% + regret repair), 223 LEVI, 226-238 others. Best public program in THIS evaluator:
  224-228 (worst-of-3 scoring hurts).
- Per workload: W2 = 33 always; W3 31-38 (variance!); W1 158-180 (70% of total). 212-216 needs W1 ~148-152.
- Built from: NEH/regret insertion, beam (3-4), relocate/swap/block/reversal moves, SA / ALNS / IG / ILS,
  pairwise precedence scores, path relinking, exact tail search. Public programs use ~50 ms per workload;
  giving them 150 s did NOT help -> the limit is the search, not time.
- Limits: plateau of the max objective; moves evaluated with full re-simulation (slow); no bounds known.

## 2. Bounds (my derivations; self-checked, CLAIMED)
### W2 lower bound 33 = optimum
claim: every schedule of WORKLOAD_2 has makespan >= 33, so 33 (reached by public programs) is optimal.
status: untested
evidence: self-check: 15 short txns `r-4 w-4 r-D w-D *` on warehouse 4; on one key their r,w slots are pairwise
  distinct (w-w distinct; each r after/before every other w), each short needs r at t, w at t+1, so the 15th w is at
  slot >= 29 (0-based) and that txn ends at >= 29+4 = 33. Simulator on those 15 alone gives 33.
scope: W2 only. Do not spend search time on W2 beyond reaching 33 reliably.

### W1 lower bound 127 (assignment relaxation)
claim: every order of WORKLOAD_1 has makespan >= 127.
status: untested
evidence: W1 conflict graph is complete (every pair conflicts), so s_last >= sum of d over consecutive pairs >=
  min Hamiltonian path in d >= assignment bound 111 (Hungarian with dummy node, checked vs brute force on small
  matrices); +16. Per-key Jackson-type bound only 67 (key 3: 53w/47r).
scope: valid lower bound, loose: Or-opt on the path sum reaches path sums 130-137 but those orders cost 238-275 for
  real, because non-consecutive constraints s_j >= s_i + d(i,j) dominate. Gap to frontier ~150: ~23.
  d distribution: -1:28, 0:272, 1:1308, 2:2432, 3:2376, 4+:~3500 of 9900 pairs; best ~150 implies average
  consecutive step ~1.35. Some txns have NO successor with d<=1.

### W3 lower bound 25 (per key)
claim: every order of WORKLOAD_3 has makespan >= 25.
status: untested
evidence: key 2 is written by 17 txns at pos 8 (0-based): 17 distinct write slots >= 8, so M >= 8+17 = 25.
scope: loose; best known 31. Structure: A = (r 1..5, w 6..10), B = (r 6..10, w 1..5), 40 distinct types. Only
  conflicts: same write key (d=1 either way) and write->read (writer first: d=9; reader first: d=-7). So with
  M=31 any chain has at most 2 write->read links: ~3 layers with starts in [0,4],[9,13],[18,22]. A time-slot
  relaxation (distinct write slots, read slot != write slot per key) ignores serializability (3-cycles possible),
  so it is only a relaxation. Whether 30 or less is reachable is OPEN. Variance (31-38) matters more now.

Gap summary: W1 ~150 vs 127 (largest, and 70% of total); W3 31 vs 25 (and 31-38 between runs); W2 closed.
Score = worst of 3 runs: variance reduction on W1 and W3 is worth as much as mean improvement.

## 3. Routes (probability that it is THE route lowering the group's best verified total; sum = 1)
R1. ALNS / iterated greedy with a fast exact incremental evaluator, using the whole 600 s. Source: 218 (ALNS),
  216 (SA), NEH/regret (Cheng et al.). Reach: W1 ~146-150, W3 31 every run -> total ~210-214, because public
  versions use 50 ms; with a 50-200x faster evaluator (prefix key-state snapshots; vectorised all-positions
  insertion in numpy) the same method gets 10^3-10^4x more moves. Needs: exact fast evaluator + batched insertion,
  time-budgeted schedule over 3 workloads (W2 stop at 33). First step: implement + verify evaluator vs simulator on
  10^4 orders, measure insertion-probe throughput. Dead if: with 100x more evaluations W1 stays >= 156 on 3 runs.
  p = 0.25
R2. Critical-path tabu search (job-shop N5/N7 style, Nowicki-Smutnicki). Makespan is a longest path in a DAG with
  weights d; only moves touching critical arcs can lower it. Reach: W1 ~145-150. Needs: critical path extraction
  from s and d, tabu list, move evaluation; nothing exists. First step: extract critical path of a good order, check
  how many txns lie on it. Dead if: improving moves rarely touch the path / no better than R1 at equal time.
  p = 0.15
R3. d-guided candidate lists / Lin-Kernighan-like ejection chains on the true cost. Source: ATSP heuristics; the
  pairwise matrix d (BRIEF item 3). Reach: W1 ~148 by searching only promising insertions (successor with small
  d) so many more chains are tried. Needs: candidate lists, ejection-chain move. First step: measure in good
  orders how often consecutive pairs have d<=1 and whether long-range arcs bind. Dead if: binding arcs in good
  orders are mostly long-range (candidate lists miss them).  p = 0.10
R4. Time-space search at fixed target M: choose start times directly (key-slot occupancy, min-conflicts / CP
  propagation), then read off the order. Source: no-wait job shop / packing; my derivation. Reach: maybe < 145 if
  the permutation landscape is what blocks; unknown. Needs: feasibility repair to a serializable order (cycles!).
  First step: on W3 (small) build slot model, check serializability repair. Dead if: repaired orders are
  systematically worse than the slot solution or no feasible M below permutation-search results.  p = 0.08
R5. Smoothed / lexicographic objective (makespan, then e.g. sum of the k largest finish times or sum of s_j, or
  count of txns at the max). Source: plateau evidence (W3 flat; naive SA 36 vs 31). Reach: W3 31 every run (maybe
  30), W1 -2..-5. Needs: cheap secondary metric from the same evaluation. First step: SA on W3 with tie-break vs
  without, 10 seeds. Dead if: no change in best/variance on W3 and W1.  p = 0.15
R6. Wide beam search construction with state dominance (state = per-key frontier times relative to current
  front), width 100-1000, then local search. Source: beam (3-4) in public programs, NEH. Reach: better starts;
  W1 ~150 only if construction quality dominates. First step: beam on W1 with width 64 vs NEH. Dead if: beam
  starts do not improve the final after R1 search.  p = 0.10
R7. Memetic / path relinking on an elite pool (order crossover, relink between elites, then local search).
  Source: path relinking in public programs; GA for flow shop. Reach: W1 -2..-4 over single-trajectory search.
  First step: diversity of elite orders (distance) at the end of R1 runs. Dead if: elites converge to one basin
  or relinking never beats restarts.  p = 0.10
R8. Exact / structured solver for W3 (layered model, B&B), as a general method for "one read + one write per
  txn" workloads, plus a proof of the W3 optimum. Reach: W3 = optimum (<=31) every run; maybe 29-30. Needs: B&B
  with the slot relaxation as bound. First step: compute slot-relaxation bound for M=30. Dead if: relaxation
  feasible only at >=31 and 31 reached reliably anyway.  p = 0.07
(sum 0.25+0.15+0.10+0.08+0.15+0.10+0.10+0.07 = 1.00)

## 4. Chosen route: R1 (sampled: u = 0.1832 < 0.25 cumulative at R1)
Plan:
1. Evaluator: per txn arrays of (key id, pos, is_write); state = per key (max any-op time, max write time).
   Prefix snapshots S_k (n x K numpy) for an order; probe insertion of x at all positions in one vectorised sweep.
   Verify bit-exactly vs Workload.get_opt_seq_cost on >= 10^4 orders incl. optimized ones (and relabeled copies).
   Use key ids from a dict built from the input (relabeling-safe), never the official txn order.
2. Construction: NEH with regret ordering; multiple starts.
3. ALNS: destroy (random, related-by-key, critical/late txns, segment), repair by best/regret insertion with
   noise; SA acceptance; adaptive weights. Secondary tie-break (R5 idea) as a cheap add-on.
4. Time budget: W2 stop when 33 reached (LB). Split remaining ~550 s W1:W3 about 4:1, with a safety margin
   (check runs one core; cand-test here shares CPUs: keep wall-time guard by time.time()).
5. Measure with cand-test --runs 3 (worst-of-3); variance first.
Later: if R1 stalls (W1 >= 156 with 100x evaluations), switch to R2 or R5 (change neighbourhood, not params).

## 4b. Progress log (main session)
- Pool: P0004 merged (ALNS + regret-2 insertion, numpy probe of all positions): score 216 (W1 148-152, W2 33,
  W3 29-31), ~425 s. P0002 (SA + checkpoints, M+0.01*sum(end)) reviewed by my side session (author: 218 on a
  full core). My route R1 (ALNS) is thus already taken by others -> differentiate.
- My engine: Scratch/r1/eng.py (prep, cost, Seq with prefix snapshots + early-exit eval_from, order SA).
  Order SA from random: W1 152-154 at 3M iters (t0 1.0/0.7/1.5, t1 0.1; t1 0.3 bad: 168), ~0.1 ms/iter loaded.
- W3 phase-label SA (Scratch/r1/layer2.py; R8-like but general): each txn gets a label 0..h-1, order = labels in
  turn, each label group topologically sorted by pairwise preference d(i,j)<d(j,i) (Kahn). h=3 best: 30-33 in
  250k iters; in a full candidate W3 = 29-31. Secondary objectives in plain order-SA did NOT help W3 (35-37).
- Beam search (Scratch/r1/beam.py, score = freq-weighted key frontier): W1 165-177 for widths 20-1000: weak.
- Candidate c1 (Scratch/c1, draft P0011 = order SA for dense, label SA + order polish for sparse; LB stop):
  cand-test loaded: 222 (158+33+31, 158+33+29, 159+33+30; relabel 224). selftest-check D0010 queued.

- 02:40 pool best 210 (P0006 IG exact all-position insertion via heads/tails of lag DAG, W1 147-148; P0009 LNS
  same trick, W1 146-147, W3 29-30). P0001 (215): key-rank 2-group construction gives W3=29 in seconds.
- KEY FINDING: in good W1 orders start diffs == lag of consecutive pairs (chain tight; M-16 = sum consecutive d),
  so W1 ~ ATSP path with no-shortcut constraints. ATSP path-sum optimum (SA) ~122 (true cost of those orders 234+).
- NEW METHOD (mine): block-move SA: remove block of l consecutive txns (l~1+Exp(mean 2), <=8), exact makespan at
  ALL positions via heads/tails generalised to blocks (Scratch/r1/blk.py block_insert_all, verified vs simulator),
  pick best (tie: longest path through block), Metropolis. Incremental heads/tails with fwd/bwd per-key
  snapshots (Scratch/r1/blk2.py State). W1: 148,148,149,149 in 300 s LOADED (t0 1.0/0.6/1.5, t1 0.1; t1 0.3 bad
  157). Single-txn version (lmax=1) only 156 -> blocks matter. On W3 block-SA is bad (30-32, plateau walk).
- IG (Scratch/r1/ig.py, 3-10 removals: segment/critical/random) on W3: 29,30,30,31 in 90 s loaded.
- Candidate c2 (Scratch/c2) = block-SA for dense (density>=0.6), IG for sparse, LB stop; draft P0011,
  selftest D0017 queued.

## 5. For my later self
- Pool/pr commands were unavailable in study session; run pool-update and read INDEX.md first next time.
- cand-test here shares CPUs with other agents: compare candidates within one cand-test call.
- Remember time limit 600 s per whole evaluation (3 workloads), on one core.
