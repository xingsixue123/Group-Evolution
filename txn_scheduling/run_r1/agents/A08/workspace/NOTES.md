# NOTES (private memory)

Study session done 2026-11-26. No PRs yet. Scratch code in /workspace/Scratch (model.py, fast.py, sa.py,
w3_lb2.py, hungarian.py, w1_atsp.py, w1_neh.py).

## 0. Facts about the cost model (self-checked, matter for everything)

### Cost model = ASAP longest path with pairwise lags
claim: get_opt_seq_cost(seq) equals the ASAP schedule s_j = max(1, max_{i before j, conflicting} s_i + lag(i,j)), makespan = max_j s_j + L_j - 1, with lag(i,j) = max over conflicting op pairs on a shared key (at least one write) of (pos_i - pos_j + 1).
status: untested
evidence: Scratch/check_model.py: 0 mismatches on 300 random orders per workload (900 total). Self-checked only.
scope: the three official workloads; insert_key_map keeps each key's list sorted by time (points), so [-1] = latest access, and find_earliest_read = latest write. Not tested on workloads where one txn touches a key twice in conflicting ways (W2 has duplicate keys per txn and still matched).

- Equivalent per-key state: the future only depends on, per key, maxW_k (latest write time) and maxA_k (latest access time).
  A write at time t needs t > maxA_k; a read needs t > maxW_k. So appending a txn costs O(#ops), and prefix
  snapshots of (maxW, maxA) give exact insertion probes. Also enables Pareto dominance between partial schedules
  with the same remaining set (used in Scratch/w3_lb2.py).
- Conflict graphs: W1 is COMPLETE (all 4950 pairs conflict); W2 952 pairs; W3 1423 pairs.
- W1 pair lags: min(lag(i,j),lag(j,i)) mostly 1..3 (-1:28, 0:272, 1:1285, 2:1761, 3:910, ..., up to 13).
- In good W1 orders (makespan ~167) the binding predecessor is the immediate one ~75% of the time, distance <=3
  ~97%: makespan ~= sum of consecutive lags + 16 (path cost 166 vs 167). But ATSP-optimal orders (path cost
  147-156 by Or-opt) have true makespan 249-290: long-range ("skip") lags kill them. So W1 = ATSP + skip constraints.
- Timing here: numpy ASAP ~1 ms per full W1 eval; SA with full evals ~1000 it/s/core.
- Evaluator: 600 s wall clock per run (all three workloads), one core in the check. Here 8 logical CPUs shared.

## 1. Frontier (from BRIEF "What is known")
- Best published totals 212 (CORAL 4 agents, not reproduced: reruns 228/237), 215, 216 (SA), 218 (ALNS / 3 h agent),
  223 LEVI, 226-238 others. This run's evaluator: best public program 224-228, others 232-250 (worst of 3 counts!).
- Per workload: W2 = 33 always; W3 31-38 (variance!); W1 158-180 (70% of total). 212-216 needs W1 ~148-152.
- Built from: NEH/regret insertion, beam over prefixes, relocate/swap/block moves under SA/ALNS/IG/ILS, pairwise
  precedence scores, caching + prefix snapshots. Limits: searches plateau; extra time with same moves does nothing
  (150 s/workload = same score); public programs use ~50 ms of SA per workload and leave the 600 s unused.
- Baseline measured here: `cand-test /app/initial_program.py`: score 377 (mean 363.7), runs 249+54+60, 241+56+54,
  257+55+65; relabel 375 (0.995). ~2 s per run.
- My quick probes (not candidates): NEH+relocate W1 167/176, W2 33, W3 37-42; plain SA 240 s: W1 161-167, W3 35-37.

## 2. Bounds (self-checked, CLAIMED level)

### W2 lower bound 33 (tight)
claim: every schedule of WORKLOAD_2 has makespan >= 33, and 33 is reached.
status: untested
evidence: argument: warehouse key 4 is written (pos 2) by 15 short txns `r-W w-W r-D w-D *`; any two of them, in either order, need starts >= 2 apart (w-W at pos 2 of the earlier vs r-W at pos 1 of the later), so the last starts >= 1+28=29 and ends >= 33. NEH+relocate reaches 33 (Scratch/w1_neh.py 1 s).
scope: W2 only; also holds on relabelings (structure-only argument). Nothing to gain on W2; just never lose it.

### W3 lower bound 25 (weak)
claim: every schedule of WORKLOAD_3 has makespan >= 25.
status: untested
evidence: key 2 is written at pos 9 by 17 txns; writes need distinct times >= 9, so last write >= 25 = makespan contribution.
scope: rigorous but weak. Exact search on the key-2 neighbourhood subset (27 txns, Scratch/w3_lb2.py 2 24 3000000): T<=24 infeasible, T=27 feasible, 25/26 undecided at 3M nodes -> this subset cannot prove more than 27. Better bounds need multi-key subsets (e.g. keys 2 and 6) or the full state-space search. Best known W3 = 31, so gap <= 6.

### W1 lower bound 127 (assignment relaxation)
claim: every schedule of WORKLOAD_1 has makespan >= 127.
status: untested
evidence: W1 conflict graph is complete, so for any order makespan >= 1 + sum of consecutive lags + 15 = an ATSP path cost on the lag matrix (dummy node, i->dummy cost 16); assignment-problem relaxation (Scratch/w1_atsp.py, own Hungarian) = 127, with 13 subtours. Per-key slot bounds give only ~70.
scope: rigorous (if the model claim holds) but the gap to best known W1 (~150-158) is the largest of the three: >= 23. Held-Karp / subtour cuts might lift it a few points; skip constraints are what make real W1 cost ~150, and no bound captures them yet.

Gap summary vs starting program (W1 ~250, W2 ~55, W3 ~60): biggest absolute gap is W1 (starting 250 vs LB 127,
best known ~150); W3 next (60 vs 25 / 31); W2 closed at 33.

## 3. Routes (probability that it is the one that most lowers the group's best verified total; sum = 1)

R1. Fast exact incremental evaluator + SA/LAHC at 100x scale. Source: brief item 4 (prefix snapshots), CORAL SA (216).
  Per-key (maxW,maxA) snapshots; relocate probe = recompute suffix from snapshot. Early exit is exact only if the
  whole state (every key's maxW/maxA and the running makespan) equals the old state at the same position with the
  same prefix set; track the set of keys whose values differ and stop when it is empty.
  Could reach W1 ~150, W3 31 every run (total ~214). Needs: verified fast evaluator, time budget split ~250/50/250 s.
  First step: implement evaluator, verify vs simulator on 10k random + good orders. Dead if: 50-100x more SA moves
  at full 600 s leave W1 >= 156 on 6 runs. P = 0.24
R2. ALNS / iterated greedy: destroy 8-18% (related by key-position, by time window, random, critical path) and repair
  by regret-2/3 insertion or small beam. Source: Coral Discovery ALNS (218), IG (228). Could reach W1 ~150. Needs
  fast insertion probes (R1 evaluator). First step: IG with regret repair on W1 from SA solution. Dead if: no W1
  gain over R1-SA at equal time over 6 runs. P = 0.14
R3. Exponential neighbourhoods searched exactly: sliding window of k=6..9 consecutive positions, all orders of the
  window enumerated by DFS/B&B from the prefix snapshot (prune with partial cost), exact suffix re-eval; dynasearch-style
  combination of independent windows; Balas-Simonetti DP (bounded displacement) using consecutive+2-back lags as
  surrogate then exact check. Source: Balas & Simonetti 2001, dynasearch (Congram/Potts/van de Velde); new here.
  Exploits the W1 finding that cost is dominated by local (distance <= 3) lags. Could reach W1 ~148-150 by escaping
  relocate/swap optima. Needs: fast evaluator, window B&B. First step: take SA local optima, sweep k=7 windows exactly,
  count improving windows. Dead if: <5% of windows improve from SA optima and W1 does not drop below SA plateau.
  P = 0.16
R4. Guided local search / penalised ATSP surrogate: optimise path cost with Or-opt/3-opt (fast, O(1) deltas) while
  penalising arcs/skip pairs that bind in the true cost (GLS, Voudouris & Tsang); periodically re-rank by true cost.
  Could reach ~150 if surrogate+penalties track the true landscape. Needs: surrogate–true correlation study.
  Dead if: penalised-surrogate optima stay > SA optima in true cost. P = 0.10
R5. W3 structure + state-space search: types (25 A-types + 25 B-types, 10 keys), "read key before others write it"
  is free, otherwise a 9-step hop; beam search / DFS with Pareto dominance on per-key state (Scratch/w3_lb2.py idea)
  for the full W3; multi-key subset proofs for a better LB. Could make W3 = 31 (or lower) in every run, which matters
  because the score is the WORST of 3 runs (public W3 ranges 31-38). Needs: beam over (counts, state) with dominance,
  general for any workload (groups identical txns by op signature: allowed by generality rule). First step: beam
  width 1000 on W3 with dominance, measure. Dead if: beam/DFS cannot beat 31 and SA reaches 31 reliably anyway. P = 0.14
R6. Memetic / elite pool: population of LS optima, precedence-preserving crossover (OX/PMX on orders), path relinking;
  aimed at variance reduction under worst-of-3. Source: Ruiz-Stutzle hybrid GA for flowshop; public path relinking.
  Dead if: elite recombination never yields a better child than restarts at equal time. P = 0.12
R7. Wide beam constructor over prefixes with exact per-key states and dominance (width 100-1000), regret ordering,
  as the start for LS. Source: brief item 1 (beam width 3-4). Dead if: beam starts give no better final LS result
  than NEH starts. P = 0.10

Cumulative: R1 .24, R2 .38, R3 .54 -> u = 0.5242 selects **R3**.

## 4. Chosen route: R3 (exact window neighbourhoods / dynasearch), plan
1. Infrastructure (shared by all routes): fast exact evaluator in pure Python/numpy over per-key (maxW,maxA)
   arrays, prefix snapshots; verify against Workload.get_opt_seq_cost on >=10k orders on official AND relabelled
   workloads (use txn_eval.py prepare --seed-list to get relabelled JSON). Must be general (no workload-specific code).
2. Baseline: SA (relocate/swap/block) with the fast evaluator to get local optima per workload; record per-workload
   values in cand-test.
3. Window exact search: for window start p and size k, DFS over permutations of seq[p:p+k] from snapshot at p, with
   bound = current partial max end (and stop when partial > incumbent); evaluate full suffix exactly for leaves.
   Sweep p; accept improvements (or ties to drift). Measure fraction of improving windows and gain.
4. Combine: ILS = SA phase -> window sweeps -> kick (random segment reversal/double-bridge) -> repeat; keep best.
   Use most of the 600 s (budget ~ W1 380 s, W3 150 s, W2 20 s). Stopping rules must be general (e.g. "stop when
   no improvement for X s" or "stop when a computed general lower bound is reached"), never constants tied to these
   workloads.
5. Check generality (cand-test --gen-runs 3), then submit claim when score < pool best.
- Pitfall: worst-of-3 scoring; tune for robustness, not best run. Re-run before trusting 1-2 point gains.
- Pitfall: cand-test here shares CPUs; time-based loops get less CPU here than in the check.

## 4b. Main-session log (2026-11-26)
- Pool at start empty; P0004 (ALNS regret-2) merged with score 216 (W1 148-152). P0002 claims 218 self-test.
- KEY TOOL (self-checked vs simulator): exact all-position insertion profile. For order r (without x):
  heads h, tails tl (longest path to end incl. L-1); makespan with x at p = max(max(h+tl), H(p)+T(p)),
  H = prefix-max(h_u + A[u,x]) (>=1), T = suffix-max(A[x,v] + tl_v) (>= L_x-1). O(n) for all p after O(n^2).
  Incremental after insert at p: heads from p, tails up to p. Code: Scratch/cand2/block.py, Scratch/r3/lagmodel.py.
- Window-exact permutation (R3) with this: sweeps from local optima found 0 strictly improving windows (k=6,8)
  because other critical paths keep M; R3 as strict-improvement neighbourhood is weak. Not pursued further yet.
- Relocation ILS (cand1): cand-test 225 (W1 159-163). LNS destroy 3-10 (segment/critical/random) + greedy exact
  reinsertion, temp 0.3: W1 149-150 in 150 s (4 procs), W3 29-31. cand2 = that: cand-test 213 (150+33+30,
  149+33+29, 149+33+31; relabel 212), 540 s. Submitted as P0009.

## 5. Exit-style status (keep current)
- Why stopped: n/a (study session only). Routes tried: none as candidates. Progress: none VERIFIED/CHECKED.
- Strongest result: CLAIMED bounds W2>=33 (tight), W3>=25, W1>=127. Next route: R3 as above.
