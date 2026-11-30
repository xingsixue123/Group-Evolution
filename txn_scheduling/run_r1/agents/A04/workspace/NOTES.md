# NOTES (private memory)

Study session done 2026-11-26. No PRs yet. End time of the run: see /workspace/CLAUDE.md (absent during study).

## 0. Key facts I derived (self-checked, not VERIFIED)

- **Cost model = longest path.** `get_opt_seq_cost(seq)` equals: S_j = max(1, max over earlier i in seq that
  conflict with j of S_i + d_ij), makespan = max_j (S_j + L_j - 1), with d_ij = max over conflicting op pairs
  (i op at pos p, j op at pos q, same key, at least one write) of p - q + 1. Equivalently per key keep
  lastA (latest access time) and lastW (latest write time): a write needs time > lastA, a read time > lastW.
  insert_key_map keeps each key's list time-sorted, so its quirks collapse to this. Checked on 900 random orders and
  prefixes against the official simulator (Scratch/fastsim.py = D-matrix version, Scratch/fast2.py = per-key version,
  about 0.12 ms per W1 evaluation, about 1/5 of the official simulator's time).
- Hence a schedule = an acyclic orientation of the conflict graph (job-shop-like disjunctive graph, arcs with time
  lags, some negative). Only the orientation matters; any topological order of the same orientation costs the same.
- The evaluator's 600 s covers ALL THREE workloads in one process (get_random_costs runs them in sequence).
- Container CPU is shared (4 physical cores across agents): times measured here are slower than in the check.

## 1. Frontier (from BRIEF "What is known")
- Best published totals: 212 (CORAL 4 agents, not reproduced, grader did not check coverage), 215, 216 (SA from eval 2),
  218 (ALNS, remove 8-18 % plus regret repair), 223 LEVI, 226-238 other systems. Best public program in this evaluator:
  224-228 (worst of 3 matters here).
- Per workload in public programs: W2 = 33 always; W3 31-38 (high variance!); W1 158-180 (about 70 % of the total).
- Known limits: public programs use about 50 ms per workload (SA with a fixed schedule), and plateau. Searches from
  random orders plateau; construction (NEH / regret / beam) plus relocate-moves is the family used.

## 2. Bounds vs starting program (starting program: W1 251-269, W2 53-55, W3 53-63; total about 357-379)
- **W2: LB 33 = optimum.** The short txns `r-W w-W r-D w-D *` on the same warehouse have d = 2 in both directions
  (write W at pos 2 vs read W at pos 1), so 15 shorts on warehouse key 4 have starts spaced >= 2: last start >= 29,
  end >= 33. Public programs reach 33, so W2 is at its bound. Nothing to gain; just keep reaching 33 every run.
- **W3: LB 25** (key 2 has 17 writes, all at pos 9: 17 distinct write times >= 9). Longest txn 9. Public 31-38.
  **My two-layer construction reaches 29** (official simulator, self-checked, Scratch/w3layer.py): rank the 10 keys;
  layer 0 = txns whose read key ranks below their write key, ordered by decreasing read-key rank (so every reader of a key
  comes before its writers: no +9 hop inside a layer); layer 1 = the rest (also acyclic), appended; hill-climb the
  key ranking by swaps, with restarts. 200 restarts x 400 swaps take a few seconds. SA polish from 29 found nothing lower.
  Gap to LB is 4; unknown whether 26-28 is possible (more layers? interleaving the layers?).
  W3 pair lags: same write key +1; writer before reader of a key +9; reader before writer -7.
- **W1:** longest txn 16; per-key slot bound (writes in distinct slots, windows [p, M-16+p], plus one read slot) = 67;
  clique + Hamiltonian-path bound (pairs with min(d_ij, d_ji) >= 1 need |S_i - S_j| >= that min; greedy clique of
  68 txns; path >= sum of the smallest out-edges) = 86 (Scratch/w1bound.py). Achieved: plain SA 60 s 157-158,
  **240 s 152-154** (shared CPU, insertion moves, geometric temperature 2 -> 0.02 over the time budget). The
  bound-vs-achieved gap is largest here (86 vs about 150), but the bound is weak; the real headroom is unknown.
  The largest gap vs the starting program is also W1 (about 100).
- Rough target: 33 + 29 + W1 at 150 = 212; every W1 point counts; score = WORST of 3 runs, so robustness matters.

## 3. Routes (probability = this route is the one most likely to lower the group's best verified total)
1. **Long SA / LAHC with fast incremental evaluator, full time budget** (CORAL 216 SA; my measurement: time does help
   when the temperature schedule is scaled to the budget). Reach: W1 about 150-153. Needs: prefix-snapshot incremental
   evaluation and time management across the three workloads. First step: SA with 450 s for W1, time-scaled schedule,
   2-3 restarts or reheats. Dead if: 450 s with a whole core does not beat 152 in the worst of 3. **p = 0.24**
2. **Critical-path tabu search on the disjunctive graph** (Nowicki-Smutnicki TSAB / i-TSAB from job shop; the cost
   model is a longest path). Moves only reverse arcs of the critical chain (move a critical txn before or after its
   critical predecessor/successor, with variants that also carry its blockers), best non-tabu move each iteration,
   aspiration, tie-break on the number of critical end txns or the second-longest chain, back-jump to elite solutions.
   Reach: W1 maybe 145-150, if critical moves are far more targeted than random inserts. Needs: argmax-predecessor
   tracking, move generation, fast evaluation of about 50 moves per iteration. First step: compute the critical
   chain of a 152-solution and test how many single critical-arc reversals improve or tie. Dead if: at equal time it does
   not beat random-insert SA (worst of 3), or the critical chains are so tied that the moves do not change the
   makespan. **p = 0.14**
3. **ALNS / ruin and recreate** (Coral Discovery 218): related removal (shared hot keys, close in start time), 8-18 %,
   regret-k reinsertion with all insertion positions evaluated using prefix snapshots; SA acceptance. Reach: W1
   about 150-154. Needs: fast best-insertion (O(n) positions x suffix recompute). Dead if: it plateaus above the SA
   of route 1 at equal time. **p = 0.10**
4. **Structured W3 (and any small-key workload) construction plus a bound** (my layer construction, section 2).
   Reach: W3 29 every run (public 31-38), maybe 27-28 with more layers or interleaving; a proved LB would show when to stop.
   Needs: a general formulation (apply the key-rank layering to any workload as one of several constructions,
   keep the best by true cost), a W3 lower bound (exact B&B over type sequences?). First step: put it into a candidate
   alongside SA; then try 3 layers and SA over key ranks plus within-layer order. Dead if: W3 = 29 is shown optimal
   (then only robustness matters) or generic search reaches 29 every run anyway. **p = 0.18**
5. **Time-domain packing construction** (GRASP / beam over time: place txns into a time x key grid at the earliest
   feasible slot, then topologically sort the orientation). Reach: good starts (W1 about 155-160?), not a final
   method. Needs: cycle handling (time-feasible is not always order-feasible). Dead if: its starts are no better
   than NEH starts after the same local search. **p = 0.04**
6. **Memetic / hybrid genetic search** (HGS-style): a population of local optima, precedence-preserving or OX crossover,
   short SA/LS on each child, diversity management. Reach: W1 about 148-152 by recombining diverse 152-154 optima.
   Needs: a fast LS kernel (route 1) and a crossover that keeps the good arc orientations. Dead if: children after LS are
   no better than restarts of the same LS. **p = 0.13**
7. **Surrogate / decomposition**: optimise a smoothed objective (for example the sum of the top-k end times, or the
   number of txns on critical chains) or a reduced instance (hot keys 1-10 only) to escape plateaus, then refine on
   the true cost. Reach: unclear, +1-3 over route 1. My quick test of a sum-of-squared-ends tie-break did NOT help
   (W1 162 vs 157-158 at 60 s, W3 35-37). Dead if: two different surrogates both fail to beat route 1. **p = 0.07**
8. **Exact window re-optimisation**: B&B or exhaustive search over windows of 7-9 consecutive txns of the order
   (and of the tail), run inside the search on elite solutions. Reach: +1-2 on top of another route.
   Needs: an exact solver for a window with fixed outside context. Dead if: windows on 152-solutions never improve.
   **p = 0.10**
(sum = 1.00)

## 4. Chosen route (sampled, u = 0.2918): cumulative 0.24 (R1), 0.38 (R2) -> **Route 2: critical-path tabu search**

Plan:
1. Build the first candidate as a ladder (also needed as the baseline for comparing R2):
   W2 any search (stop at 33, its bound), W3 layer construction (29) + SA polish, W1 time-scaled SA
   using most of the budget (keep the total < about 520 s with a margin; the check gives a whole core).
   Use a fast per-key evaluator inside the EVOLVE block (re-derive it from the Workload object; never touch the simulator).
   Check with cand-test (--runs 3 --gen-runs 2); submit if it beats the pool's best.
2. R2 proper: critical chain extraction (argmax predecessor), measure chain length and tie structure on good solutions;
   implement TSAB-like moves + tabu + aspiration; compare at equal time with route-1 SA in ONE cand-test call.
3. Hybrid: SA for the first part, then critical-path tabu as intensification on the elite solution(s).
- Generality: everything must work from the operations only (relabeling: keys renamed, txns shuffled). The layer
  construction uses only key equality; the general version must also handle txns with more ops (use read-set/write-set
  ranks or skip when not applicable and keep the best of several constructions by true cost).
- Remember: worst of 3 runs counts; re-run before trusting a 1-2 gain; compare candidates in one cand-test call.

## Claims

### W2 lower bound 33
claim: every order of WORKLOAD_2 has makespan >= 33 (15 short txns on warehouse key 4 with pairwise start gap >= 2).
status: untested
evidence: own derivation from the cost model (section 2); public programs reach 33.
scope: W2 only; it shows that W2 cannot be improved below 33; says nothing about W1/W3.

### W3 two-layer construction reaches 29
claim: the key-rank two-layer construction plus swap hill-climbing on the ranks gives W3 makespan 29 (official simulator).
status: untested
evidence: Scratch/w3layer.py, own run (official get_opt_seq_cost = 29, permutation checked).
scope: one run on the official labels; not yet in a candidate; not tested on relabelings; does not establish 29 optimal (LB 25).

### Long SA helps on W1
claim: insertion-move SA with a geometric temperature scaled to the time budget reaches W1 152-154 in 240 s (157-158 in 60 s).
status: untested
evidence: Scratch/w1_long.txt, Scratch/fast2.py (2 seeds each, shared CPU).
scope: contradicts "more time does not help" only for a time-scaled schedule; 2 seeds only.

## 5. First measurement on the chosen route (study session; self-checked)
- On a W1 solution of 161 (SA, 40 s; Scratch/critpath.py), only 1 txn ends at the makespan, but there are about
  5.8e9 critical chains, 95 of 100 txns lie on some critical chain, and the longest chain has 94 txns with lags mostly 0-4.
  So W1 behaves like a near-sequential ATSP-like chain: makespan = 16 + the sum of lags along a chain that covers almost all txns.
- Consequence for R2: reversing ONE critical arc almost never lowers the makespan (other tied chains remain).
  Pure TSAB moves are not enough; R2 needs a secondary objective that counts or weights the critical chains
  (for example lexicographic (makespan, log #critical chains, or the number of txns with zero slack)) computed by the same DP,
  and moves aimed at the txns with zero slack. Test this first, against plain SA at equal time.
  This is not a refutation of R2; it narrows it. If (makespan, chain-count) tabu does not beat SA at equal time, fall back
  to R1+R4 ladder and the next sampled route.
- Idea noted for later: an ATSP view (lags d_ij between consecutive-ish txns), e.g. Or-opt and 3-opt-style segment moves
  (moving blocks of 2-5 txns, reversing short segments) may suit this chain structure better than single inserts.
