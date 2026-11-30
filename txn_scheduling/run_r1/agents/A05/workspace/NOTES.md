# NOTES (private memory)

Session 1 = study session (no pool/pr). Scratch code: /workspace/Scratch/ (model.py, fast.py, ls_probe.py,
w1bound.py, keybound.py, stats.py, w3probe.py, atsp_probe.py). Baseline report: Scratch/baseline.txt.

## 0. Key facts about the cost model (self-checked, not reviewed)

- **Exact reformulation.** For an order π, start times S_j = max(1, max_{i before j, i conflicts j} S_i + w_ij),
  makespan = max_j S_j + L_j - 1, where w_ij = max over op pairs (a in i, b in j, same key, at least one write) of
  pos_a - pos_b + 1 (can be negative). Non-conflicting pairs: no constraint. Only the orientation of conflict edges
  matters (= conflict-serializable schedule, each txn runs contiguously, one op per step).
  Checked on 900 random (partial) orders, 0 mismatches vs get_opt_seq_cost (Scratch/model.py). insert_key_map quirks are
  harmless here because every lock has start == end (sorted insertion).
- **Fast relocate scan.** Remove t → order R. Paths not through t do not depend on where t goes, so
  cost(insert t at p) = max(M(R), H_p + T_p), H_p = max(1, max_{m<p} S_R[m] + W[R_m,t]),
  T_p = max(L_t - 1, max_{m>=p} W[t,R_m] + Q_R[m]) (Q = longest tail incl. own length-1). Prefix/suffix maxima give
  all n+1 positions in O(n^2) total: 0.46 ms in numpy for n=100 (vs ~60 ms via the simulator). Self-checked exact
  (Scratch/fast.py, 0 mismatches on 3 workloads). Non-conflict encoded as W = -10^6.
- Prototype (random-order best-insertion construction + random relocate-to-best with ties accepted + segment-shuffle
  kick from best): W1 157 / 154 in 60 s (~125k moves), W3 33 / 33 in 30 s, W2 33 in <10 s. (Scratch/ls_probe.py)

## 1. Frontier (from BRIEF "What is known")

- Published totals: 212 (CORAL 4 agents, not reproduced: reruns 228/237, grader didn't check coverage), 215 (best single
  CORAL agent), 216 (SA from 2nd eval), 218 (CORAL 3h; Coral Discovery ALNS 218), 223 LEVI, 226-238 other evolvers,
  SeaEvo 196 unverified (broken grader). Starting program 340-390.
- Measured with this evaluator: best public program 224-228 (worst-of-3 style), others 232-250.
- Per workload (public): W2 = 33 always; W3 31-38; W1 158-180 (~70% of total). 212-216 needs W1 ≈ 148-152.
- Built from: NEH/regret insertion construction, beam (width 3-4), relocate/swap/block/reversal moves under SA /
  ALNS (destroy 8-18%, regret repair) / iterated greedy / ILS; pairwise precedence scores; prefix caching.
- Limits of known approaches: plateau — more time with same moves gave nothing (150 s/workload = same score); they
  evaluate moves with the full simulator (0.6 ms each on W1), so neighbourhoods were small; most of 600 s unused;
  random seeds → W3 varies 31-38 and W1 varies, and our score is the WORST of 3 runs (robustness matters).

## 2. Bounds (self-derived; CLAIMED, not reviewed)

| workload | trivial (longest txn) | per-key writers EDF | stronger bound | start prog (3 runs) | public best | my prototype |
|---|---|---|---|---|---|---|
| W1 | 16 | 66 (key 3) | **127** (assignment relaxation of chain bound) | 251-275 | 158-180 | 154-157 (60 s) |
| W2 | 21 | 24 | **33 = optimum** | 55-56 | 33 | 33 |
| W3 | 9 | 25 (key 2, 17 writers) | 25 (+ cycle argument, open) | 60-80 | 31-38 | 33 |

- W2 proof: warehouse key 4 has 15 short txns `r-W w-W r-D w-D *`; any two of them have w = 2 in both orders
  (w at 2 vs r at 1), so they form a clique and the last starts at ≥ 1 + 14·2 = 29, ends ≥ 33. 33 is reached ⇒ optimal.
- W1: conflict graph is COMPLETE (0 non-conflicting pairs of 4950), so for any order makespan ≥ 16 + Σ consecutive w
  (an ATSP path). Assignment relaxation (Hungarian, dummy node) gives 127. The chain optimum is ≤ ~147 (Or-opt found
  chain 147-151) — but optimizing only the chain gives REAL makespan 255-290: long-range (skip) edges dominate, so
  ATSP surrogates alone mislead. w distribution on W1: mostly 1-5, but a heavy tail 9-16 (~1300 pairs).
- W3: kinds A (r low 1..5, w high 6..10) and B (reverse), 50 each, 40 distinct types. For i before j: y_i==x_j (WR) ⇒
  +9 (full serialization), x_i==y_j (RW) ⇒ -7 (free), y_i==y_j ⇒ +1. Every directed cycle of the key graph forces at
  least one +9 edge; types (x→y),(y→x) must not overlap at all. Makespan ≈ 9·(#WR levels) + WW shift chains.
- **Gap largest**: W1 (best known ~150-158 vs bound 127; ~25-30 slack, unknown how much is real). W3: 31 vs 25 (≤6).
  W2: none.
- Bound improvements possible: Held-Karp/Lagrangian 1-arborescence on the chain (still ≤ chain opt ~147), 2-window
  relaxations, exact solve of W3 (small type structure).

## 3. Routes (probability that it is the route most likely to lower the group's best verified total)

R1. **SA on the fast exact engine** — idea: SA over relocate (exact all-position scan, Metropolis over positions),
  swap, block moves; ~100x more moves than the 216 SA. Source: CORAL SA (216) + our O(n²) scan. Could reach W1 ~148-152,
  W3 31-32 ⇒ total ~212-217. Needs: engine in the EVOLVE block, temperature schedule, time budgeting. First step: port
  fast.py into a candidate, SA on W1 for 300 s vs prototype. Dead if: W1 not better than 152 worst-of-3 after tuning
  the schedule twice. **p = 0.25**
R2. **ALNS / iterated greedy destroy-repair** — remove 8-18% (random, related-by-key, critical-path, contiguous block),
  repair by regret-2/3 insertion with the exact scan (regret now cheap), SA/record-to-record acceptance, adaptive
  operator weights. Source: Coral Discovery ALNS (218), Ruiz-Stützle IG. Reach W1 ~147-151. Needs: repair with
  regret on fast scans. First step: IG with block-destroy + greedy repair vs R1 at equal time. Dead if: equal-time W1
  mean not below the relocate-SA. **p = 0.20**
R3. **Critical-path neighbourhoods + plateau-breaking secondary objective** — the makespan landscape is flat (ties
  everywhere); use a lexicographic objective (M, #critical txns / Σ exp(β(S+Q−M)) / sorted top ends) so moves that
  shrink the critical set are accepted; restrict/focus moves on txns on critical paths (S+Q = M), job-shop-style
  (N5/N7, tabu as in Nowicki-Smutnicki). Source: disjunctive-graph job-shop tabu search; our exact S/Q. Reach W1
  ~146-150 (escapes plateaus that stopped the public programs). Needs: cheap secondary evaluation for tied positions,
  critical-path extraction, tabu list. First step: add (M, #critical) tie-break to the prototype and compare at equal
  time over 4 seeds. Dead if: 3 secondary-objective variants give no W1 mean gain ≥1 vs plain relocate at equal time.
  **p = 0.17**
R4. **W3 structural/exact** — level (wave) decomposition: assign txns to WR levels with acyclic key graph per level,
  order within level readers-before-writers, minimize WW chains; or B&B/CP on start times to find (and prove) the
  optimum, reproducibly each run. Source: our key-graph analysis. Gain 0-6 on W3 and removes W3 variance (worst-of-3).
  Needs: exact model; dead if exhaustive search shows 31 is optimal and SA already hits 31 every run. **p = 0.10**
R5. **Population / path relinking / memetic** — elite set from several short SA runs, precedence-preserving crossover
  (OX / PPX) or path relinking, then SA polish. Source: public programs' path relinking; memetic flowshop. Reach W1
  ~148-151. Needs: diversity measure (Kendall distance). First step: 8 elites × relink. Dead if: relinked children never
  beat their parents' best after polish. **p = 0.10**
R6. **Wide beam construction with lookahead** — beam width 50-500 over prefixes (fast exact insertion, prefix states
  kept as S vectors), then polish. Source: NEH / beam (width 3-4) in public programs. Reach W1 ~150-155 as a start.
  Dead if: beam starts give no better final results than random-insertion starts. **p = 0.06**
R7. **Start-time-space search** — search directly on S vectors (time-indexed), repair to a serializable order via
  topological sort of the induced conflict graph; different representation that can move many txns at once. Source:
  time-indexed scheduling; our serializability view. Needs: repair procedure that never worsens. Dead if: repaired
  orders consistently worse than order-space search. **p = 0.05**
R8. **Variance control / portfolio** — score is the worst of 3 runs: multiple independent restarts within the budget,
  time split by workload difficulty (W2 tiny, W3 moderate, W1 most), keep best. Source: run statistics. Gains
  1-5 on the worst run. Dead if: spread of totals across runs already ≤1. **p = 0.05**
R9. **Lower-bound notes** (Held-Karp chain bound for W1, W2 optimality proof, W3 cycle bound) — tells where to stop;
  does not lower the makespan itself. **p = 0.02**

Sum = 0.25+0.20+0.17+0.10+0.10+0.06+0.05+0.05+0.02 = 1.00.

## 4. Chosen route (u = 0.4871): cumulative 0.25 (R1), 0.45 (R2), 0.62 (R3) ⇒ **R3**

Plan for R3 (critical-path + plateau breaking):
1. Engine inside EVOLVE block: build W (np int64, NEG=-10^6 for no conflict), heads/tails, insertion scan (fast.py);
   re-verify vs simulator in a test script (also on relabeled workloads).
2. Critical set: C = {k : S_k + Q_k == M}. Secondary objective candidates: (a) |C|; (b) Σ_k exp(β(S_k+Q_k−M));
   (c) sorted vector of the top-5 completion times. Evaluate the secondary only for the tied-best positions of a scan.
3. Moves focused on critical txns (relocate exact scan; swap adjacent critical pairs on a critical path; move a
   critical block). Tabu on (txn, position) or SA on the lexicographic objective.
4. Candidate program: early stop when M equals a lower bound computed from the input (general rule, e.g. the
   per-key clique-chain bound; gives W2 = 33 at once). Budget: W2 short, W3 ~120 s, W1 the rest; wall-clock
   deadlines, total ≤ ~480 s on one core.
5. First experiment: prototype vs prototype+(M,|C|) tie-break, W1, 60 s, 4 seeds each, same cand-test-like conditions.
Generality: nothing stored; everything computed from the workload; relabeling only renames.

## 5. Things for later self
- cand-test runs in my container share CPUs (8 logical, 4 physical, shared with other agents): compare candidates in
  one call; time budgets in check (dedicated core) are faster than here.
- Initial program measured: score 410 (worst of 3; mean 389.3, best 369), runs 275+55+80, 251+55+63, 267+56+66;
  relabel 356. ~1.5 s per run.
- Score = worst of 3 runs ⇒ keep variance low (W3 variance 31-38 in public programs).

### fast exact insertion scan
claim: all n+1 insertion positions of a txn can be costed exactly in O(n²) via heads/tails of the order without it.
status: untested
evidence: Scratch/fast.py self-check (0 mismatches vs get_opt_seq_cost on 3 workloads); no PR yet
scope: exactness on the three official workloads and random orders; not reviewed.

### W2 optimum is 33
claim: every order of WORKLOAD_2 has makespan ≥ 33 (15-clique of short txns on warehouse 4 with pairwise w = 2).
status: untested
evidence: hand proof above + Scratch/model.py reformulation; no PR yet
scope: W2 only; relabeled copies identical.

### W1 chain bound
claim: W1 makespan ≥ 127 for every order (complete conflict graph + assignment relaxation).
status: untested
evidence: Scratch/w1bound.py; no PR yet
scope: lower bound only; the chain optimum itself is ≤ ~147, so chain-based bounds cannot exceed ~147.
