# NOTES (private memory) — transaction scheduling (ADRS / CORAL)

Session 1 (study, 2026-11-26). No pool access yet. Scratch code: /workspace/Scratch/
(model.py = DAG model + check, bounds.py = lower bounds, fast.py = frontier evaluator + plain SA,
batch.py = numpy batch evaluator, atsp.py = path-cost SA, beam3.py = naive type beam, keystats.py).

## Facts about the cost model (self-checked, scripts in Scratch)
- get_opt_seq_cost(seq) == longest path in a DAG: start_j = max(1, max_{i before j, conflicting}
  start_i + w_ij), makespan = max_j start_j + L_j - 1, where w_ij = max over conflicting op pairs
  (p_i - p_j + 1) (positions 1-based; conflict = same key and at least one write). w can be negative.
  Checked against the simulator on 200 random orders per workload, 0 mismatches (model.py).
- Equivalent O(ops) form: keep per key maxWrite[k], maxAccess[k] (times). A read at pos p needs
  time >= maxWrite+1, a write needs time >= maxAccess+1; start = max(1, max over ops (bound - p + 1)).
  insert_key_map keeps each key's list sorted by time, so "last entry" = max time. No gap filling on
  any key. Matches the simulator (fast.py asserts it). ~5k full evals/s in pure Python on W1 here;
  numpy batch over B sequences: ~70 us/eval at B=1000 (using np.maximum.at; can be faster with direct
  fancy-index assignment since keys within a txn are distinct).
- So the problem is a permutation-restricted no-wait job shop with unit ops (keys = machines,
  shared reads), with "append after the latest op on each key" timetabling.
- Conflict pairs: W1 4950/4950 (complete graph!), W2 952, W3 1423.
  w values: W1 in [-1,16] (mostly 1..4, a tail at 9..16); W2 in {0,1,2,3}; W3 in {-7,1,9}.
- W1: path-only ATSP cost is a poor proxy. SA on the consecutive-path cost reaches path 136–138, but
  the true cost of those orders is 251–265. Long-range edges matter (4.7% of triples break the
  triangle inequality, by up to 15).

## a. Frontier (from BRIEF "What is known")
- Best published totals: 212 (CORAL 4 agents, not reproduced, coverage not checked), 215–218 single
  CORAL agents (SA from evaluation 2: 216; ALNS 218), LEVI 223, others 226–238. Best public program in
  this evaluator: 224–228 (worst of 3 matters here!).
- How: NEH/regret insertion construction, relocate/swap/block moves, SA / ALNS (8–18% destroy, regret
  repair) / ILS. Public programs use about 50 ms of annealing per workload and leave most of the 600 s unused.
- Per workload, public: W2 = 33 always; W3 31–38; W1 158–180. The frontier needs W1 around 148–152.
- Limits: the methods plateau (the brief says that giving the same annealing 150 s did not help); W3 is
  high-variance (31–38), which hurts a worst-of-3 score.

## b. Bounds (self-checked; bounds.py / keystats.py)  [makespan LB vs starting program ~250–280/55/47–54]
- W2: **LB = 33 = best known, so W2 is optimal at 33.** Proof: the 15 short txns writing warehouse key
  4 ("r-4 w-4 r-D w-D *") pairwise conflict; w >= 2 between any two (w-4 at pos 2 vs r-4 at pos 1),
  so in any order they form a DAG path: 1 + 14*2 + (5-1) = 33. (Hamiltonian-path DP over the writer
  clique gives 33.) Plain SA hits 33 in seconds. Starting program 55–56, a gap of ~22.
- W3: LB = 25 (17 B-txns write key 2 at pos 9: distinct slots >= 9 -> 9+16 = 25). Other keys give <= 23.
  Best known 31; plain SA 34–37 (150 s); starting program 47–54. The gap to the bound is about 6 for the best
  known. A tighter bound probably needs the A(x,y)/B(y,x) 2-cycles (each such pair costs 9 whichever way
  it is oriented); not derived.
- W1: LB = 127 (assignment relaxation of the ATSP path bound: complete conflict graph => makespan >=
  sum of consecutive w + 16 for any order; Hungarian on 101 nodes with a dummy node, 13 subtours).
  Per-key single-machine bound only 66 (key 1/3: 53–58 writes). Path-cost SA gets 136, so the path
  bound cannot exceed ~136. Best known ~148–152; plain SA 152 (300 s, one seed); starting program
  251–280. In absolute terms the largest gap is W1 (it is also 70% of the total); the
  bound gap there (127 vs ~150) is mostly the bound's weakness (long-range edges).
- Where to gain vs the frontier: W1 (needs ~150 → 145?), W3 (31–38 → ~29–31 robustly; worst of 3!).

## c. Routes (probabilities = chance this route is the one most likely to lower the group's best)
R1. Long, fast, slow-cooled SA on the true cost (p = 0.32).
   Idea/source: CORAL SA (216), but using the full 600 s budget with a 5–20x faster evaluator
   (per-position prefix snapshots of the key frontiers so a relocate recomputes only the suffix; numpy
   batch evaluation of many proposals). Reach: W1 ~146–150, W3 ~31–33, W2 33 → total ~210–216.
   Evidence: plain relocate-only SA from a random order, 300 s here: W1 152 (60 s: 159/160).
   Needs: fast exact incremental evaluator; a time-based cooling schedule; budget split; restarts.
   First step: incremental evaluator plus a validation harness (many random orders, relabeled workloads).
   Dead if: 5+ seeds at 400 s give a median W1 >= 152 and the worst W1 >= 155 even with a 5x faster
   evaluator.
R2. Plateau-breaking surrogate objective (p = 0.12). Makespan (a max) is flat; anneal on a
   lexicographic/weighted objective (makespan, then sum of the top-k end times, or the sum of key
   frontiers, or the number of critical txns). Source: standard makespan-landscape smoothing (JSSP).
   Reach: same basin as R1 but faster to deep minima, W1 -2..-4. Needs an incremental secondary
   term. First step: A/B against R1 at equal time. Dead if there is no gain at equal time over 6 seeds.
R3. Critical-path neighbourhoods + tabu (p = 0.10). Only moves that break the critical chain can
   improve; move critical txns across critical-arc boundaries (Nowicki–Smutnicki / no-wait JSP tabu).
   Reach: maybe W1 ~148. Needs critical-path extraction from the DAG (track argmax predecessors).
   First step: measure the critical-path length on good W1 orders (if ~all 100 txns are critical,
   the pruning is useless → dead).
R4. Exact window re-optimisation / LNS (p = 0.12). Destroy k related txns (critical, or a window
   of consecutive positions) and repair exactly (DP/B&B over window orders of 7–9, using prefix
   frontier states and batch numpy), alternating with SA. Source: ALNS 218 and "exact search over the
   last few" in the public programs. Reach: escapes SA local minima, W1 -1..-3. Needs batch eval of
   window permutations. Dead if windows of 8 on SA-converged orders never improve.
R5. W3-specific structure: types plus a phase/wave construction plus frontier-dominance search (p = 0.16).
   W3 = 50 txn types (A: read x∈1..5 write y∈6..10; B the reverse), multiplicities 0–6. Readers
   must precede writers per key, else +9; A(x,y)&B(y,x) cost 9 either way. Build orders as
   acyclic "phases" (key graph acyclic within a phase), then exact/beam search over type
   counts with frontier states (general: types = identical op strings). Reach: W3 27–30 robustly
   (LB 25) → -2..-6 on the worst-of-3 total. Needs a good LB-guided scoring (a naive beam got 44–53).
   First step: a better W3 LB plus a 2-phase construction experiment. Dead if the best of many
   methods stays >= 31 and an LB of 31 is proven.
R6. Memetic / path relinking with an elite pool (p = 0.08). Order crossover (OX/edge-based) between
   elite SA results plus short SA polish. Reach: diversification in the W1 basin. Dead if children
   never beat their parents after polishing at equal time.
R7. Large-width beam search construction over frontier states with an LB-guided score (p = 0.06).
   Source: beam (width 3–4) in public programs; Cheng et al. NEH. Reach: a strong start for R1.
   Dead if the beam start + SA is no better than random start + SA at equal total time.
R8. Lower-bound-guided surrogate ordering (ATSP / Lagrangian on modified weights incl. skip edges)
   (p = 0.04). A cheap global order from a matrix problem, then polish. Path-only ATSP orders cost
   250+, so the surrogate must include long edges. Dead if its starts don't beat random starts.
Sum = 1.00.

## 5. Choice
u = 0.3196; cumulative R1 = 0.32 > u → **start with R1** (long fast SA on the true cost).
(The probabilities were fixed before sampling. R1 also happens to be the one I rate highest.)

## Plan for R1
1. Evaluator: compile txns to (key-id, pos) lists for reads and writes; full eval with frontier
   arrays; for relocate a->b keep the frontier snapshot at position min(a,b) (store per-position
   snapshots of mw/ma: n x K arrays, or recompute the prefix lazily). Validate == get_opt_seq_cost on
   1000s of random orders AND on relabeled workloads (keys as arbitrary strings).
2. SA: moves relocate (main), swap, block (2–4) relocate; time-based exponential cooling; T for W1
   ~3 → 0.1 (tune), W3 similar; accept equal moves (plateaus). Keep the best; maybe 2–3 restarts per
   workload or reheat from the best.
3. Budget: W2: stop as soon as the general writer-clique LB is reached (compute via the per-key Jackson
   bound + Hamiltonian-path DP on small cliques) — W2 hits 33 = LB in seconds. W1 ~380 s, W3 ~150 s,
   total < 560 s on one core; guard with time.time(). The check core is dedicated (likely faster
   than here).
4. Measure the worst of 3+ seeds per workload (the score is worst-of-3). Compare with the pool best via cand-test
   in the same call.
5. Then R2 (surrogate) and R4 (window LNS) as add-ons if R1 plateaus.
Legitimacy: no fixed seeds tuned per workload, no workload fingerprints, no file I/O; only
general rules (e.g. stop at a computed LB).

## Possible note PR (once the pool is open)
W2 optimal = 33 (writer-clique bound), W3 >= 25, W1 >= 127; the cost model == DAG longest path.

## Claims
### Cost model equals DAG longest path
claim: get_opt_seq_cost(seq) equals the longest-path makespan with w_ij = max over conflicting op pairs (p_i - p_j + 1), start >= 1.
status: untested
evidence: Scratch/model.py, 200 random orders per workload, 0 mismatches (self-checked)
scope: the three official workloads; random orders only.

### W2 lower bound 33
claim: every order of WORKLOAD_2 has makespan >= 33, so 33 is optimal for W2.
status: untested
evidence: Scratch/bounds.py (writer clique of key 4, 15 txns, Hamiltonian-path DP = 33); 33 is reached by plain SA (self-checked)
scope: W2 only; relies on the DAG-model claim above (the argument also follows directly from the per-key lock rules).

### Long SA helps W1
claim: a plain relocate SA on the true cost with 300 s reaches W1 = 152, vs 159–160 at 60 s.
status: untested
evidence: Scratch/fast.py, seeds 1,2 (60 s) and 5 (300 s), shared CPU (self-checked)
scope: one seed at 300 s; the variance is unknown; it does not show that 600-s-budget programs beat the frontier.

## STATUS LOG (main session)
- 02:30 2026-11-26. Pool: P0004 (ALNS+regret, 216: W1 148-152, W3 29-31), P0001 (SA insertion + key-rank
  layer construction, **215**: W1 149-153, W3 29 always, W2 33). Pending P0009 (LNS, head/tail all-position insertion,
  ~210-211 locally: W1 148, W3 29-30). P0002 (plain SA ~ my R1) got 228 locally, then withdrawn. P0003 withdrawn.
- R1 (plain long SA, batch numpy) is DOMINATED by insertion-based methods (my W3 SA 34-37 vs 29). Draft P0007
  never ran (the gate failed on PR.md tags; tags line must be filled). Dropped R1 as a candidate.
- Pivot: R4 (exact window reorder) + R5 (W3 below 29?). Engine: Scratch/ht/ht.py (W matrix, heads/tails,
  all-position insertion costs; exact, checked), ig.py (iterated greedy), win.py (exact k! reorder of
  contiguous window using in/out values; exact, checked; k=8 ~30 ms).
- Machine load ~60-80 on 8 CPUs: local runs ~10x slower; use process_time budgets; few processes.
- Gate: PR.md needs `tags:` with 1-6 words.
