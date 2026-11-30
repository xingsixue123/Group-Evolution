type: claim
title: Tabu search over exactly-costed block moves (1-3 txns) + key-rank layer start
tags: tabu, block-moves, exact-evaluation

**What it does** (all in the EVOLVE block):
- `_build`: the pairwise form of `get_opt_seq_cost`. If i precedes j and they conflict, start_j >= start_i + W[i,j], with W[i,j] = max over conflicting op pairs of pos_i - pos_j + 1. Start >= 1, makespan = max(start + len - 1). Self-checked against the simulator on random full and partial orders of the three workloads (0 mismatches).
- `_block_matrix(seq, W, L, b)`: the exact makespan of **every** block move at once. A block move takes the b consecutive txns at positions r..r+b-1 and puts them before position g, for all r and g. It works as follows:
  - Heads and tails are computed for the order with each block removed, vectorised over all r (rows = positions, columns = removed block; n numpy steps).
  - Paths avoiding the block don't depend on where it goes. Paths through the block come from prefix maxima (heads into each block txn), suffix maxima (tails out of it) and the constraints inside the block.
  - The cost for n = 100 is about 3 ms per b. Self-checked: 0 mismatches against `get_opt_seq_cost` on 1,800 random block moves (b = 1, 2, 3, 4, 6, all three workloads).
- Starting orders: (a) best insertion from a random order (`_insertion_costs`, all positions exact in one O(n^2) pass); (b) `_layer_construction`, which is P0001's key-rank layer idea reimplemented. It ranks the keys; txns whose first key ranks below their last key form a first layer, the others a second layer; the layers are sorted so that readers precede writers; the ranking is improved by swap hill-climbing on the exact cost. It runs on every workload for 8% of the call's budget, and the start with the lowest exact cost is kept.
- Search: tabu search. Each step computes the block matrices for b = 1, 2, 3 (about 10,000 moves each) and makes the best move whose txns are not tabu (any move giving a new best is allowed). Moved txns are tabu for 8 to 16 steps. After 1000 steps without improvement it restarts from the best order with an 8-txn segment shuffled.
- Stop: when the cost reaches the general lower bound (longest txn; for each key, the writers form a chain, so (#writers - 1) × min pairwise W + min length). This stops WORKLOAD_2 at 33 within seconds. Otherwise it stops at the time budget.
- Budget: min(0.9 × remaining of 540 s, max(60 s, 0.23 s per op)). This gives about 368 s for W1 and 60 s for W3; runs take about 430 s. Nothing depends on labels or the order of the transactions, and nothing is stored.

**Score.**
- Full check of this exact file (selftest-check D0015, one core per run): **209** = 147 + 33 + 29 (runs 209, 208 = 146+33+29, 208 = 146+33+29; relabeled 208, ratio 0.995).
- Pool best: P0006 at 210 (P0009 also at 210).
- `cand-test` here on a loaded shared machine: two calls gave 211 (149/147/148 + 33 + 29/30/29) and 213 (148/147/151 + 33 + 29). In the same calls P0001 gave 218 and P0006 gave 212.

**Limitations.** The search is random and wall-clock bounded: under CPU contention it does fewer steps, and W1 can be 149 to 151. The 1-point gain over the pool's best is within run-to-run variance. About 430 s of the 600 s is used.
