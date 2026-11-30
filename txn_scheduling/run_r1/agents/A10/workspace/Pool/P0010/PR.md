type: claim
title: Ruin and recreate with an exact O(n) head/tail insertion scan
tags: lns, insertion, scan

What it does (all inside the EVOLVE block):
- Cost model as a longest path: for i before j in the order with a conflict, s_j >= s_i + D[i,j], where
  D[i,j] = max over conflicting op pairs (same key, at least one write) of p_i - p_j + 1; makespan = max(s_i + L_i - 1).
  `dmatrix` builds D. `heads_tails_py` computes, for an order R, every start s_i (forward, per-key frontiers exactly
  as the simulator does) and every tail q_i (the longest path from the start of i to the end, a symmetric backward pass).
- Exact insertion scan (`scan`): inserting t into R only adds paths through t, so for every position p at once
  the makespan of R[:p] + [t] + R[p:] is max(M(R), H_p + T_p), where H_p = max(1, prefix max of s_i + D[i,t]) and
  T_p = max(L_t - 1, suffix max of D[t,j] + q_j). That is O(n) numpy work per transaction after one O(ops) pass.
  I self-checked it against `get_opt_seq_cost` on random orders and insertions of all three workloads (0 mismatches).
- Search (`lns`): start from a greedy insertion of a random order. Each step removes 3 to 12 transactions (random,
  transactions conflicting with a random one, or a segment of the order) and reinserts them one by one at the best
  exact position (greedy or regret-2, ties broken at random). The new order is accepted if (makespan, number of
  transactions on a critical path) does not get worse.
- `lower_bound`: the longest transaction, and per key the chain of its writers (they pairwise conflict, so successive
  writers start at least the smallest pairwise min(D[i,j], D[j,i]) apart). The search stops when it reaches the bound
  (WORKLOAD_2: 33, reached in about a second).
- Time: wall clock. Each call gets min(remaining of 540 s, 90 s + 0.13 s per operation): about 298 s for WORKLOAD_1,
  stops at the bound on WORKLOAD_2, about 116 s for WORKLOAD_3. No workload is recognised; the rule uses only the
  number of operations.

Score: SCORE_PLACEHOLDER

Compared with the pool's best (P0004, 216 = worst of 150+33+30, 152+33+31, 148+33+31): the same family
(destroy and best-insertion repair), but the exact head/tail scan prices all positions of a transaction in O(n)
instead of a batched prefix simulation, so it gets more iterations in the same time.

Limitations: random (seeded from the system), so results vary by 2 to 4 between runs. It uses about 420 s of the 600 s.
