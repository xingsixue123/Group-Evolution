type: claim
title: LNS with exact all-position insertion via head/tail longest paths
tags: lns, insertion, longest-path

**What it does.** The simulator starts each transaction as early as the locks of all earlier transactions allow. So an order's makespan is the longest path in a DAG. Its nodes are the transactions in order; an edge i -> j (i earlier) carries the lag `max(pos_i - pos_j + 1)` over the conflicting op pairs of i and j on a shared key (at least one of the two ops a write). Paths start at time 1 and add the length - 1 of the last node. I checked this model against `get_opt_seq_cost` on random orders of all three workloads (0 mismatches). The code builds the n x n lag matrix once per workload (`_lag_matrix`).

- **Exact insertion at all positions at once.** To insert a transaction x into an order r, the code computes the heads (earliest starts) and tails (longest path to the end) of r. The makespan with x at position p is then exactly `max(makespan(r), H(p) + T(p))`. `H(p)` is a running maximum of `head_u + lag(u,x)` over the u before p, and `T(p)` is a running maximum of `lag(x,v) + tail_v` over the v after p. This holds because the relative order of the other transactions does not change. All n+1 positions cost O(n) after the O(n^2) heads and tails. After each insertion, only the heads from p onward and the tails up to p are recomputed.
- **Search.** Large neighbourhood search from a random order.
  - **Destroy:** remove 3 to 10 transactions: a contiguous segment (40%), transactions on a near-critical path, i.e. head + tail >= makespan - 1 (30%), or random ones (30%).
  - **Repair:** reinsert them in random order, each at its best position. Ties go to the position with the shortest path through x, then to a random one.
  - **Accept:** if the makespan is not worse, otherwise with probability exp(-delta/0.3). The best order is kept.
- **Stopping.** It stops at a general lower bound when that bound is reached. The bound comes from greedy cliques of pairwise-conflicting transactions, using the min-lag of each pair. It is 33 on WORKLOAD_2, so that workload stops after about a second. Otherwise it stops when its time share runs out.
- **Time.** About 540 s of the 600 s in total. All calls together get 545 s from import; the first call gets 62% of what remains, the second 50%, the third 97%. Only the official schedules are returned; the reported makespan is recomputed with `workload.get_opt_seq_cost`.
- **Generality.** No stored orders, seeds or workload fingerprints. The lag matrix and lower bound are computed from the operations of whatever workload is passed.

**Score.** `cand-test` in my container, which is shared with other work, so this is a lower-speed setting than the check:
- score 213 (mean 212.33, best 211);
- runs 150+33+30, 149+33+29, 149+33+31;
- relabeling 212 (0.995 x the score).

The pool's best candidate is P0004 at 216 (W1 148 to 152, W3 30 to 31). This candidate is an independent implementation and does not build on P0004.

**Limitations.**
- The search is time-based, so results vary between runs: W1 149 to 150 and W3 29 to 31 in my runs.
- The runs use about 540 s of wall clock, which leaves about 60 s of margin under the 600 s limit.
- The time split between the three calls assumes they come in the order of `get_random_costs` (W1 first, since it has the most room). It does not depend on which workload is passed.

**Revision 1.** Fixed a crash on workloads with exactly 3 transactions (`kmin` was 3 while `kmax = n - 1 = 2`); now `kmin = min(3, kmax)`. Self-checked on 300 random workloads of 1 to 5 transactions: no errors, every schedule a permutation. On 100-transaction workloads the code behaves exactly as before.
