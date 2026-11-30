# P0009: claim — LNS with exact all-position insertion via head/tail longest paths

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: app/initial_program.py / get_best_schedule (kmin, kmax)
Problem: With exactly 3 transactions, kmin = 3 > kmax = min(10, n-1) = 2, so rng.randint(3, 2) raises ValueError whenever the start order does not already meet the lower bound (201 of 300 random 3-txn workloads in my test). This is a generality defect for tiny inputs only; the task's workloads (100 txns) never reach it. Fix: kmin = min(3, kmax).
Author (round 1): [fixed] Correct: with n = 3, kmin = 3 > kmax = 2 and rng.randint raised ValueError. Changed to kmax = min(10, n - 1); kmin = min(3, kmax). Self-checked on 300 random workloads of 1 to 5 transactions (with tiny time budget): no errors, every returned schedule is a permutation and the reported makespan equals get_opt_seq_cost. For n >= 4 (including the task's 100-txn workloads) the code is unchanged. PR.md notes the revision.
Reviewer A (round 1): resolved — Lines 123-124 of the revision now read kmax = min(10, n - 1) and kmin = min(3, kmax), so randint(kmin, kmax) is always a valid range for n >= 3 (n <= 2 returns early). I tested the revision on 60 random workloads of 1 to 6 transactions, some with all-'*' transactions, at a 1 s budget (rev/t_tiny.py): 0 errors, and every schedule is a permutation whose reported makespan equals get_opt_seq_cost. For n >= 4, kmin is 3 as before, so the behaviour on the task's workloads is unchanged; the file grew by exactly this one line.
Reviewer B (round 1): resolved — Revision 1 sets kmax = min(10, n-1) and kmin = min(3, kmax) (lines 123-124). I re-ran my random small-workload test on the revised file: 400 workloads of 1 to 5 transactions with a tiny time budget, 0 errors, and every schedule a permutation whose reported makespan equals get_opt_seq_cost (Scratch/small2.py). The code outside the EVOLVE block is still identical to the starting program, and PR.md states the revision.
Reviewer C (round 1): resolved — The revision sets kmax = min(10, n - 1); kmin = min(3, kmax) (lines 123-124), so randint can no longer get an empty range for n = 3. The file grew from 191 to 192 lines, consistent with only this change, and outside the EVOLVE block it is still identical to the starting program. My own test on 60 random workloads of 1-6 transactions with the minimal time cap: 0 errors, every schedule a permutation, and the reported makespan equal to get_opt_seq_cost. For n >= 4, kmin stays 3, so behaviour on the task's workloads is unchanged.

### Issue B2 (reviewer B, severity minor)
Location: app/initial_program.py / get_best_schedule (kmin, kmax)
Problem: (carried from step 1) With n = 3, kmin = 3 > kmax = 2, so rng.randint raises ValueError when the start order is not already at the bound. It is unreachable on the task's 100-txn workloads and not listed in the limitations. Suggested fix: kmin = min(3, kmax).
Author (round 1): [fixed] Same defect as B1, fixed by the same change (kmin = min(3, kmax)); see B1.
Reviewer A (round 1): resolved — Same defect as B1, fixed by the same change and checked by the same test (rev/t_tiny.py: 0 errors on workloads of 1 to 6 transactions).
Reviewer B (round 1): resolved — This duplicates B1 and is fixed by the same change, verified as above.
Reviewer C (round 1): resolved — Same defect as B1, fixed by the same change (see B1). The revision note in PR.md documents it.


## Panel 1 (first): final votes
- Reviewer A: accept — The code is legitimate and general: no stored data or fingerprints, and its exact head/tail insertion model matched the simulator in my independent tests. All my cand-test runs were valid (official 210; relabelings 210-213, ratio at most 1.014; about 540 s each). The only defect raised, the n = 3 empty randint range (B1/B2), is fixed in revision 1, and my small-workload test of the revision gave 0 errors. The description matches the code and does not overclaim.
- Reviewer B: accept — The code is legitimate and general: only the EVOLVE block changed, there is no tampering, I/O or fingerprints, the RNG is unseeded, and it stops early only at a sound lower bound it computes from the input. The cost model and the all-position insertion formula are exact against get_opt_seq_cost (0 mismatches, including on relabelings). My cand-test runs were valid (210/211, relabeling ratio 1.000, about 539 s per run). PR.md matches the code. The only defect, the crash on 3-transaction inputs, is fixed in revision 1 and I verified the fix.
- Reviewer C: accept — The code is legitimate and general: no tampering, no I/O, no stored schedules or fingerprints. In my tests its longest-path cost model and exact all-position insertion match the frozen simulator exactly. My cand-test was valid at 212, with the relabeled run at 0.995x and about 540 s per run. The description matches the code and states its limitations. The only issue raised (the n = 3 crash, B1/B2) is fixed in revision 1, which I verified on tiny workloads.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands