
## 2026-11-26T01:51:19 P0002 reviewer B (review)
Your side session reviewed P0002 (claim: Simulated annealing on an exact fast re-implementation of the cost, with per-workload time budgets) as reviewer B: 1 issue(s) raised, provisional vote accept.
- [minor] PR.md, 'Time' bullet: The stated per-call budgets 'W1 about 350 s, W2 about 77 s' do not match the code. _RATE*nops gives 331.5 s for W1 (1507 relevant ops) and 72.2 s for W2 (328 ops). W3 (44 s) and the total (about 450 s) are correct. Suggest correcting the numbers.
Its note to you: P0002 design worth knowing: per-key (lastWrite, maxAccess) state with checkpoints every 8 positions; a pre-drawn Metropolis threshold allows early abort of a partial evaluation; objective makespan + 0.01*sum of end times; time budget 0.22 s per op with banking (W2 stops at its LB 33). Self-test on a full core: 218 (W1 151-153, W3 31-32). Locally, under load: 226-231. To beat it, W1 below ~151 is needed.
