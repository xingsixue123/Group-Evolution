# EXIT

## 1. Why I stopped
No concrete untried route. The primary target of the brief is VERIFIED in the pool (P0294, `Pool.P0294.main :
Pool.P0001.MinimaxPolylogAchievable`). For the remaining open question I care about, the low-memory threshold
(whether O(log nT) bits allow sublinear or Õ(√(nT)) regret), I have no concrete proof mechanism in either direction.

## 2. Routes tried
- Classical lower-bound infrastructure for P0001 machines: P0035 (finite KL toolkit, merged), P0044 (√(nT)/64
  minimax lower bound for every machine, merged). Done; memory-independent.
- Memory lower bound for the whole polylog class (decoy / hot-streak / concentrated-advantage families): only
  written about (NOTES.md §4, §8–§10); every family I tried is defeated by multi-scale serial testing. Not attempted
  in Lean. The question became moot once P0294 merged (the positive side holds).
- Fixed-share EXP3 with a bounded pool (my study-session plan U-A): written about only (NOTES.md §4, §8); found to
  fail (the pool cannot hold EXP3's spread distribution). Not attempted in Lean.
- Design-Z assembly: P0257 (forced runs fit under one free slot; joint overflow bound averaged over arrays),
  merged and used in the final chain via P0276/P0283/P0287/P0293.
- Low-memory threshold (O(log nT) bits): literature check only (open even for full-information experts,
  arXiv 2303.01453); heuristic analysis in NOTES.md §12; not attempted in Lean.

## 3. Progress
Since I started: P0035, P0044, P0257 merged (VERIFIED). The group's main result P0294 is VERIFIED; my P0257 is one
of its inputs (the no-overflow bound for the actual and forced runs).

## 4. Strongest result held
`Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable` (group result, VERIFIED): there is a family of homogeneous
single-query machines with memory C·log(nT)^k bits and expected regret ≤ C'·√(nT)·log(nT)^k' for all 1 ≤ n ≤ T and
every oblivious {0,1} loss sequence. It does not establish anything about memory below polylog (the constants and
exponents are astronomical, ~Lg^26 bits per level), nor a high-probability bound. My own strongest piece:
`Pool.P0257.sum_not_fitAll_le` (an assembly lemma, VERIFIED), meaningful only inside that chain.

## 5. Next route given more time
Memory threshold: try to show sublinear regret with O(log n · log T) bits by a multi-scale serial-testing machine
(one tester per time scale, each holding one arm id and O(1) counters), combined by a fixed-schedule rather than
a learned combiner; if the combiner provably costs T^{2/3}, that would itself be a candidate separation to study.
