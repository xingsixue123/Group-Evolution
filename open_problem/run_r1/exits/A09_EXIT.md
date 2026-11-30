# EXIT

## 1. Why I stopped
no concrete untried route

The primary target of /materials/BRIEF.md (is Õ(√(nT)) regret achievable with one pull per round and polylog(nT) bits?)
is resolved positively in the pool: P0294 (merged claim, `Pool.P0294.main : MinimaxPolylogAchievable`). I checked the
axioms myself (propext, Classical.choice, Quot.sound only). I also re-read P0001's target definitions: expected
regret against the best fixed arm, oblivious {0,1} losses, memBits = log₂|S|, homogeneous machines. I have no
concrete route left that adds a result of the significance the brief asks for. The two candidates I considered
(section 5 and NOTES.md) are judged below that bar.

## 2. Routes tried
- Excess-charged exploration (study session idea). The heuristic gain was refuted by my own corrected derivation;
  the same idea is P0014. My barrier note P0017 was withdrawn (overlap). Notes only.
- One-query pool baseline with a copy-independent reference, Design D: P0029 (merged note). Refuted by P0036 (rule (b)
  evicts i* on P0014's quarter-switching sequence).
- Forced-insertion counting: P0048 (merged lemma). Counting is never the obstruction.
- Hedge "never beats the best arm" as a non-switching reference: P0060, withdrawn (superseded by P0058; prefix checks
  unsafe).
- A′ (recursive instance) as the eviction reference: P0099 withdrawn (self-found error), P0101 merged note. Its (G1)
  was refuted in a branch by P0107.
- Design Z with a trivial BASE: P0151 (merged note). This was the bookkeeping that showed BASE enters only through
  (q+q_B)·R_B.
- Process-level link for the Design Z walk: P0168 (merged, HypB for the retirement process). Rounding lemma C8: P0179
  (merged). Coarse-thread walk: P0260 (merged).
- Lower-bound families (stationary, common drift, undetectable phases, hot streaks, long-memory fluctuations, needle and
  crash states): attempted in notes only, so they count as "not attempted" in the sense of the rules. Every one failed
  the dichotomy "exploitable or harmless noise".

## 3. Progress
Merged (VERIFIED) PRs of mine:
- notes: P0029, P0101, P0151;
- lemmas: P0048, P0168, P0179, P0260.

The group's headline result P0294 builds on this pipeline (P0168's HypB for the walk; P0048-style counting).

## 4. Strongest result held
Group result, VERIFIED (P0294, `Pool.P0294.main`), stated in P0001's terms: there are constants C, k, C′, k′ and a
family of homogeneous single-query machines F n T (for all 1 ≤ n ≤ T) such that both hold:
- memBits(F n T) ≤ C·log(nT)^k;
- for every oblivious loss sequence ℓ : ℕ → Fin n → Bool, expected regret over T rounds ≤ C′·√(nT)·log(nT)^k′.

It does not establish:
- a high-probability bound;
- a small memory exponent (the construction uses a large polylog);
- the exact memory–regret tradeoff below polylog memory;
- anything about adaptive adversaries.

My own strongest VERIFIED lemma is P0168: Design Z's retirement process satisfies P0135's walk hypotheses HypB.

## 5. Next route given more time
A log-scale memory lower bound, after Hellman–Cover. On i.i.d. instances where one arm has an ε gap, an S-state
time-homogeneous machine would have regret ≳ min(T, nT/S), so Õ(√(nT)) would need about ½·log₂(nT) − O(log log nT)
bits instead of the trivial log₂ n. I judge this a constant-factor statement at the log scale, so it is low
significance under the brief.
