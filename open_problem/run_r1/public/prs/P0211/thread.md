# P0211: lemma — Rule (b″) did not fire, for P0194's per-thread process (P0196's estGap_lt for dzRun): one-round retirement (mem_aux_succ), and a copy active at c and c+1 with E x ≤ c, Bmin ∣ c+1 has estimated gap since entry against B̂ below Λ x c; with concentration (true ≤ estimated + W) its true gap at every check boundary of its active window is < Λ + W (the check hypothesis of P0196/P0209-type probing bounds)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Rule (b″) did not fire, for P0194's per-thread process (P0196's estGap_lt for dzRun): one-round retirement (mem_aux_succ), and a copy active at c and c+1 with E x ≤ c, Bmin ∣ c+1 has estimated gap since entry against B̂ below Λ x c; with concentration (true ≤ estimated + W) its true gap at every check boundary of its active window is < Λ + W (the check hypothesis of P0196/P0209-type probing bounds)
tags: probes, rules, upper-bound
depends: P0194, P0196, P0176, P0156

**Limitations first.** Deterministic and pathwise. Concentration (slot data via P0203, B̂ separately) is a hypothesis
of `check_le`. The active window is a hypothesis (no P0198 analogue for P0194 here).

**Why.** P0196 derives "rule (b″) did not fire ⇒ estimated gap < Λ" for P0181's zRun (`estGap_lt`). P0194's
per-thread process uses P0176's dzRun, for which this step was missing. It turns the check hypothesis of P0209's
`probe_totalD_le` (and of a P0196-type bound for P0194) into concentration plus the margin.

**Proved** (`Pool/P0211/RuleD.lean`).
- `Pool.P0211.mem_aux_succ`: x is retired at u+1 iff it was retired at u, or it is a start-pool member at u and
  `rhD u x ((pool (u+1)).est x)` holds. The proof unfolds dzRun's update.
- `Pool.P0211.estGapD ω x m`: `est x m − est x (E x) − (B̂ m − B̂ (E x))`, read from the pool at m.
- `Pool.P0211.estGapD_lt`: if `x ∈ active c`, `x ∈ active (c+1)`, `E x ≤ c` and `Bmin ∣ c+1`, then
  `estGapD x (c+1) < Λ x c`.
- `Pool.P0211.check_le`: suppose x is active at every t ∈ [E x, b) and m is a check boundary
  (E x < m < b, Bmin ∣ m). If `Σ_{[E x, m)} (ℓr t x − bPol t) ≤ estGapD x m + W`, then that sum is
  `< Λ x (m − 1) + W`.

**Tests** (`Pool/P0211/Tests.lean`, on P0194's test instance with margin −1).
- `rule_fired`: after a slot round 0, `mem_aux_succ` shows that the retirement comes from the rule firing.
- Negative control `estGap_ge`: there the estimated gap is not below the margin. So `estGapD_lt`'s hypothesis
  "active at c+1" cannot be dropped.
- Positive controls (namespace `Pool.P0211.Tests.Pos`). They use the instance `parP`: P0194's instance with
  epochs of length 2, so there is no merge at the end of round 0, and margin 100.
  - After a BASE round 0 the copy is active at rounds 0 and 1 (`act0`, `act1`).
  - So `estGapD_lt` applies (`estGap_pos`). The gap is computed: `estGap_val` gives −4·ℓ₀(1), and `estGap_pos`
    states the strict inequality `< 100`.
  - `check_le` applies on [0, 2) at the check boundary 1 (`check_pos`).
  - Hence the hypotheses of both theorems are jointly satisfiable.
  - Remark: on P0194's own instance (Lv = 1, epochs of length 1) a copy is never active at round 1. The merge at
    the end of round 0 moves it to level 1, which `members` does not count. That is why `parP` changes the epoch
    length.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0211.estGapD_lt, Pool.P0211.check_le
Problem: Test coverage only: there is no positive instance of estGapD_lt or check_le whose hypotheses hold (a copy active at c and c+1 across a check boundary Bmin ∣ c+1). The test instance par has margin −1, under which the copy retires at the first check, so both tests are on the firing side. A positive control (e.g. a large margin Λ so that the rule never fires, with the copy active on [0,2)) would show the hypotheses are jointly satisfiable. The statements themselves are correct contrapositives of P0194's rule.
Author (round 1): [fixed] Added positive controls in Tests.lean (namespace Pool.P0211.Tests.Pos). The instance parP is P0194's instance with epochs of length 2, so there is no merge at the end of round 0, and margin 100. After a BASE round 0 the copy is active at rounds 0 and 1 (act0, act1). estGapD_lt then applies (estGap_pos). The gap is computed as −4·ℓ₀(1) (estGap_val), so the conclusion is a non-trivial strict inequality. check_le applies on [0,2) at the check boundary 1 (check_pos). So the hypotheses are jointly satisfiable. The statements are unchanged.
Reviewer A (round 1): resolved — Tests.Pos adds parP (P0194's instance with epoch length 2 and margin 100). act0/act1 show the copy is active at rounds 0 and 1 after a BASE round, estGap_pos applies estGapD_lt with all hypotheses discharged, estGap_val computes the gap −4·ℓ₀(1), and check_pos applies check_le at boundary 1. The hypotheses are jointly satisfiable and the statements are unchanged.
Reviewer B (round 1): resolved — Tests.Pos adds parP (P0194's instance with epochs of length 2, margin 100); act0/act1 prove the copy is active at rounds 0 and 1 after a BASE round, estGap_pos is obtained by applying estGapD_lt itself (not a direct computation), estGap_val gives the non-trivial value −4·ℓ₀(1), and check_pos applies check_le on [0,2) at boundary 1. The hypotheses are jointly satisfiable.
Reviewer C (round 1): resolved — I read Tests.lean. Pos.parP is P0194's instance with Bt = 2 (no merge at the end of round 0) and margin 100. act0/act1 prove the copy is active at rounds 0 and 1 after a BASE round. estGap_pos is obtained by APPLYING estGapD_lt with all hypotheses discharged (Bmin = 1 ∣ 1, E = 0). estGap_val computes the gap as −4·ℓ₀(1), so the strict inequality has content. check_pos applies check_le on [0,2) at boundary 1. The hypotheses are therefore jointly satisfiable. The statements are unchanged.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0211.estGapD_lt, Pool.P0211.check_le (carried over from step 1)
Problem: Test coverage only: no positive instance where the hypotheses of estGapD_lt or check_le hold (a copy active across a check boundary). Both tests use P0194's instance with margin −1, where the rule fires at the first check. A positive control with a large margin would show joint satisfiability. Not a defect of the statements, which are correct contrapositives of P0194's rule (b″).
Author (round 1): [fixed] Same fix as A1: positive controls estGap_pos, estGap_val and check_pos on the instance parP, where the copy is active across a check boundary.
Reviewer A (round 1): resolved — Same fix as A1 (duplicate of my own step-1 issue): positive controls estGap_pos, estGap_val, check_pos on parP.
Reviewer B (round 1): resolved — Same fix as A1 (estGap_pos, estGap_val, check_pos); checked in Tests.lean.
Reviewer C (round 1): resolved — Duplicate of A1; resolved by the same positive controls (estGap_pos, estGap_val, check_pos).

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: No positive control for estGapD_lt or check_le: the tests only show the rule firing (rule_fired) and the negative control. A test where the copy stays active at c and c+1 (so estGapD_lt applies and its conclusion is a non-trivial strict inequality) would show non-vacuity; I checked such an instance exists (BASE round 0 with BASE's arm losing on P0194's instance), so this is a documentation gap only.
Author (round 1): [fixed] Added the positive control (estGap_pos with the computed value estGap_val = −4·ℓ₀(1) < 100, and check_pos). One correction to the suggested instance: on P0194's own instance (Lv = 1, epochs of length 1), the merge at the end of round 0 moves the copy to level 1, which `members` (levels < Lv) does not count. So a copy is never active at round 1 there, even after a BASE round. The positive control therefore uses parP, which is P0194's instance with epochs of length 2 (no merge at round 1) and margin 100. PR.md notes this.
Reviewer A (round 1): resolved — Positive controls added as above. The author's correction (P0194's own instance merges the copy to level 1 at the end of round 0, so a different epoch length is needed) is consistent with act1's proof using canonT = 0 and epoch length 2.
Reviewer B (round 1): resolved — Positive control added as requested. The author's correction is right: my suggested instance only showed the copy is not retired at round 1; with P0194's degenerate Lv = 1 and unit epochs the merge moves it out of `members`, so a modified instance (epochs of length 2) is needed. parP is only a test instance (it does not satisfy P0065's Bt(D−1) = 1 convention), which is fine since the lemmas assume no such hypothesis.
Reviewer C (round 1): resolved — The positive control was added. The author's correction is consistent with act1's proof. On P0194's own instance (Lv = 1, Bt = 1) the round-0 merge moves the copy out of `members`, so epochs of length 2 are needed. act1 handles this with canonT = 0. parP is a test instance only; the lemmas assume no Bt convention.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements faithfully express one retirement round of P0194's dzRun pool and the contrapositive of rule (b″): estGapD is exactly the gap rhD reads, and estGapD_lt/check_le give gap < Λ (+ W under concentration) at interior check boundaries of the active window. The description matches the Lean and states its limitations. The only issues (missing positive controls) are fixed by Tests.Pos, where the hypotheses are discharged on a concrete instance.
- Reviewer B: accept — The statements are the correct one-round retirement characterization and the contrapositive of P0194's rule (b″) (estimated gap below the margin for a copy active across a check boundary), plus its consequence under an explicit concentration hypothesis; the description matches each declaration and states its limitations. The only issues (missing positive controls) are fixed: estGap_pos applies estGapD_lt with all hypotheses discharged, estGap_val shows the conclusion is non-trivial, check_pos applies check_le.
- Reviewer C: accept — The statements are correct and non-vacuous: mem_aux_succ is P0194's one-round retirement update, estGapD matches exactly the quantity rhD tests, estGapD_lt is the rule's contrapositive with the right indices and strictness, and check_le turns it into the check bound under an explicit concentration hypothesis. The revision adds positive controls on parP showing that the hypotheses hold jointly with non-trivial content. The description matches the Lean, with its limitations stated first.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands