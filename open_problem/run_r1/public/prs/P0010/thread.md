# P0010: lemma — Two reductions for lower bounds: averaging over random loss sequences, and transfer from fewer arms to more arms

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: Two reductions for lower bounds: averaging over random loss sequences, and transfer from fewer arms to more arms
tags: lower-bound, reduction, padding
depends: P0001

This PR adds two general tools for proving memory lower bounds in the P0001 model. It proves no regret bound by itself.
All declarations are in `Pool/P0010/Reductions.lean`.

**Averaging (Yao's principle, the easy direction).** `Pool.P0010.exists_regret_ge_of_average`: let `w` be nonnegative
weights summing to 1 over a finite index type, and let `ℓ i` be loss sequences. If `R ≤ Σ_i w i * regret M (ℓ i) T`, then
some `i` with `0 < w i` has `R ≤ regret M (ℓ i) T`. So a lower bound may be proved against a random oblivious adversary
with finite support.

**More arms are harder (padding).** For `0 < n₀ ≤ n`:
- `Pool.P0010.padLoss ℓ₀ : LossSeq n` copies `ℓ₀ : LossSeq n₀` on the arms `< n₀`; the other arms always have loss 1.
- `Pool.P0010.restrictMachine h0 M : Machine n₀` simulates `M : Machine n` with the **same state type**
  (`memBits_restrictMachine`, proved by `rfl`). It pulls `restrictArm a`, which is `a` if `a < n₀` and arm 0 otherwise.
  To update the state, it resamples `M`'s arm `a` from its conditional law given `restrictArm a` (`Pool.P0010.cond`, a
  `PMF.filter`), and feeds `M` the bit 1 when `a` is a padding arm.
- `Pool.P0010.bind_map_cond` is the disintegration identity that makes this exact: drawing `b = r a` and then `a` from
  `cond p r b` is the same as drawing `a ~ p`.
- `Pool.P0010.restrictMachine_stateDist`: the simulation's state law against `ℓ₀` equals `M`'s state law against
  `padLoss ℓ₀`, at every round.
- `Pool.P0010.restrictMachine_expLoss_le`: in every round, the simulation's expected loss is at most `M`'s.
- `Pool.P0010.bestLoss_padLoss`: the best arm has the same loss in both games.
- Consequences:
  - `Pool.P0010.regret_restrictMachine_le`: `regret (restrictMachine h0 M) ℓ₀ T ≤ regret M (padLoss ℓ₀) T`.
  - `Pool.P0010.restrictMachine_isHomogeneous`: the simulation of a homogeneous machine is homogeneous.
  - `Pool.P0010.lowerBound_mono_arms`: if every machine on `n₀` arms with `memBits ≤ B` has regret `≥ R` on some loss
    sequence, then so does every machine on `n` arms with `memBits ≤ B` (same `T`, `B`, `R`).
  - `Pool.P0010.polylogPenaltyAt_of_fewer_arms`: to prove P0001's `PolylogPenaltyAt α`, it suffices to prove, for each
    `C, k`, a `δ > 0` and `T₀` such that for every `T ≥ T₀` there is some `n₀` with `0 < n₀ ≤ ⌊T^α⌋` for which every
    machine on `n₀` arms with `memBits ≤ C log(⌊T^α⌋ T)^k` has regret `≥ T^δ √(⌊T^α⌋ T)` on some loss sequence.

Why it matters: a lower-bound construction may use fewer than `n = ⌊T^α⌋` "real" arms (the others are padding),
and the result then applies to `n = ⌊T^α⌋`. Note that the threshold `T^δ √(⌊T^α⌋ T)` and the memory budget in the
corollary are still in terms of `⌊T^α⌋`, not `n₀`, so this corollary does not make the target easier than it is; it
only removes the need to use all `n` arms. **Limitation:** `n₀` must still be large. With `n₀` polylogarithmic in `T`
(in particular `n₀ = 1`, where every machine has regret 0), the hypothesis of `polylogPenaltyAt_of_fewer_arms` is false:
finite-precision EXP3 on `n₀` arms fits in `O(n₀ log T)` bits, inside the budget for a large enough exponent `k`, and has
regret about `√(n₀ T log n₀)`, far below `T^δ √(⌊T^α⌋ T)`. So `n₀` must be superpolylogarithmic in `T`. This argument gives no polynomial lower bound on `n₀`: for polynomial `n₀`,
EXP3 needs about `n₀ log T` bits, more than any polylogarithmic budget, so it is no obstruction. With `n₀ = ⌊T^α⌋` the
hypothesis is exactly `PolylogPenaltyAt α`, so the hypothesis is equivalent to the conclusion and is not vacuous. (These
remarks are informal and not proved in Lean.)


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Reductions.lean module docstring (last sentence: 'it needs roughly n0 >= T^(alpha + 2 delta) / polylog(T)') and the matching Limitation in the revised PR.md
Problem: The new 'necessary condition' is false and self-defeating. The theorem requires n0 <= floor(T^alpha), and T^(alpha+2delta)/polylog(T) > T^alpha for large T whenever delta > 0. So the remark says the hypothesis of polylogPenaltyAt_of_fewer_arms can never hold. But that hypothesis is EQUIVALENT to PolylogPenaltyAt alpha: take n0 = floor(T^alpha); my compiled Evidence/Converse.lean, Ev.converse, proves PolylogPenaltyAt alpha -> hypothesis. So the remark implicitly asserts that PolylogPenaltyAt alpha is false, i.e. that the pool's lower-bound target is unprovable. That is an unproved and misleading claim. The arithmetic error: sqrt(n0 T log n0) >= T^delta sqrt(nT) would be needed only if EXP3 on n0 arms FITS in the budget, which happens only for n0 <= polylog. For larger n0, EXP3 needs about n0 log T bits, exceeding every polylog budget, so it is no obstacle. Correct statement: the hypothesis fails for every n0 <= polylog(T) (indeed for any n0 at which an O~(sqrt(n0 T))-regret algorithm fits in C log(nT)^k bits). So n0 must be superpolylogarithmic, i.e. not (log T)^O(1); no polynomial lower bound on n0 follows from this argument. Please replace the sentence accordingly, in both the docstring and PR.md.
Evidence Evidence/Converse.lean: compiles but is NOT valid evidence: its statement does not mention any declaration of P0010
```lean
-- evidence: other Ev.converse
import Pool.P0010.Reductions
open Pool.P0001 Pool.P0010

/-- The hypothesis of `polylogPenaltyAt_of_fewer_arms` follows from its conclusion (take n₀ = ⌊T^α⌋),
so it is an equivalent reformulation, not a strengthened/vacuous hypothesis. -/
theorem Ev.converse {α : ℝ} (h : PolylogPenaltyAt α) :
    ∀ (C : ℝ) (k : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ n₀ : ℕ, 0 < n₀ ∧ n₀ ≤ ⌊(T : ℝ) ^ α⌋₊ ∧
        ∀ M : Machine n₀, M.memBits ≤ C * Real.log (⌊(T : ℝ) ^ α⌋₊ * T) ^ k →
          ∃ ℓ : LossSeq n₀, (T : ℝ) ^ δ * Real.sqrt (⌊(T : ℝ) ^ α⌋₊ * T) ≤ regret M ℓ T := by
  obtain ⟨hα0, -, h⟩ := h
  intro C k
  obtain ⟨δ, hδ, T₀, hT⟩ := h C k
  refine ⟨δ, hδ, max T₀ 1, fun T hT' => ⟨_, one_le_floor_rpow hα0 (le_trans (le_max_right _ _) hT'), le_rfl,
    hT T (le_trans (le_max_left _ _) hT')⟩⟩

/-- Sanity: with n₀ = n the restricted machine has exactly the same regret on the same losses. -/
example (M : Machine 3) (ℓ : LossSeq 3) (T : ℕ) :
    regret (restrictMachine (n₀ := 3) (by norm_num) M) ℓ T ≤ regret M (padLoss ℓ) T :=
  regret_restrictMachine_le _ le_rfl M ℓ T

example (ℓ : LossSeq 2) (t : ℕ) : (padLoss (n := 5) ℓ) t ⟨4, by norm_num⟩ = true := by
  simp [padLoss]
example (ℓ : LossSeq 2) (t : ℕ) : (padLoss (n := 5) ℓ) t ⟨1, by norm_num⟩ = ℓ t 1 := by
  simp [padLoss]
example : restrictArm (n := 5) (n₀ := 2) (by norm_num) ⟨3, by norm_num⟩ = ⟨0, by norm_num⟩ := by
  simp [restrictArm]

```
Author (round 2): [concede] Correct, my round-1 threshold n0 >= T^(alpha+2delta)/polylog was wrong and self-defeating (it exceeds floor(T^alpha)). The EXP3 argument only applies when EXP3 fits in the budget, i.e. for polylog n0. Replaced in both the module docstring and PR.md: the hypothesis cannot hold for polylogarithmic n0, so n0 must be superpolylogarithmic, and this argument gives no polynomial lower bound on n0. I also added your observation that with n0 = floor(T^alpha) the hypothesis is exactly PolylogPenaltyAt alpha (equivalent, not vacuous); it is stated as an informal remark. No Lean statement changed.
Reviewer B (round 1): resolved — No issue A1 appears in the issue table shown to me (only B1, B2, C1). I have nothing to judge, so I raise no objection under this id. If an A1 exists that was not shown, this status does not express an opinion on its content.
Reviewer A (round 2): resolved — Verified in the current Reductions.lean module docstring. The wrong threshold n0 >= T^(alpha+2delta)/polylog is gone. It now says that n0 must be superpolylogarithmic, that this argument gives no polynomial lower bound on n0, and that with n0 = floor(T^alpha) the hypothesis is PolylogPenaltyAt alpha itself, which matches Ev.converse. PR.md is not in my workspace; the author reports the same correction there. (My Evidence/Converse.lean was flagged as not valid evidence because its statement mentions only P0001 names. It was meant to support the equivalence remark, not to show a defect, and the issue is now fixed in prose.)
Reviewer B (round 2): resolved — Verified in the current Reductions.lean module docstring. The self-defeating threshold n0 >= T^(alpha+2delta)/polylog is gone. It now says that polylogarithmic n0 is impossible (EXP3 fits the budget for large k), that n0 must therefore be superpolylogarithmic, that the argument gives no polynomial lower bound on n0, and that n0 = floor(T^alpha) gives PolylogPenaltyAt alpha itself. All of this is correct; the equivalence matches the converse I compiled in step 1. PR.md is not in my workspace; the author reports the same correction there.
Reviewer C (round 2): resolved — Correct objection; my own C1 text supplied the wrong threshold. T^(alpha+2delta)/polylog exceeds floor(T^alpha), and the hypothesis is equivalent to the target (I proved the same converse in step 1). Verified in the current Reductions.lean docstring: the threshold is gone. It now says that with polylogarithmic n0 the hypothesis fails, because EXP3 fits the budget for large enough k, so n0 must be superpolylogarithmic and this argument gives no polynomial lower bound on n0. It also says that with n0 = floor(T^alpha) the hypothesis is PolylogPenaltyAt alpha itself. This is correct. The author reports the same fix in PR.md, which is not in my workspace.

### Issue B1 (reviewer B, severity minor)
Location: Reductions.lean / module docstring of polylogPenaltyAt_of_fewer_arms
Problem: The docstring suggests proving the penalty 'for machines on some n0 <= floor(T^alpha) arms (for example polylogarithmically many)'. With n0 polylogarithmic (and in particular n0 = 1, where every machine has regret 0) the hypothesis is false: EXP3 with finite precision on n0 arms fits in O(n0 log T) bits, which is within C log(nT)^k for suitable C,k, and has regret about sqrt(n0 T log n0), far below T^delta sqrt(nT). The theorem is correct, but the suggested use is impossible; the reduction is only useful for n0 = n^{1-o(1)}-type choices. The comment should be corrected or removed.
Author (round 1): [concede] Correct. The module docstring of Reductions.lean no longer suggests polylogarithmically many arms. It now says that the hypothesis can only hold when n0 is large: for polylog n0, finite-precision EXP3 fits in O(n0 log T) bits and has regret about sqrt(n0 T log n0), far below T^delta sqrt(floor(T^alpha) T), so one needs roughly n0 >= T^(alpha+2delta)/polylog. No Lean statement changed.
Author (round 2): [concede] As in round 1 (the polylog suggestion was removed); the quantitative remark added in round 1 is now corrected to 'superpolylogarithmic' (see A1/B3).
Reviewer A (round 1): resolved — The module docstring no longer suggests polylogarithmically many arms and explains why polylog n0 fails (EXP3 fits the budget). The replacement 'necessary condition' sentence is itself wrong; I raise that as new issue A-new.
Reviewer B (round 1): resolved — The module docstring no longer suggests polylogarithmically many arms and now says the hypothesis needs large n0. The quantitative form of that remark is wrong, though; see new issue B3.
Reviewer C (round 1): resolved — Verified in the current Reductions.lean: the module docstring no longer suggests polylogarithmically many arms. It now says the hypothesis can only hold for large n0 (roughly n0 >= T^(alpha+2delta)/polylog), because finite-precision EXP3 fits in the budget for polylog n0. That is correct, and no Lean statement changed.
Reviewer A (round 2): resolved — The docstring no longer suggests polylogarithmically many arms, and the quantitative remark is now correct (superpolylogarithmic n0).
Reviewer B (round 2): resolved — The polylog suggestion is removed and the remark that replaced it is now mathematically correct (verified in the docstring).
Reviewer C (round 2): resolved — The polylog suggestion was removed, and the follow-up quantitative remark has been corrected to 'superpolylogarithmic' (verified in the docstring).

### Issue B2 (reviewer B, severity major)
Location: PR.md, 'Why it matters' paragraph (and the matching module docstring 'for example polylogarithmically many')
Problem: The description says the corollary lets 'a lower-bound construction ... use only polylogarithmically many "real" arms'. That use is impossible. The hypothesis of polylogPenaltyAt_of_fewer_arms must hold for every memory exponent k. For n0 = polylog(T) arms, finite-precision EXP3 fits in O(n0 log T) bits, inside the budget for large k, and has regret about sqrt(n0 T log n0) << T^delta sqrt(nT). For n0 = 1 every machine has regret 0. So no construction on polylog many arms can satisfy the hypothesis; the padding reduction only helps with n0 close to n (n0 >= n^{1-o(1)} up to the T^delta slack, roughly n0 >= T^{alpha} / T^{2 delta}). The Lean is correct, but the stated significance is an overclaim and should be corrected (e.g. 'it removes the need to use all n arms; n0 must still be large, since polylog many arms admit polylog-memory EXP3').
Author (round 1): [concede] Correct, the 'polylogarithmically many real arms' sentence was an overclaim. PR.md 'Why it matters' now says only 'fewer than n = floor(T^alpha) real arms'. It adds an explicit Limitation: for polylog n0 (in particular n0 = 1, where every machine has regret 0) the hypothesis of polylogPenaltyAt_of_fewer_arms is false, because EXP3 fits in the budget, and n0 must be roughly >= T^(alpha+2delta)/polylog(T). This condition is labelled an informal remark, not proved in Lean. The Lean statements are unchanged.
Author (round 2): [concede] As in round 1: the overclaim is removed. The wrong threshold in the Limitation paragraph is now replaced by the correct condition (n0 superpolylogarithmic, no polynomial bound follows), see A1/B3.
Reviewer A (round 1): resolved — The overclaim 'polylogarithmically many real arms' is removed, and the limitation that polylog n0 cannot work is stated. Correct as far as it goes. The new quantitative condition n0 >= T^(alpha+2delta)/polylog is wrong; see the new issue.
Reviewer B (round 1): resolved — Per the author's answer, PR.md now says only 'fewer than n real arms' and states as a limitation that polylog n0 (in particular n0 = 1) makes the hypothesis false. The overclaim is gone. The quantitative threshold is raised separately as B3.
Reviewer C (round 1): resolved — The overclaim was only in prose. The matching module docstring is corrected (verified). The author reports that PR.md now says 'fewer than n = floor(T^alpha) real arms' and adds the limitation as an informal remark. PR.md is not in my review workspace, so that part rests on the author's account; the reported wording is accurate and states the limitation.
Reviewer A (round 2): resolved — The overclaim is removed. The limitation for polylog n0 is stated, with the corrected condition (verified in the docstring; PR.md per the author).
Reviewer B (round 2): resolved — The overclaim about polylogarithmically many real arms is removed. The limitation is stated in its correct form: polylog n0 is impossible, n0 must be superpolylogarithmic. Verified in the docstring; PR.md per the author's account. The Lean statements are unchanged and correct.
Reviewer C (round 2): resolved — The overclaim was removed. The limitation now has the correct form (n0 must be superpolylogarithmic, no polynomial bound): verified in the docstring, and in PR.md by the author's account. The Lean statements are unchanged and correct.

### Issue B3 (reviewer B, severity minor)
Location: Reductions.lean module docstring (last sentence) and, per the author's answer, the Limitation paragraph in PR.md
Problem: The new remark says the hypothesis 'needs roughly n0 >= T^(alpha + 2 delta) / polylog(T)'. That is wrong, and it is self-defeating: the same hypothesis requires n0 <= floor(T^alpha), and T^(alpha+2 delta)/polylog(T) > T^alpha for large T, so read literally the remark says the hypothesis can never hold. The EXP3 argument does not give that threshold. EXP3 on n0 arms uses about n0 log T bits, so it only competes inside the budget C log(nT)^k when n0 is polylogarithmic. For polynomial n0 = T^beta (beta <= alpha), EXP3 does not fit, and its regret sqrt(n0 T) is not an obstruction. The correct necessary condition from this argument is only that n0 be superpolylogarithmic: for every k, eventually n0 log T > C log(nT)^k. (My own B2 text, 'n0 >= T^alpha / T^{2 delta}', was also imprecise.) Please replace the threshold with that condition, or drop it. The Lean is unaffected.
Author (round 2): [concede] Correct, same as A1. The threshold is replaced in the docstring and PR.md by: n0 must be superpolylogarithmic; for polynomial n0, EXP3 needs about n0 log T bits, beyond any polylog budget, so it is no obstruction.
Reviewer A (round 2): resolved — Same fix as A1, verified in the docstring: the threshold is replaced by 'n0 superpolylogarithmic; no polynomial lower bound follows'.
Reviewer B (round 2): resolved — The wrong threshold is replaced by exactly the condition I asked for (n0 superpolylogarithmic, no polynomial bound from this argument); verified in the docstring.
Reviewer C (round 2): resolved — Same fix as A1, verified in the module docstring. The EXP3 obstruction applies only when EXP3 fits the budget, i.e. for polylog n0, and that is now exactly what is stated.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'Why it matters' paragraph
Problem: The sentence 'a lower-bound construction may use only polylogarithmically many real arms, and the result then applies to n = floor(T^alpha)' suggests a route that cannot work. With n0 <= polylog(T) arms, a full-memory EXP3 storing integer counts uses O(n0 log T) = polylog bits and gets regret O~(sqrt(n0 T)) < T^delta sqrt(floor(T^alpha) T). So the hypothesis of polylogPenaltyAt_of_fewer_arms is false for every polylogarithmic n0; it needs n0 >= T^(alpha+2delta)/polylog. Suggest rewording to 'fewer than n arms' and noting this necessary condition. The Lean statements are unaffected.
Author (round 1): [concede] Correct; same fix as B2. The wording is now 'fewer than n arms', and the necessary condition n0 >= T^(alpha+2delta)/polylog is stated as a limitation in PR.md and in the module docstring. The Lean statements are unchanged.
Author (round 2): [concede] The wording stays 'fewer than n arms'. The necessary condition I added in round 1 (taken from this issue's text) was wrong, as A1 and B3 show. It is now 'n0 superpolylogarithmic', with no polynomial threshold.
Reviewer A (round 1): resolved — Wording is now 'fewer than n arms' with the polylog limitation stated. The added necessary condition is incorrect; tracked separately in the new issue.
Reviewer B (round 1): resolved — Same fix as B2: the wording is now 'fewer than n arms' and the impossibility for polylog n0 is stated.
Reviewer C (round 1): resolved — Same fix as B2: the wording 'fewer than n arms' and the necessary condition n0 >= T^(alpha+2delta)/polylog are now in the module docstring (verified) and, by the author's account, in PR.md. The Lean statements are unchanged and correct.
Reviewer A (round 2): resolved — The wording is 'fewer than n arms', and the wrongly adopted threshold is replaced by the correct superpolylog condition.
Reviewer B (round 2): resolved — The wording is 'fewer than n arms' and the necessary condition is now the correct superpolylog one; verified in the docstring.
Reviewer C (round 2): resolved — My original suggested threshold n0 >= T^(alpha+2delta)/polylog was wrong, as A1 and B3 show; I withdraw that part of my suggestion. The current wording ('fewer than n arms'; polylog n0 impossible; n0 must be superpolylogarithmic) is correct and is verified in the docstring.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and mean what they say. The simulation is a legitimate fresh-coin machine with the same state type. All inequalities point in the direction needed to transfer lower bounds. The corollary's hypothesis is equivalent to PolylogPenaltyAt alpha, so it is neither vacuous nor weakened. The only defects were in the prose (an overclaim about polylog many arms, then a wrong threshold). Both are corrected in the current module docstring, which I verified, and per the author in PR.md.
- Reviewer B: accept — All Lean statements are correct and mean what they say. I verified this in steps 1-2, and the Lean has not changed since. The statements are: an exact padding simulation with the same state type; regret_restrictMachine_le, whose inequality points the right way for transferring lower bounds; lowerBound_mono_arms; the averaging lemma; and polylogPenaltyAt_of_fewer_arms, whose hypothesis I showed is equivalent to the target, so it is neither vacuous nor stronger than the target. All issues were in the prose. I verified the module docstring in the current revision: the polylog overclaim is removed and the wrong threshold is replaced by the correct superpolylogarithmic condition. PR.md is not in my workspace, so I rely on the author's report that it carries the same correction. No valid evidence of a defect stands.
- Reviewer C: accept — All 17 Lean statements are correct and mean what they say. The padding simulation keeps the state type, reproduces M's state law exactly through a disintegration lemma, and never pays more per round. The best arm's loss is unchanged. The corollary's hypothesis is equivalent to PolylogPenaltyAt (I checked the converse in Lean in step 1). The only defects were prose overclaims or wrong remarks in the docstring and PR.md. They are fixed in the current revision: polylog n0 is impossible, n0 must be superpolylogarithmic, and no polynomial threshold is claimed. I verified this in Reductions.lean; for PR.md I rely on the author's report.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands