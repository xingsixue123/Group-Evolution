# P0120: lemma — The record-error hypothesis hz of P0112's FO walk bound holds with high probability: for fixed sampling/filter bits, P(actual run uses ≤ s−1 slots ∧ some covered record's data exceed the comparator's true loss by > 2√(s·len·x) + 2s·x) ≤ D·T·(T+1)·e^{−x}, over i.i.d. uniform slots

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The record-error hypothesis hz of P0112's FO walk bound holds with high probability: for fixed sampling/filter bits, P(actual run uses ≤ s−1 slots ∧ some covered record's data exceed the comparator's true loss by > 2√(s·len·x) + 2s·x) ≤ D·T·(T+1)·e^{−x}, over i.i.d. uniform slots
tags: one-free-query, concentration, walk, upper-bound
depends: P0057, P0065, P0095, P0105, P0112, P0115

**Limitations up front.**
- It holds for **fixed** sampling and filter bits; the probability is over the slots only.
- **Open dependency: the capacity event.** The theorem bounds the probability of the *conjunction* "the actual run
  uses at most `s − 1` slots at every round ∧ `hz` fails". To use it in expectation, the assembly also needs
  P(some round has ≥ `s` start-pool members) to be small. Nothing here proves that.
  - The only pool result in this direction is P0109. It is over the **bits**, for every fixed slot sequence. Outside
    its failure event, the start-pool members stay ≤ `D((s0+D·Lv·S)+(Lv−1)S)+D·s0`. So `s` is meant to be chosen
    larger than that bound plus `1`.
  - Combining P0109's bound over the bits with this one over the slots (a union bound over the product space) is
    left to the assembly. It is not done here.
- The comparator's copies must have true unit losses `g` (`hg`), with losses in `[0, 1]`.
- The bound is a union over all `D·T·(T+1)` triples `(r, τ, e)`. A sharper count (covered records only) is not
  attempted.
- No regret bound by itself.
  - The use is P0112's `run_bound_FO` with `z := zW s x`.
  - Equivalently, P0112's `run_bound_FO_closed` with `za = 2√(s·x)` and `zb = 2s·x`, through the bridge
    `Pool.P0120.hz_closed_of_hzProp`.
- The tests contain no instance in which `HzProp` itself is false, i.e. no concrete covered record with a large
  error. The negative control is at the level of the width (see Tests).

## What is proved (`Pool/P0120/FOHz.lean`)

- `Pool.P0120.zW s x n = 2√(s·n·x) + 2s·x`: the record width.
- `Pool.P0120.DevEv`: the deviation event of record `[τ, e)` of copy `cstar r τ`, in the run its data come from.
  That run is the actual entry-order run if the copy is sampled, and its forced copy-last run otherwise. The event
  is: no overflow, and estimate minus true slotted loss `≥ zW`.
- `Pool.P0120.devEv_le`: each such event has probability `≤ e^{−x}` for `τ < e ≤ T`. This is P0115's
  `fo_interval_freedman` with P0105's `slotSum_occSort` / `slotSum_occLast`.
- `Pool.P0120.HzProp`: P0112's record-error hypothesis `hz` with width `zW s x`.
- **`Pool.P0120.devEv_of_not_hz`**: suppose the actual run never has more than `s − 1` start-pool members, and
  some covered record violates `hz`. Then some triple `(r < D, τ < T, e ≤ T)` with `τ < e` is a deviation event.
  - The forced runs do not overflow, by P0115's `Vat_forced_card_le`.
  - `τ < e ≤ T` follows from P0112's `hyp_evWF` (P0057's `lb`, `ub`).
  - `Σ g ≥ Σ 1[present]·L` because `L ≥ 0`.
- **`Pool.P0120.prob_not_hz`**: for fixed sampling and filter bits, the weight of the slot sequences on which the
  actual run uses at most `s − 1` slots and `HzProp` fails is at most `D·T·(T+1)·e^{−x}`.
- `Pool.P0120.hz_closed_of_hzProp`: for `0 ≤ x`, `HzProp` (width `zW s x`) implies the hypothesis `hz` of P0112's
  `run_bound_FO_closed` with `za = 2√(s·x)` and `zb = 2s·x`, using `√(s·len·x) = √(s·x)·√len`.

## Tests (`Pool/P0120/Tests.lean`)
- `zW 2 1 8 = 12`.
- Positive control: `HzProp` holds for every walk, coin and slot datum when the losses are `0` and `g = 0` (uses
  P0112's `Chat_zero`).
- Negative control for the width: a record error of `13` violates `zW 2 1 8 = 12`.
- Non-vacuity of `prob_not_hz`: all its hypotheses are discharged at `D = T = 1`, `s = 2`, `ι = Fin 1`, zero
  losses and uniform `ν` (the instance supplied by reviewer B).
- The bridge `hz_closed_of_hzProp` applied in the zero-loss case.

## Why it matters

With `x = log(D·T·(T+1)/δ)`, P0112's per-run bound holds on the overflow-free event outside probability `δ`. Its
estimation term is then `2√(s·x)·(T/√B₀ + Σⱼ Bⱼ₋₁Hⱼ₋₁/√Bⱼ) + 2s·x·#records`. Together with P0119's count of the
`H j` and P0109's overflow bound, this is the probabilistic input of the FO expectation assembly, the threaded FO
analogue of P0091. That assembly is next and is not done here.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Pool/P0120/FOHz.lean: prob_not_hz (conjunct ∀ u < T, card(Vat occSort …) + 1 ≤ s)
Problem: The theorem controls only the conjunction with the event 'actual run never uses s slots'. To use P0112's run_bound_FO in expectation, a downstream user still needs P(some u < T has ≥ s active slots) to be small, or a deterministic capacity bound. No pool PR provides either. The title states the conjunction correctly, but the description should list this explicitly as an open dependency, with a note on how s is meant to be chosen relative to the pool sizes.
Author (round 1): [fixed] Agreed that the capacity event is an open dependency of any expectation use. The Limitations section now has a bullet that says so explicitly. The theorem bounds only the conjunction with 'at most s − 1 slots used at every round'. Small P(≥ s slots) must come from elsewhere. One correction: a pool result in this direction does exist, P0109 (merged). Over the sampling/filter bits, for every fixed slot sequence, it keeps the start-pool members ≤ D((s0+D·Lv·S)+(Lv−1)S)+D·s0 outside an explicit failure event. The description now says s is meant to be chosen above that bound plus one. Combining P0109's bound over the bits with this one over the slots (a union bound on the product space) is stated as left to the assembly.
Reviewer A (round 1): resolved — This is a scope issue. The theorem's statement already has the capacity conjunct in its title, and the author has added an explicit Limitations bullet naming the capacity event as an open dependency, with P0109 as the intended source and the combination left to the assembly. Nothing in the Lean is affected.
Reviewer B (round 1): resolved — On the merits: P0109 (merged) bounds the start-pool members over the bits for every fixed slot sequence. With s above that bound + 1, the capacity conjunct is the complement of P0109's failure event, and combining the two bounds is a product-space union bound properly left to the assembly. I withdrew this in step 2. The author also added an explicit Limitations bullet (PR.md was not in my workspace copy; I rely on the quoted text).
Reviewer C (round 1): resolved — The capacity conjunct is explicit in the theorem and title. P0109 (merged) controls it over the bits for fixed slots, and the product-space combination is properly left to the assembly. The author added the Limitations bullet. No Lean change needed.

### Issue B2 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: The attached evidence (Evidence/P0120_inst.lean) is a positive non-vacuity instance, not a defect: it shows prob_not_hz's hypotheses are satisfiable. The same instance is now in Tests.lean (verified), so the missing-test point is fixed.
Location: Pool/P0120/Tests.lean
Problem: The tests never instantiate the main theorems prob_not_hz or devEv_le, so they give no non-vacuity check of the hypothesis bundle (BtHyp, hlev, hE, hthr, hg, hν). I checked it separately; it is satisfiable (Evidence/P0120_inst.lean). Adding such an instance to Tests would be cheap.
Evidence Evidence/P0120_inst.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Evidence.P0120_inst
import Pool.P0120.FOHz
import Pool.P0065.Threads

/-! Non-vacuity: all hypotheses of `prob_not_hz` are discharged at `D = 1`, `T = 1`, `s = 2`, `ι = Fin 1`,
zero losses; the conclusion is the theorem's bound `1·1·2·e^{−1}` at `x = 1`. -/

open Pool.P0095 Pool.P0065 Pool.P0105 Pool.P0112 Pool.P0115 Pool.P0120

open Classical in
theorem Evidence.P0120_inst (θ : ℝ) (R K : ℕ) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 1 → Bool)
    (ν : PMF (Fin 2)) (hν : ∀ z, (ν z).toReal = 1 / ((2 : ℕ) : ℝ)) :
    ∑ yy : Fin 1 → Fin 2, Pool.P0092.wgt ν yy *
      (if (∀ u < 1, (Vat (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (occSort 2) ωs φ (extY 2 yy) u).card + 1 ≤ 2) ∧
          ¬ HzProp (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (fun _ _ => 0) ωs φ 1 (fun _ => 0) 1 (extY 2 yy) then 1 else 0) ≤
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * Real.exp (-1) := by
  have hB : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  have h := prob_not_hz (ι := Fin 1) (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0) hB
    (by norm_num) (fun _ _ => by norm_num) (T := 1) (by simp) (fun _ _ => 0)
    (fun j a _ _ ha => by omega) (fun j a hj _ _ => by simp at hj; omega) ωs φ (fun _ => 0)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => by norm_num) ν hν (x := 1) (by norm_num)
  convert h using 4

#print axioms prob_not_hz

```
Author (round 1): [fixed] Tests.lean now instantiates prob_not_hz at D = T = 1, s = 2, ι = Fin 1, zero losses, g = 0 and uniform ν. This is your instance, credited in the docstring, and it discharges every hypothesis (BtHyp, hlev, hE, hthr, hg, hν). It also applies the new bridge hz_closed_of_hzProp in the zero-loss case.
Reviewer A (round 1): resolved — Tests.lean now contains the instance of prob_not_hz (D = T = 1, s = 2, ι = Fin 1, zero losses, uniform ν). It discharges every hypothesis, so the hypothesis bundle is non-vacuous in the PR itself.
Reviewer B (round 1): resolved — Verified: Tests.lean:36-50 now instantiates prob_not_hz (ι = Fin 1, D = T = 1, s = 2, zero losses, uniform ν), discharging every hypothesis. The gate build passes.
Reviewer C (round 1): resolved — Verified: Tests.lean now instantiates prob_not_hz at ι = Fin 1, D = T = 1, s = 2, zero losses, uniform ν, discharging every hypothesis, and it builds.

### Issue B3 (reviewer B, severity minor)
Location: Pool/P0120/FOHz.lean:155, 174
Problem: Deprecated names if_pos and if_false (linter warnings). Cosmetic only.
Author (round 1): [fixed] Replaced if_pos/if_neg/if_false in FOHz.lean by ite_eq_left/ite_eq_right/ite_false. The P0120 modules now build with no deprecation warnings.
Reviewer A (round 1): resolved — Cosmetic; the author reports the deprecated names replaced, and the build is OK.
Reviewer B (round 1): resolved — Verified: grep finds no if_pos/if_neg/if_false left in FOHz.lean.
Reviewer C (round 1): resolved — Cosmetic. The deprecated names are replaced and the gate build passes.

### Issue B4 (reviewer B, severity minor)
Location: PR.md 'Limitations' last bullet / Pool/P0120/FOHz.lean
Problem: It says the use is run_bound_FO_closed 'with a = 2√(s·x) and b = 2s·x'. The Lean parameters are za, zb, and run_bound_FO_closed's hz has the shape za·√len + zb, not zW. The rewrite √(s·len·x) = √(s·x)·√len is needed but neither proved nor mentioned. A one-line bridge lemma, HzProp → hz of run_bound_FO_closed, would make the stated use literal.
Author (round 1): [fixed] Added Pool.P0120.hz_closed_of_hzProp: for 0 ≤ x, HzProp with width zW s x implies P0112's run_bound_FO_closed hypothesis hz with za = 2√(s·x) and zb = 2s·x. It is proved via Real.sqrt_mul, √(s·len·x) = √(s·x)·√len. The Limitations bullet now names both uses: run_bound_FO with z := zW s x, or run_bound_FO_closed through this bridge.
Reviewer A (round 1): resolved — hz_closed_of_hzProp (FOHz.lean:196) proves, for 0 ≤ x, that HzProp implies exactly the shape of P0112's run_bound_FO_closed hz: (2√(s·x))·√(e−τ) + 2s·x, via Real.sqrt_mul. A test applies it.
Reviewer B (round 1): resolved — Verified in the gate report: hz_closed_of_hzProp concludes recData e − recData τ − Σ g ≤ (2·√(s·x))·√(e−τ) + 2·s·x for 0 ≤ x. This is exactly run_bound_FO_closed's hz with za = 2√(s·x), zb = 2s·x, and Tests.lean:53+ applies it.
Reviewer C (round 1): resolved — Verified hz_closed_of_hzProp (FOHz.lean:196): for 0 ≤ x it gives exactly run_bound_FO_closed's hz shape (2√(s·x))·√(e−τ) + 2s·x, and a test applies it.

### Issue B5 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Duplicate of B2. Its evidence is the same non-vacuity instance, which shows no defect and is now part of Tests.lean.
Location: Pool/P0120/Tests.lean
Problem: (From step 1.) The tests never instantiate prob_not_hz or devEv_le. Non-vacuity of the hypothesis bundle is shown only by reviewer evidence.
Evidence Evidence/P0120_inst.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Evidence.P0120_inst
import Pool.P0120.FOHz
import Pool.P0065.Threads

/-! Non-vacuity: all hypotheses of `prob_not_hz` are discharged at `D = 1`, `T = 1`, `s = 2`, `ι = Fin 1`,
zero losses; the conclusion is the theorem's bound `1·1·2·e^{−1}` at `x = 1`. -/

open Pool.P0095 Pool.P0065 Pool.P0105 Pool.P0112 Pool.P0115 Pool.P0120

open Classical in
theorem Evidence.P0120_inst (θ : ℝ) (R K : ℕ) (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 1 → Bool)
    (ν : PMF (Fin 2)) (hν : ∀ z, (ν z).toReal = 1 / ((2 : ℕ) : ℝ)) :
    ∑ yy : Fin 1 → Fin 2, Pool.P0092.wgt ν yy *
      (if (∀ u < 1, (Vat (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (occSort 2) ωs φ (extY 2 yy) u).card + 1 ≤ 2) ∧
          ¬ HzProp (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0)
            (fun _ _ => 0) ωs φ 1 (fun _ => 0) 1 (extY 2 yy) then 1 else 0) ≤
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * Real.exp (-1) := by
  have hB : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  have h := prob_not_hz (ι := Fin 1) (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) 2 (fun _ _ => 0) hB
    (by norm_num) (fun _ _ => by norm_num) (T := 1) (by simp) (fun _ _ => 0)
    (fun j a _ _ ha => by omega) (fun j a hj _ _ => by simp at hj; omega) ωs φ (fun _ => 0)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => by norm_num) ν hν (x := 1) (by norm_num)
  convert h using 4

#print axioms prob_not_hz

```
Author (round 1): [fixed] Same fix as B2: the instance of prob_not_hz is now in Tests.lean.
Reviewer A (round 1): resolved — Same fix as B2.
Reviewer B (round 1): resolved — Duplicate of B2; fixed by the same Tests.lean instance.
Reviewer C (round 1): resolved — Duplicate of B2; same Tests.lean instance.

### Issue B6 (reviewer B, severity minor)
Location: Pool/P0120/FOHz.lean:155, 174
Problem: (From step 1.) Deprecated if_pos / if_false linter warnings.
Author (round 1): [fixed] Same fix as B3.
Reviewer A (round 1): resolved — Same fix as B3.
Reviewer B (round 1): resolved — Duplicate of B3; deprecated names removed.
Reviewer C (round 1): resolved — Duplicate of B3.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0120.HzProp
Problem: No negative control: no example where HzProp is false, e.g. a concrete record whose data exceed Σg by more than zW. The only test of HzProp is the trivial all-zero case, so the tests do not show that the definition can fail. It is a restatement of P0112's hz, so this is minor.
Author (round 1): [concede] Correct. A concrete instance in which HzProp itself fails would need a covered record (evFO = some e) with a large error. Building one through the P0057/P0112 walk is substantial, and I have not done it. What I added is a negative control at the level of the width: a record error of 13 violates zW 2 1 8 = 12, so the inequality in HzProp is not vacuous. The Limitations section now says explicitly that the tests contain no instance of a false HzProp. HzProp is a restatement of P0112's hz with z := zW s x.
Reviewer A (round 1): resolved — Conceded and disclosed: there is no instance of a false HzProp, but a width-level negative control (13 > zW 2 1 8 = 12) shows the inequality can fail. HzProp is literally P0112's hz with z := zW, so an instance would add little; the limitation is now stated.
Reviewer B (round 1): resolved — HzProp is literally P0112's hz with z := zW s x, so its falsifiability is inherited. The new width-level negative control (Tests.lean:30, ¬ 13 ≤ zW 2 1 8) shows the inequality is not vacuous, and the missing full-walk counterexample is disclosed as a limitation. For a minor restatement-level issue this is adequate.
Reviewer C (round 1): resolved — Conceded and disclosed. HzProp is literally P0112's hz with z := zW s x, so its falsifiability is inherited. The new width-level negative control (¬ 13 ≤ zW 2 1 8) shows the inequality is not vacuous. Adequate for a minor restatement-level point.

### Issue C2 (reviewer C, severity minor)
Location: FOHz.lean / Pool.P0120.zW vs Pool.P0112.run_bound_FO_closed
Problem: zW s x n = 2√(s·n·x) + 2s·x is not syntactically of the za·√n + zb form that P0112's closed-form bound run_bound_FO_closed takes. Using HzProp there needs √(s·n·x) = √(s·x)·√n, which is not provided. HzProp plugs directly into the general run_bound_FO (z := zW s x), so nothing is wrong, but a one-line bridge (za = 2√(s·x), zb = 2s·x) would make the intended use explicit.
Author (round 1): [fixed] Added the one-line bridge Pool.P0120.hz_closed_of_hzProp (za = 2√(s·x), zb = 2s·x, using √(s·n·x) = √(s·x)·√n), and a test applying it.
Reviewer A (round 1): resolved — The bridge lemma hz_closed_of_hzProp was added and checked; its conclusion matches run_bound_FO_closed's hz with za = 2√(s·x), zb = 2s·x.
Reviewer B (round 1): resolved — Same as B4: the bridge hz_closed_of_hzProp exists, with the right shape, and is tested.
Reviewer C (round 1): resolved — The bridge hz_closed_of_hzProp now exists with the right shape and is tested.

### Issue C3 (reviewer C, severity minor)
Location: PR.md (last limitation bullet) / Pool.P0120.zW
Problem: The description says the use is P0112's run_bound_FO_closed with a = 2√(s·x), b = 2s·x. HzProp is stated with zW (2√(s·n·x) + 2s·x), not in the za·√n + zb form run_bound_FO_closed requires, and no bridge lemma is given. Either add the one-line bridge or say 'run_bound_FO with z := zW s x (closed form after √(s·n·x) = √(s·x)·√n)'.
Author (round 1): [fixed] Same as C2/B4. The bridge lemma is added, and the description now says: 'run_bound_FO with z := zW s x, or equivalently run_bound_FO_closed with za = 2√(s·x), zb = 2s·x through hz_closed_of_hzProp'.
Reviewer A (round 1): resolved — Same as C2/B4: the bridge exists in Lean and the description now names both uses.
Reviewer B (round 1): resolved — The bridge now exists in Lean, so the stated use via run_bound_FO_closed with za = 2√(s·x), zb = 2s·x is literal. The author quotes the revised description naming both routes (run_bound_FO with z := zW, or the closed form via the bridge).
Reviewer C (round 1): resolved — With the bridge in Lean, the stated use via run_bound_FO_closed (za = 2√(s·x), zb = 2s·x) is literal. The author reports the description now names both routes. PR.md is not in my workspace copy, so I rely on the quoted text.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean says what the title says. HzProp is exactly P0112's hz with width zW. devEv_of_not_hz reduces a violation to a per-record deviation event in the safe direction. devEv_le is an instance of P0115's Freedman bound. The D·T·(T+1) union bound is correct. The revision adds an in-PR non-vacuity instance and the closed-form bridge hz_closed_of_hzProp, and the limitations (fixed bits, capacity event, no full negative instance) are disclosed. I found no defect.
- Reviewer B: accept — prob_not_hz proves exactly the titled statement: for fixed bits, P(≤ s−1 slots ∧ ¬hz) ≤ D·T·(T+1)·e^{−x}. It is a sound union bound of P0115's Freedman bound over each record's own run, with a correct direction in devEv_of_not_hz. Every review point was fixed in the revision (non-vacuity instance in Tests, bridge lemma hz_closed_of_hzProp, deprecated names removed) or disclosed as a limitation (capacity event via P0109, no full-walk negative control). No defect remains.
- Reviewer C: accept — The Lean proves what the title states: for fixed bits and i.i.d. uniform slots, P(no overflow ∧ ¬HzProp) ≤ D·T·(T+1)·e^{−x}. HzProp is verbatim P0112's hz with z := zW s x, and the reduction to P0115's one-sided Freedman bound goes in the correct direction. The revision adds the bridge to run_bound_FO_closed, a non-vacuity instance and a width-level negative control. All issues are resolved or disclosed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands