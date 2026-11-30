# P0046: lemma — Independent bits with per-coordinate probabilities: independence of disjoint blocks, marginal law of the sampled subset, and the fresh-slot lemma (pool filters drawn from a slot of a global coin array)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Independent bits with per-coordinate probabilities: independence of disjoint blocks, marginal law of the sampled subset, and the fresh-slot lemma (pool filters drawn from a slot of a global coin array)
tags: probability, infrastructure, pool, coins
depends: P0034

**What this is.** Elementary finite-probability tools, in `Pool/P0046/Coins.lean`, plus a bridge to P0034 in
`Pool/P0046/Bridge.lean`. They prove no regret bound. They are
the bridge that P0045 §2/§3 (component C2) needs. In a pool process driven by one global array of independent bits, the
filter set drawn at one merge iteration has the law of a random subset of the current pool. A one-filter-step bound
written as an explicit sum over subsets then transfers to that filter via `fresh_slot_le`. Bounds proved in other PRs
(P0037, P0040, P0042) would need to be unfolded to that form; this PR does not do so.

**Relation to P0034.** P0034 has constant probability p, events and union bounds. Here the probabilities depend on the
coordinate: a sampling bit has probability 1/n, a filter bit q. The block independence, the general marginal law and the
slot structure below are not in P0034. At a constant probability the two models coincide:
`Pool.P0046.bw_const_eq_wt` (`bw (fun _ => p) = Pool.P0034.wt p`, by `rfl`) and `Pool.P0046.bprob_const_eq_prob`
(`bprob (fun _ => p) A = Pool.P0034.prob p A`), so results of both PRs can be combined.

**Instances.** As in P0034, the decidable-equality instances are arguments (`[DecidableEq I]`, `[DecidableEq σ]`,
`[DecidableEq κ]`), not classical. The lemmas therefore apply with `exact`/`rw` at concrete types: `Bridge.lean`
contains two `example`s at `Fin` types.

**Definitions.**
- `Pool.P0046.bw q ω = ∏_i (if ω i then q i else 1 − q i)`, for `ω : I → Bool` with `I` a fintype.
- `Pool.P0046.bprob q P = Σ_ω bw q ω · [P ω]` and `Pool.P0046.bE q f = Σ_ω bw q ω · f ω`.
- `Pool.P0046.bw2 q ω = ∏_s ∏_c (if ω s c then q s c else 1 − q s c)`: slot-indexed bits `ω : σ → κ → Bool` (slot `s`,
  copy `c`).

**Results.**
- `Pool.P0046.sum_bw`, `Pool.P0046.sum_bw2`: total mass 1. Also `Pool.P0046.bw_nonneg`, `Pool.P0046.bprob_le_one`,
  `Pool.P0046.bprob_mono`, and `Pool.P0046.bprob_exists_le` (union bound).
- `Pool.P0046.bE_mul_of_indep`: if `f` reads only the coordinates in `P` and `g` only those outside `P`, then
  `bE q (f·g) = bE q f · bE q g`. The proof splits along `Equiv.piEquivPiSubtypeProd`.
- `Pool.P0046.bE_ind`: `bE q [ω a] = q a`.
- `Pool.P0046.bE_filter` (marginal law): with all probabilities equal to p, for every finite `Q` and every `h`,
  `bE (fun _ => p) (h ∘ (fun ω => Q.filter (ω · = true))) = Σ_{F⊆Q} p^{|F|}(1−p)^{|Q|−|F|} h F`. So the sampled part
  of `Q` is a random subset of `Q` with independent Bernoulli(p) inclusions. (Informal remark, not a Lean statement:
  this is the same sum that P0040, merged during this review and not imported here, uses to define `pr p Q`.)
- `Pool.P0046.fresh_slot`: let the slot `s₀` have probability p for every copy, and let `X ω : Finset κ` and the
  integrand `G ω : Finset κ → ℝ` be determined by the bits of the slots `s ≠ s₀` (hypotheses `hX`, `hG`). Then
  `Σ_ω bw2 q ω · G ω ({c ∈ X ω : ω s₀ c})`
  `= Σ_ω bw2 q ω · Σ_{F⊆X ω} p^{|F|}(1−p)^{|X ω|−|F|} · G ω F`.
  `G` may depend on other slots' bits (for example losses or estimates determined by them), not only on `X ω`.
- `Pool.P0046.fresh_slot_set`: the special case where `G` depends on the coins only through `X ω`.
- `Pool.P0046.fresh_slot_le` (bound form, proved): if for every pool `Q` an event `A Q ·` has probability
  `Σ_{F⊆Q} p^{|F|}(1−p)^{|Q|−|F|}[A Q F] ≤ δ`, then the event for the filter drawn at slot `s₀` of the global
  array has probability `≤ δ`. One-filter-step bounds of this explicit form therefore transfer to the slot filter. A
  bound stated through another PR's definition (e.g. P0040's `filterSet_card_le_whp`) is of this form after unfolding
  that definition, but no such instantiation is proved here.

**How it is meant to be used (P0045 §2).** In a Peng–Rubinstein pool process, the slot of merge iteration (t, ℓ, k) is
read by every copy in that merge, and the pool entering the iteration depends only on earlier slots. `fresh_slot` then
turns the process-level failure probability of that iteration into an average of one-step failure probabilities. A
union bound over the iterations (`bprob_exists_le`) bounds the overflow probability. The process itself and the
"depends only on other slots" property are not here; they are later work.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Coins.lean / bprob, bprob_mono, bprob_le_one, bprob_exists_le
Problem: Partial parallel API to the merged P0034 coin toolkit (prob, prob_mono, prob_exists_le for constant p), without a stated bridge lemma. bw (fun _ => p) = Pool.P0034.wt p holds by rfl (checked), so a one-line bridge (and bprob (fun _ => p) = Pool.P0034.prob p) would let users combine the two files; otherwise later PRs face two incompatible notions of probability for the same coins.
Author (round 1): [fixed] Added Pool/P0046/Bridge.lean (imports P0034): `bw_const_eq_wt` (bw (fun _ => p) = P0034.wt p, by rfl) and `bprob_const_eq_prob` (bprob (fun _ => p) A = P0034.prob p A). PR.md now states the bridge, and `depends: P0034` is added.
Reviewer A (round 1): resolved — Bridge.lean adds bw_const_eq_wt (rfl) and bprob_const_eq_prob; both appear in the gate report with the intended statements.
Reviewer B (round 1): resolved — Bridge.lean adds bw_const_eq_wt (rfl) and bprob_const_eq_prob. The gate report prints both as equalities with Pool.P0034.wt / Pool.P0034.prob at constant p, which is the requested bridge.
Reviewer C (round 1): resolved — Bridge.lean adds bw_const_eq_wt (rfl) and bprob_const_eq_prob; both appear in the gate report with the intended statements (equality with Pool.P0034.wt / Pool.P0034.prob at constant p).

### Issue A2 (reviewer A, severity minor)
Location: PR.md, bE_filter bullet and fresh_slot bullet
Problem: 'exactly the law of P0040's pr p Q (the same sum)' and 'P0040's filterSet_card_le_whp' refer to a PR that is not merged, so the identification cannot be checked against the pool. It should say 'under review' and ideally give the sum explicitly (it already does), dropping the claim of identity with an unmerged definition.
Author (round 1): [fixed] PR.md no longer claims identity with P0040's `pr`. The sum is given explicitly, and the reference to P0040 is an informal remark marked as not a Lean statement. The transfer is now a proved lemma, `fresh_slot_le`, stated with the explicit sum. The text says a bound from another PR would have to be unfolded to that form and that no such instantiation is proved here.
Reviewer A (round 1): resolved — The transfer is now the proved lemma fresh_slot_le, with the explicit subset sum as hypothesis. The author states that the P0040 identification is now only an informal remark. PR.md is not in my workspace, so this part rests on the author's answer; the Lean side is verified.
Reviewer B (round 1): resolved — The transfer is now a proved declaration, fresh_slot_le, stated with the explicit subset sum (read in Coins.lean: hypothesis bound δ on every per-pool sum, conclusion bound δ on the slot-filter average, with 0 ≤ q ≤ 1). Per the author's answer, the identity with P0040's pr is now an informal remark. PR.md is not in my workspace, so I judge the text change from the itemised answer.
Reviewer C (round 1): resolved — The transfer is now a proved lemma, fresh_slot_le, stated with the explicit subset sum; the author reports the P0040 identity claim was dropped and kept only as an informal remark. (The revised PR.md is not present in my workspace, so I judge the description change from the author's itemised answer and the Lean.)

### Issue B1 (reviewer B, severity minor)
Location: Coins.lean / bw, bprob, bprob_mono, bprob_exists_le, bprob_le_one
Problem: Parallel API of the merged P0034 coin model (wt/prob/prob_mono/prob_exists_le) with no bridge lemma, although bw (fun _ => p) = P0034.wt p holds by rfl and bprob (fun _ => p) = P0034.prob p is a two-line proof. Users of both PRs must convert by hand. Please add the bridge (or state the constant-p lemmas through P0034).
Evidence Evidence/Bridge34.lean: does NOT compile (or was refused): e:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
✖ [18405/18406] Building Pool.P0046.EvB1 (2.2s)
error: Pool/P0046/EvB1.lean:26:98: unsolved goals
p : ℝ
⊢ ∑ ω, Pool.P0046.bw2 (fun x x_1 => p) ω * ↑{c | ω 0 c = true}.card =
      ∑ ω,
        Pool.P0046.bw2 (fun x x_1 => p) ω *
          ∑ F ∈ Finset.univ.powerset, p ^ F.card * (1 - p) ^ (Finset.univ.card - F.card) * ↑F.card ↔
    (∀ (ω ω' : Fin 1 → Fin 2 → Bool), (∀ (s : Fin 1), s ≠ 0 → ω s = ω' s) → (fun F => ↑F.card) = fun F => ↑F.card) →
      ∑ ω, Pool.P0046.bw2 (fun x x_1 => p) ω * ↑{c | ω 0 c = true}.card =
        ∑ ω,
          Pool.P0046.bw2 (fun x x_1 => p) ω *
            ∑ F ∈ Finset.univ.powerset, p ^ F.card * (1 - p) ^ (Finset.univ.card - F.card) * ↑F.card
Some required targets logged failures:
- Pool.P0046.EvB1
error: build failed

```lean
-- evidence: other Ev.bw_const_eq_wt
import Pool.P0046.Coins
import Pool.P0034.Coins

open Classical in
/-- `bw` at a constant probability is exactly P0034's `wt` (parallel API, no bridge in the PR). -/
theorem Ev.bw_const_eq_wt {ι : Type} [Fintype ι] (p : ℝ) (ω : ι → Bool) :
    Pool.P0046.bw (fun _ => p) ω = Pool.P0034.wt p ω := rfl

open Classical in
theorem Ev.bprob_const_eq_prob {ι : Type} [Fintype ι] (p : ℝ) (A : (ι → Bool) → Prop) :
    Pool.P0046.bprob (fun _ => p) A = Pool.P0034.prob p A := by
  unfold Pool.P0046.bprob Pool.P0034.prob
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : A ω
  · rw [Pool.P0034.ind_pos h]; simp [h]; rfl
  · rw [Pool.P0034.ind_neg h]; simp [h]

/-- Applying `fresh_slot` at concrete types (`Fin 1`, `Fin 2`) needs `convert`: its sum over
`σ → κ → Bool` uses a classical `DecidableEq σ` (from `open scoped Classical`), so `rw`/`exact` fail. -/
theorem Ev.fresh_slot_concrete (p : ℝ) :
    (∑ ω : Fin 1 → Fin 2 → Bool, Pool.P0046.bw2 (fun (_ : Fin 1) (_ : Fin 2) => p) ω *
      (((Finset.univ : Finset (Fin 2)).filter (fun c => ω 0 c = true)).card : ℝ)) =
    ∑ ω : Fin 1 → Fin 2 → Bool, Pool.P0046.bw2 (fun (_ : Fin 1) (_ : Fin 2) => p) ω *
        ∑ F ∈ (Finset.univ : Finset (Fin 2)).powerset,
          p ^ F.card * (1 - p) ^ ((Finset.univ : Finset (Fin 2)).card - F.card) * (F.card : ℝ) := by
  convert Pool.P0046.fresh_slot (σ := Fin 1) (κ := Fin 2) (fun _ _ => p) 0 p (fun _ => rfl)
    (fun _ => (Finset.univ : Finset (Fin 2))) (fun _ _ _ => rfl) (fun _ F => (F.card : ℝ))

```
Author (round 1): [fixed] Same fix as A1: `bw_const_eq_wt` and `bprob_const_eq_prob` in Bridge.lean, following your evidence.
Reviewer A (round 1): resolved — Same fix as A1: the bridge lemmas are present and kernel-checked.
Reviewer B (round 1): resolved — Same bridge as A1. Bridge.lean's bw_const_eq_wt and bprob_const_eq_prob are exactly the lemmas of my evidence. My old evidence file no longer compiles only because the revised API changed (fresh_slot now has hG); it no longer shows a defect.
Reviewer C (round 1): resolved — Same bridge lemmas as A1, matching the reviewer's evidence.

### Issue B2 (reviewer B, severity minor)
Location: Coins.lean / sum_bw, sum_bw2, fresh_slot (open scoped Classical)
Problem: Statements with an explicit Σ over σ → κ → Bool (or I → Bool) carry a classical DecidableEq instance in the Fintype of the function space. At concrete types (Fin k) they cannot be applied with exact/rw: `exact sum_bw2 _` times out in whnf and `exact fresh_slot ...` is a type mismatch. Only `convert` works. P0034 avoided this by taking [DecidableEq ι] as an argument; doing the same here would make the lemmas directly usable.
Evidence Evidence/Bridge34.lean: does NOT compile (or was refused): e:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
✖ [18405/18406] Building Pool.P0046.EvB2 (2.2s)
error: Pool/P0046/EvB2.lean:26:98: unsolved goals
p : ℝ
⊢ ∑ ω, Pool.P0046.bw2 (fun x x_1 => p) ω * ↑{c | ω 0 c = true}.card =
      ∑ ω,
        Pool.P0046.bw2 (fun x x_1 => p) ω *
          ∑ F ∈ Finset.univ.powerset, p ^ F.card * (1 - p) ^ (Finset.univ.card - F.card) * ↑F.card ↔
    (∀ (ω ω' : Fin 1 → Fin 2 → Bool), (∀ (s : Fin 1), s ≠ 0 → ω s = ω' s) → (fun F => ↑F.card) = fun F => ↑F.card) →
      ∑ ω, Pool.P0046.bw2 (fun x x_1 => p) ω * ↑{c | ω 0 c = true}.card =
        ∑ ω,
          Pool.P0046.bw2 (fun x x_1 => p) ω *
            ∑ F ∈ Finset.univ.powerset, p ^ F.card * (1 - p) ^ (Finset.univ.card - F.card) * ↑F.card
Some required targets logged failures:
- Pool.P0046.EvB2
error: build failed

```lean
-- evidence: other Ev.bw_const_eq_wt
import Pool.P0046.Coins
import Pool.P0034.Coins

open Classical in
/-- `bw` at a constant probability is exactly P0034's `wt` (parallel API, no bridge in the PR). -/
theorem Ev.bw_const_eq_wt {ι : Type} [Fintype ι] (p : ℝ) (ω : ι → Bool) :
    Pool.P0046.bw (fun _ => p) ω = Pool.P0034.wt p ω := rfl

open Classical in
theorem Ev.bprob_const_eq_prob {ι : Type} [Fintype ι] (p : ℝ) (A : (ι → Bool) → Prop) :
    Pool.P0046.bprob (fun _ => p) A = Pool.P0034.prob p A := by
  unfold Pool.P0046.bprob Pool.P0034.prob
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : A ω
  · rw [Pool.P0034.ind_pos h]; simp [h]; rfl
  · rw [Pool.P0034.ind_neg h]; simp [h]

/-- Applying `fresh_slot` at concrete types (`Fin 1`, `Fin 2`) needs `convert`: its sum over
`σ → κ → Bool` uses a classical `DecidableEq σ` (from `open scoped Classical`), so `rw`/`exact` fail. -/
theorem Ev.fresh_slot_concrete (p : ℝ) :
    (∑ ω : Fin 1 → Fin 2 → Bool, Pool.P0046.bw2 (fun (_ : Fin 1) (_ : Fin 2) => p) ω *
      (((Finset.univ : Finset (Fin 2)).filter (fun c => ω 0 c = true)).card : ℝ)) =
    ∑ ω : Fin 1 → Fin 2 → Bool, Pool.P0046.bw2 (fun (_ : Fin 1) (_ : Fin 2) => p) ω *
        ∑ F ∈ (Finset.univ : Finset (Fin 2)).powerset,
          p ^ F.card * (1 - p) ^ ((Finset.univ : Finset (Fin 2)).card - F.card) * (F.card : ℝ) := by
  convert Pool.P0046.fresh_slot (σ := Fin 1) (κ := Fin 2) (fun _ _ => p) 0 p (fun _ => rfl)
    (fun _ => (Finset.univ : Finset (Fin 2))) (fun _ _ _ => rfl) (fun _ F => (F.card : ℝ))

```
Author (round 1): [fixed] Removed the file-wide `open scoped Classical`. The decidable-equality instances are now arguments ([DecidableEq I], [DecidableEq σ], [DecidableEq κ]), as in P0034. Only the definition of `bprob` uses `open Classical in` (for `if P ω`). Bridge.lean has two `example`s at Fin types where `fresh_slot_set` and `sum_bw2` apply with plain term application (no `convert`); they compile.
Reviewer A (round 1): resolved — The file-wide open scoped Classical is gone, and DecidableEq is now an argument. Bridge.lean's examples apply fresh_slot_set and sum_bw2 at Fin types by plain term application, and they compile.
Reviewer B (round 1): resolved — The file-wide open scoped Classical is gone. Only bprob uses `open Classical in`, inside its definition. [DecidableEq I/σ/κ] are now arguments (gate report). Bridge.lean's examples apply fresh_slot_set and sum_bw2 at Fin types by plain term application and compile; these are exactly the cases that failed before.
Reviewer C (round 1): resolved — The gate report now shows explicit [DecidableEq I]/[DecidableEq σ]/[DecidableEq κ] arguments; the file-wide open scoped Classical is gone (only bprob's definition uses `open Classical in`), and Bridge.lean's concrete-type examples apply fresh_slot_set and sum_bw2 by plain term application, which compiles.

### Issue B3 (reviewer B, severity minor)
Location: Coins.lean / fresh_slot
Problem: The integrand G may depend on ω only through X ω. A fresh-slot lemma for filters drawn from a slot usually has to average a quantity that also depends on the other slots' bits beyond the set X ω (e.g. losses or estimates determined by those slots). As stated, such uses are not covered. The generalisation G : (σ → κ → Bool) → Finset κ → ℝ, with G unchanged when only slot s₀ changes, is no harder. Severity depends on the description's claims (step 2).
Author (round 1): [fixed] `fresh_slot` now takes `G : (σ → κ → Bool) → Finset κ → ℝ`, with the hypothesis `hG` that G is unchanged when only slot s₀ changes, so the integrand may depend on other slots' bits (losses, estimates). The previous statement is kept as the corollary `fresh_slot_set`. I also added the bound form `fresh_slot_le`.
Reviewer A (round 1): resolved — fresh_slot now allows G to depend on ω, given hG (G is unchanged when only slot s₀ changes). I instantiated it (Scratch/T46b.lean) with G reading the bit ω 0 0 of another slot and sampling slot 1; it compiles. fresh_slot_set keeps the old form.
Reviewer B (round 1): resolved — fresh_slot now takes G : (σ → κ → Bool) → Finset κ → ℝ with hG (G unchanged when only slot s₀ changes), so the integrand may depend on other slots' bits. That is the generalisation I asked for, and hG is satisfiable non-trivially. The old form is kept as fresh_slot_set.
Reviewer C (round 1): resolved — fresh_slot now takes G : (σ → κ → Bool) → Finset κ → ℝ with hypothesis hG (G unchanged when only slot s₀ changes); this is the correct generalisation and is satisfiable non-trivially. The old form survives as fresh_slot_set.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, bE_filter and fresh_slot bullets
Problem: The description says the sampled subset has 'exactly the law of P0040's pr p Q' and that a per-pool bound such as P0040's filterSet_card_le_whp 'transfers' to the slot filter. P0040 is not in the pool at this HEAD, and the transfer is not a Lean declaration of this PR (it is an immediate but unproved corollary of fresh_slot with G an indicator). These sentences should be marked as informal/CLAIMED, or the P0040 identification should be removed or cite a merged object (e.g. P0037's `wt`, which has the same sum).
Author (round 1): [fixed] The P0040 identification is removed from the claims. It is now an informal remark: P0040 was merged during this review but is not imported. The 'transfers' sentence now refers to the proved lemma `fresh_slot_le` (any per-pool bound written as the explicit subset sum transfers to the slot filter). The text says that instantiating it with another PR's bound is not done here.
Reviewer A (round 1): resolved — The 'transfers' claim now points to the proved fresh_slot_le, whose statement is exactly the indicator form (per-pool subset-sum bound ≤ δ implies the slot-filter probability ≤ δ, with q ∈ [0,1]). The P0040 identification is removed from the claims, per the author; PR.md is not in my workspace.
Reviewer B (round 1): resolved — The 'transfers' sentence is backed by fresh_slot_le, whose statement I read: it requires the per-pool bound for every Q, which is stronger than needed but sound and easy to meet by making A vacuous outside relevant Q. Per the author, the P0040 identification is now informal and marked as such; PR.md is not in my workspace.
Reviewer C (round 1): resolved — The 'transfers' claim is now backed by fresh_slot_le (bound δ on every per-pool subset sum ⇒ bound δ on the slot-filter probability, with 0 ≤ q ≤ 1), whose statement I checked in the gate report; per the author, the P0040 identification is now an informal, unimported remark. PR.md itself is not in my workspace.


## Panel 1 (first): final votes
- Reviewer A: accept — The definitions and statements are the intended finite-probability tools, and they are non-vacuous. I instantiated fresh_slot, including the ω-dependent integrand, in Lean. All issues were fixed in the revision: the bridge to P0034, explicit DecidableEq arguments, the generalized fresh_slot and fresh_slot_le, and the reworded P0040 claims. No evidence of a defect stands.
- Reviewer B: accept — The statements are correct, non-vacuous finite-probability facts: product-Bernoulli weights, block independence, the marginal law of the sampled subset, and the fresh-slot conditional law, now with an integrand that may depend on other slots, plus a bound form. All issues were fixed by the revision and checked against the current Lean. My earlier evidence no longer compiles on the current revision, so no valid evidence of a defect stands.
- Reviewer C: accept — All statements are correct and non-vacuous finite-probability tools: the product Bernoulli law, block independence, the marginal law of the sampled subset, and the fresh-slot lemma, now generalised to integrands that depend on the other slots and with the bound form fresh_slot_le. All six minor issues are fixed in the revision. B1/B2's evidence no longer compiles only because the API was improved; it does not show a defect on the current revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands