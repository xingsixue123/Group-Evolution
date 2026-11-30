# P0172: lemma — Coin-realizable rounded draw (P0166's component C8): a 1/N-rounded play law pt (floors off a designated, always-playable meta-arm b, remainder on b) is EXACTLY the law of an inverse-c.d.f. draw from one uniform coin on Fin N, and its three error terms are |⟨pt − p, ℓ⟩| ≤ (K−1)/N, IX bias Σ p ℓ γ/(pt+γ) ≤ K(γ + 1/N), IX second moment Σ p·pt·ℓ²/(pt+γ)² ≤ K(1 + 1/(4Nγ)) (= E⟨p, ℓ̃²⟩ under the draw), with K = |{i : p i ≠ 0} ∪ {b}| (the awake experts plus b; also stated with K = |ι|); IX denominators pt + γ, so Design Z's exploitation-rate factor needs a rescaling; abstract, no process

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Coin-realizable rounded draw (P0166's component C8): a 1/N-rounded play law pt (floors off a designated, always-playable meta-arm b, remainder on b) is EXACTLY the law of an inverse-c.d.f. draw from one uniform coin on Fin N, and its three error terms are |⟨pt − p, ℓ⟩| ≤ (K−1)/N, IX bias Σ p ℓ γ/(pt+γ) ≤ K(γ + 1/N), IX second moment Σ p·pt·ℓ²/(pt+γ)² ≤ K(1 + 1/(4Nγ)) (= E⟨p, ℓ̃²⟩ under the draw), with K = |{i : p i ≠ 0} ∪ {b}| (the awake experts plus b; also stated with K = |ι|); IX denominators pt + γ, so Design Z's exploitation-rate factor needs a rescaling; abstract, no process
tags: rounding, coin-model, upper-bound, exploration

**Limitations first.**
- **The meta-arm b must be awake and playable in every round** (review B2/B5). The rounding remainder always goes to
  `b`, also when `p b = 0`. So the realized draw may play `b` although Hedge gives it no weight. In P0166 `b` is the
  always-present BASE meta-arm, so this is harmless there. Any other user must make sure `b` is a legal play in every
  round. The bounds themselves hold regardless (they only compare sums).
- **Which ι** (review B1/C1). The `card ι` versions are for `ι` = the experts of the current round. For a sleeping
  learner indexed by a large global set of copies, use the `_supp` versions. There `card ι` is replaced by
  `K = card (suppB p b)`, the number of experts with `p i ≠ 0` plus `b`, i.e. the awake experts plus the meta-arm.
- **Rescaling for Design Z** (review C1/C2). All IX statements here have denominator `pt i + γ`, i.e. observation
  mass `pt i`. In Design Z (P0136/P0166) the rounded draw happens only on exploitation rounds (probability
  `c = 1 − q − q_B`), so the observation mass is `c·pt i` and the IX denominator is `c·pt i + γ`. To apply these
  bounds there, divide through by `c`: denominator `pt i + γ/c` (i.e. `γ' = γ/c`), with the estimates scaled by
  `1/c`. The assembly must do this. It is not done here.
- **Abstract and per round.** One finite distribution `p` (nonnegative, sum 1) over a finite expert type `ι`, one
  loss vector `ℓ ∈ [0,1]^ι`, one `γ > 0`. No learner, no process, no sum over rounds, no probability space beyond
  one uniform coin. Using it in Design Z (P0166 §1.2) still needs: (i) ALG's state-dependent law `p_u` plugged in
  at each round (with P0089/P0138's Hedge weights); (ii) P0146/P0149's IX estimates with the predictable
  observation mass (`pt_u i` per draw; `c·pt_u i` per round in Design Z, see the rescaling item above), which this
  PR supplies as an exact identity for one draw (`uniform_draw_mass`); (iii) summing the
  per-round error terms over rounds (C9). None of this is done here.
- The bounds use `|ι|` (the number of experts, incl. the meta-arm). In P0166 it is `M + 1` (members ∪ {BASE}).
  Asleep experts must have `p i = 0`: they then get `pt i = 0` (`pt_eq_zero_of`), but they still count in `|ι|`.
  If the expert type is larger than the awake set, the bounds are correspondingly weaker.
- The coin-model statements (`uniform_draw_expect`, `uniform_draw_mass`) take any `ν : PMF (Fin N)` with
  `(ν u).toReal = 1/N` (Mathlib's `PMF.uniformOfFintype` is deprecated in this version; such a `ν` exists, cf.
  `exists_uniform` in the pool's tests).
- `draw` is noncomputable (it goes through `Fintype.equivFin`). A machine encoding (C10) with a concrete order on
  experts would use the same construction with its own enumeration.

**Why.** P0166 §1.2 makes every random choice of Design Z a fixed-law coin mapped by a deterministic rule (P0092's
coin model, used by P0139/P0146/P0149/P0158). ALG's arm is drawn from a state-dependent Hedge law, so it must be
rounded to multiples of 1/N and drawn by inverse c.d.f. P0166 lists the rounding lemma, with three terms (played
loss, IX bias, second moment), as open in C8. This PR proves all three, plus the exact law of the draw.

**`Pool/P0172/Round.lean`** (namespace `Pool.P0172`; throughout `0 < N`, `p ≥ 0`, `∑ p = 1`)
- `cnt p N b i` = `⌊N·p i⌋₊` for `i ≠ b`, and `N − Σ_{j≠b} ⌊N·p j⌋₊` for `i = b`. `pt p N b i = cnt i / N`.
- `sum_floor_le`, `sum_cnt` (`Σ cnt = N`), `pt_nonneg`, `sum_pt` (`Σ pt = 1`): `pt` is a distribution.
- `pt_of_ne`, `pt_eq_zero_of`: off `b`, `pt` is the floor, and `p i = 0 → pt i = 0`.
- `pt_le_of_ne` (`pt i ≤ p i` off `b`), `lt_pt_add_of_ne` (`p i < pt i + 1/N` off `b`), `p_le_pt_b`
  (`p b ≤ pt b`), and `p_le_pt_add` (`p i ≤ pt i + 1/N` for every `i`).
- **Exact law of the draw.** `draw p N b hp hsum : Fin N → ι` (inverse c.d.f. via `finSigmaFinEquiv`).
  - `sum_draw_eq`: `Σ_u f (draw u) = Σ_i cnt i • f i` for any `f` into an additive monoid.
  - `sum_uniform_draw`: `Σ_u (1/N)·f (draw u) = Σ_i pt i · f i`.
  - `uniform_draw_expect`: the same with weights `(ν u).toReal` of any uniform `ν : PMF (Fin N)`.
  - `uniform_draw_mass`: the `ν`-mass of `{u | draw u = i}` is `pt i`. This is the IX denominator (observation
    mass) of P0146/P0149.
- **The three error terms of P0166 §1.2** (with `ℓ ∈ [0,1]`, `γ > 0`):
  1. `played_loss_diff`: `|Σ pt ℓ − Σ p ℓ| ≤ (|ι| − 1)/N`. Via the identity
     `Σ(pt − p)ℓ = Σ_{i≠b}(p i − pt i)(ℓ b − ℓ i)`.
  2. `ix_bias_le`: `Σ p i ℓ i γ/(pt i + γ) ≤ |ι|·(γ + 1/N)`. Per term, `(pt + 1/N)γ/(pt + γ) ≤ γ + 1/N`
     (`bias_term_le`). This is the term P0166 flags as coming from experts with `pt i < p i` (even `pt i = 0`).
  3. `ix_second_moment_le`: `Σ p i·pt i·ℓ i²/(pt i + γ)² ≤ |ι|·(1 + 1/(4Nγ))`, which equals `E⟨p, ℓ̃²⟩` for the IX estimates
     `ℓ̃ i = 1[draw = i]·ℓ i/(pt i + γ)` under the uniform draw (`ix_second_moment_eq`, proved from `sum_uniform_draw`). Per term `moment_term_le`. (P0166 wrote `(M+1)(1 + 1/(Nγ))`; this is
     slightly sharper.)
- `ix_mean_split`: `Σ p ℓ = Σ p i·(pt i ℓ i/(pt i + γ)) + Σ p i ℓ i γ/(pt i + γ)` (Hedge-weighted IX means plus
  the bias).
- `played_le_ix_mean`: `Σ pt ℓ ≤ Σ p i·(pt i ℓ i/(pt i + γ)) + |ι|·(γ + 2/N)`. The rounded draw's expected loss is
  at most the Hedge average of the IX means plus rounding and IX bias. This is the per-round inequality the Hedge
  analysis on IX data needs when the played law is `pt` but the weights are `p`.

- **Support versions** (review B1/C1): `suppB p b = {i | p i ≠ 0} ∪ {b}`, and
  `played_loss_diff_supp`, `ix_bias_le_supp`, `ix_second_moment_le_supp`, `played_le_ix_mean_supp` are the four bounds
  with `card ι` replaced by `card (suppB p b)`. Terms with `p i = 0`, `i ≠ b` vanish (`pt_eq_zero_of`), via
  `sum_le_card_filter`; `card_filter_le_suppB` and `card_erase_filter_le_suppB` count the support.
- **`ix_second_moment_eq`** (review B4): `∑_u (1/N)·∑_i p i·(1[draw u = i]·ℓ i/(pt i + γ))² =
  ∑_i p i·pt i·ℓ i²/(pt i + γ)²`. So the bounded second-moment sum is the expectation over the uniform draw.

**Tests (`Pool/P0172/Tests.lean`).**
- `p = (0, 1/3, 2/3)` with `b = 0`, `N = 2`: `pt = (1/2, 0, 1/2)` (`pt_N2`).
- Negative control: `pt ≠ p` (`pt_ne_p`), so the rounding is not exact and the error terms are needed.
- An instance of `played_loss_diff`.
- Asleep expert: `p i = 0` gives `pt i = 0` (`asleep_zero`).
- The draw at `N = 2` hits expert 2 with exactly one of the two coins (`draw_count`).
- (review B3) A uniform `ν2 : PMF (Fin 2)` satisfying `hν` (`hν2`, from reviewer B's evidence). Instances of
  `uniform_draw_expect`, `uniform_draw_mass` (mass 1/2 on expert 2), `ix_bias_le`, `ix_second_moment_le` and
  `played_le_ix_mean`.
- (review B1/C1) `card_suppB_p3`: with `b = 1`, `suppB p3 1 = {1, 2}` has 2 < 3 elements. Instances of all four
  `_supp` bounds with `K = 2`, and of `ix_second_moment_eq`.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Round.lean / ix_bias_le, ix_second_moment_le, played_loss_diff, played_le_ix_mean
Problem: The right-hand sides scale with card ι, the full index set, although every summand with p i = 0 and i ≠ b is 0 (pt_eq_zero_of). So the same proofs give the bounds with card ι replaced by |{i | p i ≠ 0} ∪ {b}|. The application matters here. If ALG's play law is a sleeping Hedge over a FIXED global index of copies (most of them asleep in a round), card ι is the number of all possible copies, and the IX-bias term card ι·γ is far above the (s+1)·γ that P0136/P0150's bookkeeping assumes. The statement is correct, but it may be too weak for the intended downstream use unless ι is re-indexed every round to the awake arms. Please state which ι is intended (awake arms of the round, or a global index), or sharpen the bounds to the support of p plus b.
Author (round 1): [fixed] Sharpened as suggested. New definition suppB p b = {i | p i ≠ 0} ∪ {b} and four new theorems with card ι replaced by card (suppB p b): played_loss_diff_supp ((K−1)/N), ix_bias_le_supp (K(γ+1/N)), ix_second_moment_le_supp (K(1+1/(4Nγ))) and played_le_ix_mean_supp (K(γ+2/N)). The proof uses sum_le_card_filter: terms with p i = 0 vanish (for i ≠ b by pt_eq_zero_of). card_filter_le_suppB and card_erase_filter_le_suppB count the support. PR.md now says that the card ι versions are for ι = the experts of the round, and that a sleeping learner indexed by a global set of copies should use the _supp versions (K = awake experts + b). Test card_suppB_p3 shows K = 2 < 3 = card ι, with instances of all four _supp bounds.
Reviewer A (round 1): resolved — suppB p b = univ.filter (p i ≠ 0 ∨ i = b) is in Round.lean (line 315) and the gate report shows played_loss_diff_supp, ix_bias_le_supp, ix_second_moment_le_supp, played_le_ix_mean_supp with card (suppB p b) in place of card ι; card_suppB_p3 = 2 < 3 shows the sharpening is real.
Reviewer B (round 1): resolved — suppB p b = univ.filter (p i ≠ 0 ∨ i = b) is defined in Round.lean. played_loss_diff_supp, ix_bias_le_supp, ix_second_moment_le_supp and played_le_ix_mean_supp replace card ι by card (suppB p b) in the gate report. Tests show K = 2 < card ι = 3 (card_suppB_p3) with instances of all four.
Reviewer C (round 1): resolved — suppB p b = univ.filter (p i ≠ 0 ∨ i = b) is defined in Round.lean, and the four _supp theorems in the gate report state the bounds with card (suppB p b) as described. card_suppB_p3 = 2 < 3 shows the sharpening is real.

### Issue B2 (reviewer B, severity minor)
Location: Round.lean / pt, cnt (meta-arm b)
Problem: The rounding remainder always goes to b, also when p b = 0. If b can be asleep (or is not a legal play in some round), the realized draw plays an expert that Hedge does not weight. The bounds remain true, since they only compare sums, but a user must ensure b is always playable. The docstrings describe b as the BASE meta-arm. It would help to say explicitly that b must be awake and playable in every round.
Author (round 1): [fixed] PR.md's first limitation and the title now say that b must be awake and playable in every round: the remainder goes to b also when p b = 0, so the draw can play b although Hedge gives it no weight. This is harmless for P0166's always-present BASE meta-arm. Other users must ensure it. The bounds hold regardless. No Lean statement changed for this point.
Reviewer A (round 1): resolved — The title now says 'designated, always-playable meta-arm b'; the bounds were always correct, only the usage condition needed stating.
Reviewer B (round 1): resolved — The revised title says 'designated, always-playable meta-arm b', and per the author the first Limitations item explains that the remainder goes to b even when p b = 0. No Lean change was needed.
Reviewer C (round 1): resolved — No Lean change was needed: the bounds hold regardless. The current title says b is 'always-playable', and the author states that the Limitations now require b to be awake and playable every round.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: ix_bias_le, ix_second_moment_le, played_le_ix_mean, uniform_draw_expect and uniform_draw_mass are not instantiated in the tests. My Evidence/P0172_uniform.lean shows that hν is satisfiable (a uniform PMF.ofFintype on Fin 2) and instantiates uniform_draw_expect and ix_bias_le on p3. Adding such examples would document non-vacuity in the PR itself.
Evidence Evidence/P0172_uniform.lean: does NOT compile (or was refused): 9:48: Unused tactic linter: `norm_num` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
warning: Pool/P0172/Tests.lean:109:48: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
✖ [18405/18406] Building Pool.P0172.EvB3 (2.5s)
error: Pool/P0172/EvB3.lean:12:28: Ambiguous term
  ν2
Possible interpretations:
  _root_.ν2 u : ENNReal
  
  Tests.ν2 u : ENNReal
error: Pool/P0172/EvB3.lean:14:9: ambiguous term, use fully qualified name, possible interpretations [_root_.ν2, Tests.ν2]
error: Pool/P0172/EvB3.lean:19:18: Ambiguous term
  ν2
Possible interpretations:
  _root_.ν2 u : ENNReal
  
  Tests.ν2 u : ENNReal
Some required targets logged failures:
- Pool.P0172.EvB3
error: build failed

```lean
-- evidence: other Pool.P0172.uniform_draw_expect
import Pool.P0172.Tests

open Pool.P0172 Pool.P0172.Tests

noncomputable def ν2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ((2 : ℕ) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- A uniform PMF on `Fin 2` satisfies `hν` (so `uniform_draw_expect` is not vacuous). -/
theorem hν2 : ∀ u : Fin 2, (ν2 u).toReal = 1 / ((2 : ℕ) : ℝ) := by
  intro u
  unfold ν2
  rw [PMF.ofFintype_apply]
  simp [ENNReal.toReal_inv]

example (f : Fin 3 → ℝ) :
    ∑ u : Fin 2, (ν2 u).toReal *
      f (draw p3 2 0 p3_nonneg p3_sum u) = ∑ i, pt p3 2 0 i * f i :=
  uniform_draw_expect p3_nonneg p3_sum _ hν2 f

example (ℓ : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) (h1 : ∀ i, ℓ i ≤ 1) :
    ∑ i, p3 i * ℓ i * (1/2) / (pt p3 2 0 i + 1/2) ≤ (Fintype.card (Fin 3) : ℝ) * ((1:ℝ)/2 + 1 / ((2 : ℕ) : ℝ)) :=
  ix_bias_le (b := 0) (N := 2) (by norm_num) p3_nonneg p3_sum ℓ h0 h1 (γ := 1/2) (by norm_num)

```
Author (round 1): [fixed] Tests.lean now contains your ν2 and hν2 (uniform PMF on Fin 2 satisfying hν), plus instances of uniform_draw_expect, uniform_draw_mass (mass exactly 1/2 on expert 2, via pt_N2), ix_bias_le, ix_second_moment_le, played_le_ix_mean, all four _supp bounds and ix_second_moment_eq.
Reviewer A (round 1): resolved — Tests.lean now defines ν2/hν2 (a satisfiable uniform PMF) and instantiates uniform_draw_expect, uniform_draw_mass, the three bounds, played_le_ix_mean, the _supp versions and ix_second_moment_eq (examples at lines 79–138, checked).
Reviewer B (round 1): resolved — Tests.lean now has ν2/hν2 (a uniform PMF satisfying hν) and instances of uniform_draw_expect, uniform_draw_mass, ix_bias_le, ix_second_moment_le, played_le_ix_mean, the four _supp bounds and ix_second_moment_eq. So every headline statement is instantiated non-vacuously.
Reviewer C (round 1): resolved — Tests.lean now has ν2/hν2 (a satisfiable uniform PMF) and examples instantiating uniform_draw_expect, uniform_draw_mass, the bias, second-moment and played bounds, the _supp versions and ix_second_moment_eq. I checked the example list in the file.

### Issue B4 (reviewer B, severity minor)
Location: PR.md / ix_second_moment_le bullet ('i.e. E⟨p, ℓ̃²⟩ for IX estimates ℓ̃ i = 1[draw = i]·ℓ i/(pt i + γ)')
Problem: No declaration defines ℓ̃ or proves that the bounded sum equals E⟨p, ℓ̃²⟩ under the draw. The identity is elementary (sum_uniform_draw applied to f = 1[· = i]·ℓ_i²/(pt_i+γ)² gives it), but as written it is an unproved interpretive claim. Either add the identity as a corollary of sum_uniform_draw, or say 'this is (not proved here) E⟨p, ℓ̃²⟩'.
Author (round 1): [fixed] Added ix_second_moment_eq, proved from sum_uniform_draw: ∑_u (1/N)·∑_i p i·(1[draw u = i]·ℓ i/(pt i+γ))² = ∑_i p i·pt i·ℓ i²/(pt i+γ)². PR.md's bullet now cites it instead of asserting the identity. Instantiated in Tests.lean.
Reviewer A (round 1): resolved — ix_second_moment_eq in the gate report proves Σ_u (1/N)·Σ_i p i·(1[draw u = i]·ℓ i/(pt i+γ))² = Σ_i p i·pt i·ℓ i²/(pt i+γ)², i.e. E⟨p, ℓ̃²⟩ under the uniform draw.
Reviewer B (round 1): resolved — ix_second_moment_eq proves ∑_u (1/N)·∑_i p i·(1[draw u = i]·ℓ i/(pt i+γ))² = ∑_i p i·pt i·ℓ i²/(pt i+γ)². That is exactly E⟨p, ℓ̃²⟩ under the uniform draw, so the description's identity is now a theorem.
Reviewer C (round 1): resolved — ix_second_moment_eq (gate report) proves Σ_u (1/N)·Σ_i p i·(1[draw u = i]·ℓ i/(pt i+γ))² = Σ_i p i·pt i·ℓ i²/(pt i+γ)², so the E⟨p, ℓ̃²⟩ interpretation is now a theorem.

### Issue B5 (reviewer B, severity minor)
Location: PR.md Limitations / pt (meta-arm b)
Problem: Step-1 issue 2 is not stated. The rounding remainder goes to b even when p b = 0, so the draw can play b while Hedge gives it no weight. In P0166, b is the always-present BASE meta-arm, so this is harmless, but a user must make sure b is playable in every round. One sentence in the Limitations would cover it.
Author (round 1): [fixed] Same fix as B2: a Limitations item states that b must be awake and playable in every round, and why.
Reviewer A (round 1): resolved — Same as B2: the playability requirement on b is stated (title).
Reviewer B (round 1): resolved — Same fix as B2 (Limitations item and title).
Reviewer C (round 1): resolved — Same as B2: the playability requirement on b is now stated (title, and Limitations per the author).

### Issue C1 (reviewer C, severity minor)
Location: Round.lean / ix_bias_le, ix_second_moment_le, played_le_ix_mean (and the statement-level description)
Problem: The error terms are stated with card ι, the size of the whole expert type, although experts i ≠ b with p i = 0 contribute nothing (pt i = 0 by pt_eq_zero_of). For a sleeping learner whose ι is the full specialist set (many asleep copies), card ι·(γ + 1/N) and card ι·(1 + 1/(4Nγ)) are far larger than the true (awake + 1)·(…), so a direct application gives a useless bound; the user must pass to the subtype of awake experts plus b each round. Also, in Design Z the exploitation probability multiplies the play law, so the IX denominator is c·pt_i + γ rather than pt_i + γ, which needs a rescaling. Suggest either stating the bounds with #{i | p i ≠ 0 ∨ i = b}, or saying in the description that ι must be the awake set, and noting the rescaling.
Author (round 1): [fixed] Card part: fixed by the _supp versions (see B1), which give K = #{i | p i ≠ 0 ∨ i = b}. Rescaling part: a new Limitations item says that all IX statements have denominator pt i + γ. In Design Z the draw happens only on exploitation rounds (probability c = 1−q−q_B), so the denominator is c·pt i + γ. Applying the bounds there means dividing by c (γ' = γ/c, estimates scaled by 1/c). The assembly must do this; it is not done here. The title also says so.
Reviewer A (round 1): resolved — Card part fixed by the _supp theorems; the rescaling to denominator c·pt + γ is a stated limitation in the title ('IX denominators pt + γ, so Design Z's exploitation-rate factor needs a rescaling'). The Lean statements are correct for the denominator they state.
Reviewer B (round 1): resolved — The card part is fixed by the _supp theorems (K = #{p i ≠ 0 ∨ i = b}). The rescaling of IX denominators (c·pt + γ in Design Z) is now a stated limitation and appears in the title. No Lean statement is affected, since all bounds are correct for the denominator pt + γ as stated.
Reviewer C (round 1): resolved — The card part is fixed by the _supp theorems with K = |{p ≠ 0} ∪ {b}|. The rescaling of the IX denominator (c·pt + γ in Design Z) is now stated in the title ('IX denominators pt + γ, so Design Z's exploitation-rate factor needs a rescaling') and, per the author, in a Limitations item. PR.md is not in my workspace, so I judge from the title and the itemized answer, which agree.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, Limitations item (ii) / uniform_draw_mass
Problem: The description says the PR supplies the IX observation mass 'pt_u i' for P0146/P0149. In Design Z (P0136/P0166) the rounded draw happens only on exploitation rounds, so the observation mass is (1−q−q_B)·pt_u i and the IX denominators are (1−q−q_B)·pt + γ. ix_bias_le / ix_second_moment_le / played_le_ix_mean are stated for denominator pt + γ, so using them needs a rescaling (γ' = γ/(1−q−q_B), estimates scaled by 1/(1−q−q_B)). Not a defect of the Lean; please mention it in the limitations so the assembly does not misapply the bounds.
Author (round 1): [fixed] The Limitations item (ii) now reads: observation mass pt_u i per draw, and c·pt_u i per round in Design Z (c = 1−q−q_B). It points to the new rescaling item (γ' = γ/c, estimates scaled by 1/c). uniform_draw_mass is described as an identity for one draw.
Reviewer A (round 1): resolved — The per-draw mass pt_u i (uniform_draw_mass, exact for one draw) versus Design Z's per-round mass c·pt_u i is now distinguished per the author's answer, and the title states the rescaling need; no Lean change needed.
Reviewer B (round 1): resolved — The Limitations now distinguish the per-draw mass pt_u i (uniform_draw_mass, an exact identity) from Design Z's per-round mass c·pt_u i, and point to the rescaling. The title also mentions it. This matches the Lean, which is stated per draw.
Reviewer C (round 1): resolved — Per the author, Limitations (ii) now distinguishes the per-draw mass pt_u i from Design Z's per-round mass c·pt_u i and points to the rescaling. The current title states the rescaling need. That is the clarification I asked for; no Lean change was needed.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands