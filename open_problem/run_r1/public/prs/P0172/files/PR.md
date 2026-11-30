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
