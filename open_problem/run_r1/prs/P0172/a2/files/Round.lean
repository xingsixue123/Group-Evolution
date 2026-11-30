import Pool.Prelude

/-!
# Coin-realizable rounded draws (P0166's component C8)

A learner's play distribution `p` over a finite expert set `ι` (sum 1, nonnegative) is rounded down to
multiples of `1/N` on every expert other than a designated expert `b` (in P0166: the BASE meta-arm), and the
missing mass is put on `b`. The rounded law `pt` is exactly the law of `draw u` for a uniform coin
`u : Fin N` (inverse c.d.f. through `finSigmaFinEquiv`).

Main statements (all for `0 < N`, `p ≥ 0`, `∑ p = 1`):
* `sum_uniform_draw`: `∑ u, (1/N)·f (draw u) = ∑ i, pt i · f i` (exact law of the draw); `uniform_draw_expect`
  states the same with the weights `(ν u).toReal = 1/N` of any uniform `ν : PMF (Fin N)` (P0092's coin model).
* `pt_nonneg`, `sum_pt`: `pt` is a distribution; `pt_eq_zero_of`: experts with `p i = 0` (asleep) other than
  `b` get `pt i = 0`.
* `p_le_pt_add`: `p i ≤ pt i + 1/N` for every `i`.
* `played_loss_diff`: `|∑ pt ℓ − ∑ p ℓ| ≤ (card ι − 1)/N` for `ℓ ∈ [0,1]`.
* `ix_bias_le`: `∑ p i ℓ i γ/(pt i + γ) ≤ card ι · (γ + 1/N)` for `ℓ ∈ [0,1]`, `γ > 0`.
* `ix_second_moment_le`: `∑ p i · pt i · ℓ i ²/(pt i + γ)² ≤ card ι · (1 + 1/(4Nγ))`.
* `played_le_ix_mean`: `∑ pt ℓ ≤ ∑ p i · pt i ℓ i/(pt i + γ) + card ι·(γ + 2/N)`: the played (rounded) loss is
  at most the Hedge average of the IX means plus the rounding and IX-bias terms.
-/

namespace Pool.P0172

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Integer counts of the rounded law: `⌊N·p i⌋` off `b`, the remainder on `b`. -/
noncomputable def cnt (p : ι → ℝ) (N : ℕ) (b : ι) (i : ι) : ℕ :=
  if i = b then N - ∑ j ∈ univ.erase b, ⌊(N : ℝ) * p j⌋₊ else ⌊(N : ℝ) * p i⌋₊

/-- The rounded law `pt i = cnt i / N`. -/
noncomputable def pt (p : ι → ℝ) (N : ℕ) (b : ι) (i : ι) : ℝ := (cnt p N b i : ℝ) / N

section basic

variable {p : ι → ℝ} {N : ℕ} {b : ι}

theorem sum_floor_le (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ j ∈ univ.erase b, ⌊(N : ℝ) * p j⌋₊ ≤ N := by
  have h1 : ((∑ j ∈ univ.erase b, ⌊(N : ℝ) * p j⌋₊ : ℕ) : ℝ) ≤ N := by
    push_cast
    calc ∑ j ∈ univ.erase b, (⌊(N : ℝ) * p j⌋₊ : ℝ)
        ≤ ∑ j ∈ univ.erase b, (N : ℝ) * p j :=
          sum_le_sum fun j _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp j))
      _ = (N : ℝ) * ∑ j ∈ univ.erase b, p j := by rw [mul_sum]
      _ ≤ (N : ℝ) * ∑ j, p j :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => hp j)) (Nat.cast_nonneg _)
      _ = N := by rw [hsum, mul_one]
  exact_mod_cast h1

theorem sum_cnt (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : ∑ i, cnt p N b i = N := by
  rw [← add_sum_erase _ _ (mem_univ b)]
  have hrest : ∑ i ∈ univ.erase b, cnt p N b i = ∑ j ∈ univ.erase b, ⌊(N : ℝ) * p j⌋₊ :=
    sum_congr rfl fun i hi => by simp [cnt, ne_of_mem_erase hi]
  rw [hrest]
  have hb : cnt p N b b = N - ∑ j ∈ univ.erase b, ⌊(N : ℝ) * p j⌋₊ := by simp [cnt]
  rw [hb]
  have := sum_floor_le (b := b) (N := N) hp hsum
  omega

theorem pt_nonneg (i : ι) : 0 ≤ pt p N b i := by
  unfold pt; positivity

theorem sum_pt (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ i, pt p N b i = 1 := by
  unfold pt
  rw [← sum_div]
  have : ((∑ i, cnt p N b i : ℕ) : ℝ) = N := by rw [sum_cnt hp hsum]
  push_cast at this
  rw [this, div_self (by exact_mod_cast hN.ne')]

theorem pt_of_ne {i : ι} (hi : i ≠ b) : pt p N b i = (⌊(N : ℝ) * p i⌋₊ : ℝ) / N := by
  simp [pt, cnt, hi]

theorem pt_eq_zero_of {i : ι} (hi : i ≠ b) (h0 : p i = 0) : pt p N b i = 0 := by
  rw [pt_of_ne hi, h0]; simp

theorem pt_le_of_ne (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) {i : ι} (hi : i ≠ b) : pt p N b i ≤ p i := by
  rw [pt_of_ne hi, div_le_iff₀ (by exact_mod_cast hN)]
  calc (⌊(N : ℝ) * p i⌋₊ : ℝ) ≤ (N : ℝ) * p i :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp i))
    _ = p i * N := mul_comm _ _

theorem lt_pt_add_of_ne (hN : 0 < N) {i : ι} (hi : i ≠ b) : p i < pt p N b i + 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [pt_of_ne hi, ← add_div, lt_div_iff₀ hNr]
  have := Nat.lt_floor_add_one ((N : ℝ) * p i)
  linarith

theorem p_le_pt_b (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : p b ≤ pt p N b b := by
  have h1 := sum_pt (b := b) hN hp hsum
  rw [← add_sum_erase _ _ (mem_univ b)] at h1 hsum
  have : ∑ i ∈ univ.erase b, pt p N b i ≤ ∑ i ∈ univ.erase b, p i :=
    sum_le_sum fun i hi => pt_le_of_ne hN hp (ne_of_mem_erase hi)
  linarith

theorem p_le_pt_add (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (i : ι) :
    p i ≤ pt p N b i + 1 / N := by
  by_cases hi : i = b
  · subst hi
    have := p_le_pt_b (b := i) hN hp hsum
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · exact (lt_pt_add_of_ne hN hi).le

end basic

section draw

/-- The counts of `pt`, transported to `Fin (card ι)`. -/
noncomputable def cntF (p : ι → ℝ) (N : ℕ) (b : ι) (k : Fin (Fintype.card ι)) : ℕ :=
  cnt p N b ((Fintype.equivFin ι).symm k)

theorem sum_cntF {p : ι → ℝ} {N : ℕ} {b : ι} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ k, cntF p N b k = N := by
  unfold cntF
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => cnt p N b i)]
  exact sum_cnt hp hsum

/-- Inverse c.d.f. draw from the rounded law with a coin `u : Fin N`. -/
noncomputable def draw (p : ι → ℝ) (N : ℕ) (b : ι) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u : Fin N) : ι :=
  (Fintype.equivFin ι).symm
    (finSigmaFinEquiv.symm (Fin.cast (sum_cntF (b := b) hp hsum).symm u)).1

/-- The draw has law `cnt / N`: summing any `f` over all coins counts each expert `cnt` times. -/
theorem sum_draw_eq {p : ι → ℝ} {N : ℕ} {b : ι} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {M : Type} [AddCommMonoid M] (f : ι → M) :
    ∑ u : Fin N, f (draw p N b hp hsum u) = ∑ i, cnt p N b i • f i := by
  unfold draw
  set e := (finSigmaFinEquiv (n := cntF p N b)).symm
  set c : Fin N ≃ Fin (∑ k, cntF p N b k) := finCongr (sum_cntF (b := b) hp hsum).symm
  have h1 : ∑ u : Fin N, f ((Fintype.equivFin ι).symm (e (Fin.cast (sum_cntF (b := b) hp hsum).symm u)).1)
      = ∑ x : (Σ k, Fin (cntF p N b k)), f ((Fintype.equivFin ι).symm x.1) := by
    rw [← Equiv.sum_comp (c.trans e) (fun x : (Σ k, Fin (cntF p N b k)) => f ((Fintype.equivFin ι).symm x.1))]
    rfl
  rw [h1, Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin]
  unfold cntF
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => cnt p N b i • f i)

/-- **Exact law of the draw**: under a uniform coin on `Fin N` the draw has law `pt`. -/
theorem sum_uniform_draw {p : ι → ℝ} {N : ℕ} {b : ι} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (f : ι → ℝ) :
    ∑ u : Fin N, (1 / (N : ℝ)) * f (draw p N b hp hsum u) = ∑ i, pt p N b i * f i := by
  rw [← mul_sum, sum_draw_eq hp hsum f, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [nsmul_eq_mul, pt]
  ring

/-- The same with P0092's coin weights `(ν u).toReal` for any uniform `ν : PMF (Fin N)`. -/
theorem uniform_draw_expect {p : ι → ℝ} {N : ℕ} {b : ι} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ν : PMF (Fin N)) (hν : ∀ u, (ν u).toReal = 1 / N) (f : ι → ℝ) :
    ∑ u : Fin N, (ν u).toReal * f (draw p N b hp hsum u) = ∑ i, pt p N b i * f i := by
  rw [← sum_uniform_draw hp hsum f]
  exact sum_congr rfl fun u _ => by rw [hν u]

/-- The observation mass of "the draw is expert `i`" is `pt i` (the IX denominator of P0146/P0149). -/
theorem uniform_draw_mass {p : ι → ℝ} {N : ℕ} {b : ι} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ν : PMF (Fin N)) (hν : ∀ u, (ν u).toReal = 1 / N) (i : ι) :
    ∑ u : Fin N, (ν u).toReal *
        (if draw p N b hp hsum u = i then (1 : ℝ) else 0) = pt p N b i := by
  rw [uniform_draw_expect hp hsum ν hν (fun j => if j = i then (1 : ℝ) else 0)]
  simp

end draw

section bounds

variable {p : ι → ℝ} {N : ℕ} {b : ι}

/-- The rounding changes the played loss by at most `(card ι − 1)/N`. -/
theorem played_loss_diff (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    |∑ i, pt p N b i * ℓ i - ∑ i, p i * ℓ i| ≤ ((Fintype.card ι : ℝ) - 1) / N := by
  have hpt := sum_pt (b := b) hN hp hsum
  rw [← add_sum_erase _ _ (mem_univ b)] at hpt hsum
  -- the identity ∑ (pt − p) ℓ = ∑_{i ≠ b} (p i − pt i)(ℓ b − ℓ i)
  have hid : ∑ i, pt p N b i * ℓ i - ∑ i, p i * ℓ i
      = ∑ i ∈ univ.erase b, (p i - pt p N b i) * (ℓ b - ℓ i) := by
    rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ (fun i => p i * ℓ i) (mem_univ b)]
    have e1 : pt p N b b = 1 - ∑ i ∈ univ.erase b, pt p N b i := by linarith
    have e2 : p b = 1 - ∑ i ∈ univ.erase b, p i := by linarith
    rw [e1, e2]
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hid]
  have hcard : ((univ.erase b).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ b), card_univ]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b⟩
    push_cast [this]; ring
  calc |∑ i ∈ univ.erase b, (p i - pt p N b i) * (ℓ b - ℓ i)|
      ≤ ∑ i ∈ univ.erase b, |(p i - pt p N b i) * (ℓ b - ℓ i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ univ.erase b, (1 / (N : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        have hne := ne_of_mem_erase hi
        have h1 := pt_le_of_ne hN hp hne
        have h2 := lt_pt_add_of_ne (p := p) hN hne
        rw [abs_mul]
        have ha : |p i - pt p N b i| ≤ 1 / N := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have hb : |ℓ b - ℓ i| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hℓ0 b, hℓ1 b, hℓ0 i, hℓ1 i]
        calc |p i - pt p N b i| * |ℓ b - ℓ i| ≤ (1 / N) * 1 :=
              mul_le_mul ha hb (abs_nonneg _) (by positivity)
          _ = 1 / N := mul_one _
    _ = ((Fintype.card ι : ℝ) - 1) / N := by
        rw [sum_const, nsmul_eq_mul, hcard]; ring

/-- One term of the IX bias: `(pt + 1/N)·γ/(pt + γ) ≤ γ + 1/N`. -/
theorem bias_term_le {a γ : ℝ} (N : ℕ) (ha : 0 ≤ a) (hγ : 0 < γ) :
    (a + 1 / N) * γ / (a + γ) ≤ γ + 1 / N := by
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  have hpos : 0 < a + γ := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg ha hN, mul_nonneg ha hγ.le]

/-- **IX bias** of the rounded draw: `∑ p i ℓ i γ/(pt i + γ) ≤ card ι·(γ + 1/N)`. -/
theorem ix_bias_le (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * ℓ i * γ / (pt p N b i + γ) ≤ (Fintype.card ι : ℝ) * (γ + 1 / N) := by
  calc ∑ i, p i * ℓ i * γ / (pt p N b i + γ)
      ≤ ∑ i, (pt p N b i + 1 / N) * γ / (pt p N b i + γ) := by
        refine sum_le_sum fun i _ => ?_
        have hpos : 0 < pt p N b i + γ := by linarith [pt_nonneg (p := p) (N := N) (b := b) i]
        gcongr
        calc p i * ℓ i ≤ p i * 1 := mul_le_mul_of_nonneg_left (hℓ1 i) (hp i)
          _ = p i := mul_one _
          _ ≤ pt p N b i + 1 / N := p_le_pt_add hN hp hsum i
    _ ≤ ∑ _i : ι, (γ + 1 / N) := sum_le_sum fun i _ => bias_term_le N (pt_nonneg i) hγ
    _ = (Fintype.card ι : ℝ) * (γ + 1 / N) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- One term of the second moment: `(a + 1/N)·a/(a+γ)² ≤ 1 + 1/(4Nγ)`. -/
theorem moment_term_le {a γ : ℝ} (N : ℕ) (ha : 0 ≤ a) (hγ : 0 < γ) :
    (a + 1 / N) * a / (a + γ) ^ 2 ≤ 1 + 1 / (4 * N * γ) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp only [Nat.cast_zero, div_zero, add_zero, mul_zero, zero_mul]
    have hpos : 0 < (a + γ) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg ha hγ.le, sq_nonneg γ]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hpos : 0 < a + γ := by linarith
    have h1 : a * a / (a + γ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [mul_nonneg ha hγ.le, sq_nonneg γ]
    have h2 : a / (a + γ) ^ 2 ≤ 1 / (4 * γ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a - γ)]
    have h3 : (1 / (N : ℝ)) * (a / (a + γ) ^ 2) ≤ (1 / N) * (1 / (4 * γ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (a + 1 / N) * a / (a + γ) ^ 2 = a * a / (a + γ) ^ 2 + (1 / (N : ℝ)) * (a / (a + γ) ^ 2) := by
      ring
    have h5 : (1 / (N : ℝ)) * (1 / (4 * γ)) = 1 / (4 * N * γ) := by
      field_simp
    linarith

/-- **Second moment** of the IX estimates under the rounded draw, weighted by Hedge's `p`:
`∑ p i · pt i · ℓ i²/(pt i + γ)² ≤ card ι · (1 + 1/(4Nγ))`. -/
theorem ix_second_moment_le (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * pt p N b i * ℓ i ^ 2 / (pt p N b i + γ) ^ 2
      ≤ (Fintype.card ι : ℝ) * (1 + 1 / (4 * N * γ)) := by
  calc ∑ i, p i * pt p N b i * ℓ i ^ 2 / (pt p N b i + γ) ^ 2
      ≤ ∑ i, (pt p N b i + 1 / N) * pt p N b i / (pt p N b i + γ) ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        have h0 := pt_nonneg (p := p) (N := N) (b := b) i
        have hpos : 0 < (pt p N b i + γ) ^ 2 := by positivity
        have hl2 : ℓ i ^ 2 ≤ 1 := by nlinarith [hℓ0 i, hℓ1 i]
        refine div_le_div_of_nonneg_right ?_ hpos.le
        calc p i * pt p N b i * ℓ i ^ 2 ≤ p i * pt p N b i * 1 :=
              mul_le_mul_of_nonneg_left hl2 (mul_nonneg (hp i) h0)
          _ = p i * pt p N b i := mul_one _
          _ ≤ (pt p N b i + 1 / N) * pt p N b i :=
              mul_le_mul_of_nonneg_right (p_le_pt_add hN hp hsum i) h0
    _ ≤ ∑ _i : ι, (1 + 1 / (4 * N * γ)) := sum_le_sum fun i _ => moment_term_le N (pt_nonneg i) hγ
    _ = (Fintype.card ι : ℝ) * (1 + 1 / (4 * N * γ)) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The IX bias identity: `∑ p ℓ = ∑ p i·pt i ℓ i/(pt i + γ) + ∑ p i ℓ i γ/(pt i + γ)`. -/
theorem ix_mean_split (ℓ : ι → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * ℓ i = ∑ i, p i * (pt p N b i * ℓ i / (pt p N b i + γ))
      + ∑ i, p i * ℓ i * γ / (pt p N b i + γ) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hpos : 0 < pt p N b i + γ := by linarith [pt_nonneg (p := p) (N := N) (b := b) i]
  field_simp

/-- **Played loss vs. IX means.** The rounded draw's expected loss is at most the Hedge (`p`) average of
the IX means `pt i ℓ i/(pt i + γ)` plus `card ι·(γ + 2/N)`. -/
theorem played_le_ix_mean (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, pt p N b i * ℓ i ≤ ∑ i, p i * (pt p N b i * ℓ i / (pt p N b i + γ))
      + (Fintype.card ι : ℝ) * (γ + 2 / N) := by
  have h1 := played_loss_diff (b := b) hN hp hsum ℓ hℓ0 hℓ1
  have h2 := ix_bias_le (b := b) hN hp hsum ℓ hℓ0 hℓ1 hγ
  have h3 := ix_mean_split (p := p) (N := N) (b := b) ℓ hγ
  have h4 : ((Fintype.card ι : ℝ) - 1) / N ≤ (Fintype.card ι : ℝ) * (1 / N) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 := (abs_le.mp h1).2
  have h6 : (Fintype.card ι : ℝ) * (γ + 2 / N)
      = (Fintype.card ι : ℝ) * (γ + 1 / N) + (Fintype.card ι : ℝ) * (1 / N) := by ring
  linarith

/-! ### Sharper forms: only the support of `p` and the meta-arm `b` count

Every term of the error sums with `p i = 0` and `i ≠ b` vanishes (`pt_eq_zero_of`). So `card ι` can be
replaced by the size of `suppB p b = {i | p i ≠ 0} ∪ {b}`. For a sleeping learner indexed by a large global
set of copies, this is the number of awake copies plus the meta-arm. -/

/-- The support of `p` together with the meta-arm `b`. -/
noncomputable def suppB (p : ι → ℝ) (b : ι) : Finset ι := univ.filter (fun i => p i ≠ 0 ∨ i = b)

theorem mem_suppB_b : b ∈ suppB p b := by simp [suppB]

/-- A sum over a finset `s` whose terms vanish where `p = 0` and are `≤ c` is at most
`card (s ∩ {p ≠ 0}) · c`. -/
theorem sum_le_card_filter {s : Finset ι} (g : ι → ℝ) (c : ℝ)
    (hg0 : ∀ i ∈ s, p i = 0 → g i = 0) (hgc : ∀ i ∈ s, g i ≤ c) :
    ∑ i ∈ s, g i ≤ ((s.filter (fun i => p i ≠ 0)).card : ℝ) * c := by
  rw [← sum_filter_of_ne (p := fun i => p i ≠ 0) (fun i hi hne => fun h0 => hne (hg0 i hi h0))]
  calc ∑ i ∈ s.filter (fun i => p i ≠ 0), g i ≤ ∑ _i ∈ s.filter (fun i => p i ≠ 0), c :=
        sum_le_sum fun i hi => hgc i (mem_filter.1 hi).1
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem card_filter_le_suppB :
    ((univ.filter (fun i => p i ≠ 0)).card : ℝ) ≤ ((suppB p b).card : ℝ) := by
  exact_mod_cast card_le_card (fun i hi => by simp [suppB] at hi ⊢; exact Or.inl hi)

theorem card_erase_filter_le_suppB :
    (((univ.erase b).filter (fun i => p i ≠ 0)).card : ℝ) ≤ ((suppB p b).card : ℝ) - 1 := by
  have hsub : (univ.erase b).filter (fun i => p i ≠ 0) ⊆ (suppB p b).erase b := by
    intro i hi
    simp only [mem_filter, mem_erase, mem_univ, and_true] at hi
    simp [suppB, hi.1, hi.2]
  have h1 := card_le_card hsub
  rw [card_erase_of_mem mem_suppB_b] at h1
  have h2 : 1 ≤ (suppB p b).card := card_pos.2 ⟨b, mem_suppB_b⟩
  have : (((univ.erase b).filter (fun i => p i ≠ 0)).card : ℝ) ≤ (((suppB p b).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [Nat.cast_sub h2] at this
  simpa using this

/-- `played_loss_diff` with `card ι` replaced by `card (suppB p b)`. -/
theorem played_loss_diff_supp (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) :
    |∑ i, pt p N b i * ℓ i - ∑ i, p i * ℓ i| ≤ (((suppB p b).card : ℝ) - 1) / N := by
  have hpt := sum_pt (b := b) hN hp hsum
  have hsum' := hsum
  rw [← add_sum_erase _ _ (mem_univ b)] at hpt hsum'
  have hid : ∑ i, pt p N b i * ℓ i - ∑ i, p i * ℓ i
      = ∑ i ∈ univ.erase b, (p i - pt p N b i) * (ℓ b - ℓ i) := by
    rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ (fun i => p i * ℓ i) (mem_univ b)]
    have e1 : pt p N b b = 1 - ∑ i ∈ univ.erase b, pt p N b i := by linarith
    have e2 : p b = 1 - ∑ i ∈ univ.erase b, p i := by linarith
    rw [e1, e2]
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hid]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc |∑ i ∈ univ.erase b, (p i - pt p N b i) * (ℓ b - ℓ i)|
      ≤ ∑ i ∈ univ.erase b, |(p i - pt p N b i) * (ℓ b - ℓ i)| := abs_sum_le_sum_abs _ _
    _ ≤ (((univ.erase b).filter (fun i => p i ≠ 0)).card : ℝ) * (1 / N) := by
        refine sum_le_card_filter _ _ (fun i hi h0 => ?_) (fun i hi => ?_)
        · rw [pt_eq_zero_of (ne_of_mem_erase hi) h0, h0]; simp
        · have hne := ne_of_mem_erase hi
          have h1 := pt_le_of_ne hN hp hne
          have h2 := lt_pt_add_of_ne (p := p) hN hne
          rw [abs_mul]
          have ha : |p i - pt p N b i| ≤ 1 / N := by
            rw [abs_of_nonneg (by linarith)]; linarith
          have hb : |ℓ b - ℓ i| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hℓ0 b, hℓ1 b, hℓ0 i, hℓ1 i]
          calc |p i - pt p N b i| * |ℓ b - ℓ i| ≤ (1 / N) * 1 :=
                mul_le_mul ha hb (abs_nonneg _) (by positivity)
            _ = 1 / N := mul_one _
    _ ≤ (((suppB p b).card : ℝ) - 1) * (1 / N) :=
        mul_le_mul_of_nonneg_right card_erase_filter_le_suppB (by positivity)
    _ = (((suppB p b).card : ℝ) - 1) / N := by ring

/-- `ix_bias_le` with `card ι` replaced by `card (suppB p b)`. -/
theorem ix_bias_le_supp (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * ℓ i * γ / (pt p N b i + γ) ≤ ((suppB p b).card : ℝ) * (γ + 1 / N) := by
  have hc : 0 ≤ γ + 1 / N := by positivity
  calc ∑ i, p i * ℓ i * γ / (pt p N b i + γ)
      ≤ ((univ.filter (fun i => p i ≠ 0)).card : ℝ) * (γ + 1 / N) := by
        refine sum_le_card_filter _ _ (fun i _ h0 => by rw [h0]; simp) (fun i _ => ?_)
        have hpos : 0 < pt p N b i + γ := by linarith [pt_nonneg (p := p) (N := N) (b := b) i]
        calc p i * ℓ i * γ / (pt p N b i + γ)
            ≤ (pt p N b i + 1 / N) * γ / (pt p N b i + γ) := by
              gcongr
              calc p i * ℓ i ≤ p i * 1 := mul_le_mul_of_nonneg_left (hℓ1 i) (hp i)
                _ = p i := mul_one _
                _ ≤ pt p N b i + 1 / N := p_le_pt_add hN hp hsum i
          _ ≤ γ + 1 / N := bias_term_le N (pt_nonneg i) hγ
    _ ≤ ((suppB p b).card : ℝ) * (γ + 1 / N) :=
        mul_le_mul_of_nonneg_right card_filter_le_suppB hc

/-- `ix_second_moment_le` with `card ι` replaced by `card (suppB p b)`. -/
theorem ix_second_moment_le_supp (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (ℓ : ι → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, p i * pt p N b i * ℓ i ^ 2 / (pt p N b i + γ) ^ 2
      ≤ ((suppB p b).card : ℝ) * (1 + 1 / (4 * N * γ)) := by
  have hc : 0 ≤ 1 + 1 / (4 * N * γ) := by positivity
  calc ∑ i, p i * pt p N b i * ℓ i ^ 2 / (pt p N b i + γ) ^ 2
      ≤ ((univ.filter (fun i => p i ≠ 0)).card : ℝ) * (1 + 1 / (4 * N * γ)) := by
        refine sum_le_card_filter _ _ (fun i _ h0 => by rw [h0]; simp) (fun i _ => ?_)
        have h0 := pt_nonneg (p := p) (N := N) (b := b) i
        have hpos : 0 < (pt p N b i + γ) ^ 2 := by positivity
        have hl2 : ℓ i ^ 2 ≤ 1 := by nlinarith [hℓ0 i, hℓ1 i]
        calc p i * pt p N b i * ℓ i ^ 2 / (pt p N b i + γ) ^ 2
            ≤ (pt p N b i + 1 / N) * pt p N b i / (pt p N b i + γ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ hpos.le
              calc p i * pt p N b i * ℓ i ^ 2 ≤ p i * pt p N b i * 1 :=
                    mul_le_mul_of_nonneg_left hl2 (mul_nonneg (hp i) h0)
                _ = p i * pt p N b i := mul_one _
                _ ≤ (pt p N b i + 1 / N) * pt p N b i :=
                    mul_le_mul_of_nonneg_right (p_le_pt_add hN hp hsum i) h0
          _ ≤ 1 + 1 / (4 * N * γ) := moment_term_le N h0 hγ
    _ ≤ ((suppB p b).card : ℝ) * (1 + 1 / (4 * N * γ)) :=
        mul_le_mul_of_nonneg_right card_filter_le_suppB hc

/-- `played_le_ix_mean` with `card ι` replaced by `card (suppB p b)`. -/
theorem played_le_ix_mean_supp (hN : 0 < N) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ)
    (hℓ0 : ∀ i, 0 ≤ ℓ i) (hℓ1 : ∀ i, ℓ i ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i, pt p N b i * ℓ i ≤ ∑ i, p i * (pt p N b i * ℓ i / (pt p N b i + γ))
      + ((suppB p b).card : ℝ) * (γ + 2 / N) := by
  have h1 := played_loss_diff_supp (b := b) hN hp hsum ℓ hℓ0 hℓ1
  have h2 := ix_bias_le_supp (b := b) hN hp hsum ℓ hℓ0 hℓ1 hγ
  have h3 := ix_mean_split (p := p) (N := N) (b := b) ℓ hγ
  have h4 : (((suppB p b).card : ℝ) - 1) / N ≤ ((suppB p b).card : ℝ) * (1 / N) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 := (abs_le.mp h1).2
  have h6 : ((suppB p b).card : ℝ) * (γ + 2 / N)
      = ((suppB p b).card : ℝ) * (γ + 1 / N) + ((suppB p b).card : ℝ) * (1 / N) := by ring
  linarith

/-- The bounded second-moment sum IS the expected Hedge-weighted square of the IX estimates under the
uniform draw: with `ℓ̃ u i = 1[draw u = i]·ℓ i/(pt i + γ)`,
`∑_u (1/N)·∑_i p i·(ℓ̃ u i)² = ∑_i p i·pt i·ℓ i²/(pt i + γ)²`. -/
theorem ix_second_moment_eq (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ℓ : ι → ℝ) (γ : ℝ) :
    ∑ u : Fin N, (1 / (N : ℝ)) * ∑ i, p i *
        ((if draw p N b hp hsum u = i then ℓ i / (pt p N b i + γ) else 0)) ^ 2
      = ∑ i, p i * pt p N b i * ℓ i ^ 2 / (pt p N b i + γ) ^ 2 := by
  rw [sum_uniform_draw (N := N) (b := b) hp hsum
    (fun j => ∑ i, p i * ((if j = i then ℓ i / (pt p N b i + γ) else 0)) ^ 2)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp)]
  simp only [if_true]
  rw [div_pow]
  ring

end bounds

end Pool.P0172
