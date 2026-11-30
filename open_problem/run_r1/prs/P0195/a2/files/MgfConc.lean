import Pool.P0158.FreedV
import Pool.P0149.IXValue
import Pool.P0023.Concentration

/-!
# Interval-uniform bounds from an exponential-moment hypothesis, and units made of independent rounds

P0158's `IncrV` asks for a bound `r s` on each increment. When one step of the coin model is a UNIT of `B`
independent rounds (P0176/P0191's `dzRun`: a unit's coin is `Fin B → RT`), the only per-step bound is `B·(1/x)`,
although each round's contribution is at most `1/x`. That range enters the width as `2ρL` and is too large for
P0150's thread-dependent rates (P0191, review). Here the range is replaced by an exponential-moment hypothesis that
a sum of independent rounds satisfies with the ROUND range:

* `MgfUp ν D r v`: `E[exp(κ·D)] ≤ exp(κ²·v s)` for every `κ ∈ (0, 1/r s]` (conditionally on the past).
* `interval_tail_mgf`: for `b ≤ T`, the gated sum over `[a, b)` is `≥ widV(Σ_{[a,b)} v, ρ, L)` with probability
  `≤ e^{−L}` whenever `r ≤ ρ` on `[a, b)`.
* `prob_not_goodV_mgf`: P0158's two-sided good event `GoodV` (unchanged definition) fails with probability
  `≤ 2(T+1)²e^{−L}` under `MgfUp` for `D` and for `−D`.
* `prod_mgf`: for `B` independent rounds with weights `w` and per-round terms `g t` that are centred and `≤ r`,
  `E[exp(κ·Σ_t g t)] ≤ exp(κ²·Σ_t E[(g t)²])` for `κ·r ≤ 1` — the hypothesis of `MgfUp` with the round range.
-/

open Finset Real

namespace Pool.P0195

open Pool.P0092 Pool.P0139 Pool.P0158 Pool.P0149

variable {Z : Type} [Fintype Z] (ν : PMF Z)

/-- Exponential-moment hypothesis with clock-determined range `r` and variance proxy `v`. -/
def MgfUp (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) (r v : ℕ → ℝ) : Prop :=
  ∀ s (ω : Fin s → Z) (κ : ℝ), 0 < κ → κ * r s ≤ 1 →
    ∑ z, (ν z).toReal * exp (κ * D s (Fin.snoc ω z)) ≤ exp (κ ^ 2 * v s)

omit [Fintype Z] in
/-- The compensated increment's running sum. -/
theorem runSum_comp (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) (v : ℕ → ℝ) (gate : (s : ℕ) → (Fin s → Z) → Bool)
    (a b : ℕ) (κ : ℝ) :
    ∀ t (ω : Fin t → Z),
      runSum (gD (fun s ω => if a ≤ s ∧ s < b then κ * D s ω - κ ^ 2 * v s else 0) gate a b) t ω =
        κ * runSum (gD D gate a b) t ω - κ ^ 2 * runSum (gD (fun s _ => v s) gate a b) t ω
  | 0, _ => by simp [runSum]
  | t + 1, ω => by
    simp only [runSum]
    rw [runSum_comp D v gate a b κ t (Fin.init ω)]
    simp only [gD]
    split_ifs with h1 h2 <;> first | ring1 | (exfalso; exact h2 ⟨h1.1, h1.2.1⟩)

omit [Fintype Z] in
/-- The gated running sum of a nonnegative deterministic `v` over `[a, b)` is at most `Σ_{[a,b)} v`. -/
theorem runSum_gD_det_le (v : ℕ → ℝ) (hv : ∀ s, 0 ≤ v s) (gate : (s : ℕ) → (Fin s → Z) → Bool) (a b : ℕ) :
    ∀ t (ω : Fin t → Z), runSum (gD (fun s _ => v s) gate a b) t ω ≤
      ∑ s ∈ Ico a b, if s < t then v s else 0
  | 0, _ => by simp [runSum]
  | t + 1, ω => by
    simp only [runSum]
    have ih := runSum_gD_det_le v hv gate a b t (Fin.init ω)
    have hsplit : (∑ s ∈ Ico a b, if s < t + 1 then v s else 0) =
        (∑ s ∈ Ico a b, if s < t then v s else 0) + (if t ∈ Ico a b then v t else 0) := by
      rw [← Finset.sum_ite_eq' (Ico a b) t (fun _ => v t), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : s < t
      · simp [h1, show s < t + 1 by omega, show s ≠ t by omega]
      · by_cases h2 : s = t
        · subst h2; simp
        · simp [h1, h2, show ¬ s < t + 1 by omega]
    rw [hsplit]
    simp only [gD]
    split_ifs with h1 h2
    · linarith
    · exact absurd (Finset.mem_Ico.2 ⟨h1.1, h1.2.1⟩) h2
    · linarith [hv t]
    · linarith

/-- **One interval** under the exponential-moment hypothesis. -/
theorem interval_tail_mgf (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) (gate : (s : ℕ) → (Fin s → Z) → Bool)
    {r v : ℕ → ℝ} (hD : MgfUp ν D r v) (hv : ∀ s, 0 ≤ v s) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    {a b T : ℕ} (hbT : b ≤ T) (hr : ∀ s, a ≤ s → s < b → r s ≤ ρ) :
    probGe ν T (runSum (gD D gate a b) T) (widV (∑ s ∈ Ico a b, v s) ρ L) ≤ exp (-L) := by
  have hV0 : 0 ≤ ∑ s ∈ Ico a b, v s := Finset.sum_nonneg fun s _ => hv s
  obtain ⟨κ, hκ0, hκρ, hκw⟩ := tuneV hV0 hρ hL
  set D' : (s : ℕ) → (Fin (s + 1) → Z) → ℝ := fun s ω => if a ≤ s ∧ s < b then κ * D s ω - κ ^ 2 * v s else 0
    with hD'
  have hstep : ∀ s (ω' : Fin s → Z), ∑ z, (ν z).toReal * exp (1 * D' s (Fin.snoc ω' z)) ≤ 1 := by
    intro s ω'
    by_cases hs : a ≤ s ∧ s < b
    · have hκr : κ * r s ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hr s hs.1 hs.2) hκ0.le).trans hκρ
      have h := hD s ω' κ hκ0 hκr
      calc ∑ z, (ν z).toReal * exp (1 * D' s (Fin.snoc ω' z))
          = exp (-(κ ^ 2 * v s)) * ∑ z, (ν z).toReal * exp (κ * D s (Fin.snoc ω' z)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp only [hD', if_pos hs, one_mul]
            rw [sub_eq_add_neg, exp_add]; ring
        _ ≤ exp (-(κ ^ 2 * v s)) * exp (κ ^ 2 * v s) :=
            mul_le_mul_of_nonneg_left h (exp_pos _).le
        _ = 1 := by rw [← exp_add]; simp
    · simp only [hD', if_neg hs, mul_zero, exp_zero, mul_one]
      exact (sum_toReal_one ν).le
  have htail := tail_of_step ν D' one_pos hstep gate a b T L
  refine le_trans (probGe_mono ν (fun ω h => ?_)) htail
  rw [div_one, runSum_comp D v gate a b κ T ω]
  have hle := runSum_gD_det_le v hv gate a b T ω
  have hfull : (∑ s ∈ Ico a b, if s < T then v s else 0) = ∑ s ∈ Ico a b, v s :=
    Finset.sum_congr rfl fun s hs => if_pos (by have := (Finset.mem_Ico.1 hs).2; omega)
  rw [hfull] at hle
  have h1 : κ * widV (∑ s ∈ Ico a b, v s) ρ L ≤ κ * runSum (gD D gate a b) T ω :=
    mul_le_mul_of_nonneg_left h hκ0.le
  have h2 : κ ^ 2 * runSum (gD (fun s _ => v s) gate a b) T ω ≤ κ ^ 2 * ∑ s ∈ Ico a b, v s :=
    mul_le_mul_of_nonneg_left hle (sq_nonneg κ)
  have h3 : κ * (κ * (∑ s ∈ Ico a b, v s) + L / κ) ≤ κ * widV (∑ s ∈ Ico a b, v s) ρ L :=
    mul_le_mul_of_nonneg_left hκw hκ0.le
  have h4 : κ * (κ * (∑ s ∈ Ico a b, v s) + L / κ) = κ ^ 2 * (∑ s ∈ Ico a b, v s) + L := by
    field_simp
  linarith

/-- The lower tail, from the exponential-moment hypothesis for `−D`. -/
theorem interval_tail_neg_mgf (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) (gate : (s : ℕ) → (Fin s → Z) → Bool)
    {r v : ℕ → ℝ} (hD : MgfUp ν (fun s ω => -D s ω) r v) (hv : ∀ s, 0 ≤ v s) {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 0 < L) {a b T : ℕ} (hbT : b ≤ T) (hr : ∀ s, a ≤ s → s < b → r s ≤ ρ) :
    probGe ν T (fun ω => -runSum (gD D gate a b) T ω) (widV (∑ s ∈ Ico a b, v s) ρ L) ≤ exp (-L) := by
  have h := interval_tail_mgf ν (fun s ω => -D s ω) gate hD hv hρ hL hbT hr
  rw [gD_negV] at h
  refine le_trans (le_of_eq ?_) h
  unfold probGe
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Pool.P0115.runSum_neg]

open Classical in
/-- **Union bound**: P0158's two-sided good event fails at the horizon with probability `≤ 2(T+1)²e^{−L}` under the
exponential-moment hypotheses for `D` and `−D`. -/
theorem prob_not_goodV_mgf (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) (gate : (s : ℕ) → (Fin s → Z) → Bool)
    {r v : ℕ → ℝ} (hD : MgfUp ν D r v) (hDn : MgfUp ν (fun s ω => -D s ω) r v)
    (hv : ∀ s, 0 ≤ v s) (ρ : ℕ → ℕ → ℝ) (hρ : ∀ a b, 0 < ρ a b) (hr : ∀ a b s, a ≤ s → s < b → r s ≤ ρ a b)
    {L : ℝ} (hL : 0 < L) (T : ℕ) :
    (∑ ω : Fin T → Z, wgt ν ω * if GoodV D gate v ρ L T ω then (0 : ℝ) else 1) ≤
      2 * ((T : ℝ) + 1) ^ 2 * exp (-L) := by
  set I : Finset ((ℕ × ℕ) × Bool) :=
    (((Finset.range (T + 1)) ×ˢ (Finset.range (T + 1))).filter (fun p => p.1 ≤ p.2)) ×ˢ Finset.univ with hI
  let f : (ℕ × ℕ) × Bool → (Fin T → Z) → ℝ := fun i ω =>
    (if i.2 then runSum (gD D gate i.1.1 i.1.2) T ω else -runSum (gD D gate i.1.1 i.1.2) T ω) -
      widV (∑ s ∈ Ico i.1.1 i.1.2, v s) (ρ i.1.1 i.1.2) L
  have hstep : (∑ ω : Fin T → Z, wgt ν ω * if GoodV D gate v ρ L T ω then (0 : ℝ) else 1) ≤
      ∑ ω : Fin T → Z, wgt ν ω * if ∃ i ∈ I, (0 : ℝ) ≤ f i ω then 1 else 0 := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (wgt_nonneg ν ω)
    by_cases hg : GoodV D gate v ρ L T ω
    · rw [if_pos hg]; split_ifs <;> norm_num
    by_cases hex : ∃ i ∈ I, (0 : ℝ) ≤ f i ω
    · rw [if_neg hg, if_pos hex]
    · exfalso
      apply hex
      simp only [GoodV, not_forall, not_lt] at hg
      obtain ⟨a, b, hab, hbT, hw⟩ := hg
      rcases le_abs'.mp hw with h1 | h1
      · refine ⟨((a, b), false), ?_, ?_⟩
        · simp only [hI, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true]
          omega
        · simp only [f, Bool.false_eq_true, ↓reduceIte]; linarith
      · refine ⟨((a, b), true), ?_, ?_⟩
        · simp only [hI, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true]
          omega
        · simp only [f, ↓reduceIte]; linarith
  refine le_trans hstep (le_trans (probGe_exists_le ν I f 0) ?_)
  have hone : ∀ i ∈ I, probGe ν T (f i) 0 ≤ exp (-L) := by
    intro i hi
    simp only [hI, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hi
    rcases i with ⟨⟨a, b⟩, sgn⟩
    have hbT : b ≤ T := by simp only at hi; omega
    cases sgn
    · refine le_trans (probGe_mono ν (fun ω h => ?_))
        (interval_tail_neg_mgf ν D gate hDn hv (hρ a b) hL hbT (fun s h1 h2 => hr a b s h1 h2))
      simp only [f, Bool.false_eq_true, ↓reduceIte] at h; linarith
    · refine le_trans (probGe_mono ν (fun ω h => ?_))
        (interval_tail_mgf ν D gate hD hv (hρ a b) hL hbT (fun s h1 h2 => hr a b s h1 h2))
      simp only [f, ↓reduceIte] at h; linarith
  calc ∑ i ∈ I, probGe ν T (f i) 0 ≤ ∑ _i ∈ I, exp (-L) := Finset.sum_le_sum hone
    _ = (I.card : ℝ) * exp (-L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((T : ℝ) + 1) ^ 2 * exp (-L) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have h1 : I.card ≤ (T + 1) * (T + 1) * 2 := by
          rw [hI, Finset.card_product]
          refine Nat.mul_le_mul ?_ (by simp)
          refine le_trans (Finset.card_filter_le _ _) ?_
          rw [Finset.card_product, Finset.card_range]
        have h2 : (I.card : ℝ) ≤ ((T + 1) * (T + 1) * 2 : ℕ) := by exact_mod_cast h1
        push_cast at h2; nlinarith

/-! ## Units made of independent rounds -/

section Prod

variable {Y : Type} [Fintype Y] {B : ℕ}

/-- **Exponential moment of a sum of independent centred rounds.** For weights `w ≥ 0` summing to `1`, per-round
terms `g t` with mean `0` and `g t y ≤ r` (on the support), and `0 ≤ κ`, `κ·r ≤ 1`:
`Σ_z (∏_t w(z t))·exp(κ·Σ_t g t (z t)) ≤ exp(κ²·Σ_t Σ_y w y·(g t y)²)`. -/
theorem prod_mgf (w : Y → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hw : ∑ y, w y = 1) (g : Fin B → Y → ℝ)
    (hmean : ∀ t, ∑ y, w y * g t y = 0) {κ : ℝ} (hr : ∀ t y, w y ≠ 0 → κ * g t y ≤ 1) :
    ∑ z : Fin B → Y, (∏ t, w (z t)) * exp (κ * ∑ t, g t (z t)) ≤
      exp (κ ^ 2 * ∑ t, ∑ y, w y * g t y ^ 2) := by
  classical
  have hfac : ∑ z : Fin B → Y, (∏ t, w (z t)) * exp (κ * ∑ t, g t (z t)) =
      ∏ t, ∑ y, w y * exp (κ * g t y) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [hfac, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun t _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hw0 y) (exp_pos _).le) fun t _ => ?_
  have h := Pool.P0023.sum_exp_le w hw0 hw (fun y => g t y) (κ := κ) (fun y hy => hr t y hy)
  rw [hmean t, mul_zero, zero_add] at h
  exact h

/-- **Units of independent rounds satisfy `MgfUp` with the ROUND range.** The coin of one step is a vector
`zc : Fin B → Y` of `B` independent rounds with law `∏_t w(zc t)`; the step's increment is a sum of per-round terms
`g s ω t (zc t)` (depending on the past `ω` only through the per-round functions), each centred and `≤ r s` where
`w ≠ 0`, with `Σ_t E[(g s ω t)²] ≤ v s`. Then `MgfUp` holds with range `r s` (not `B·r s`) and variance `v s`. -/
theorem mgfUp_of_rounds (ν : PMF (Fin B → Y)) (w : Y → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hw : ∑ y, w y = 1)
    (hν : ∀ zc, (ν zc).toReal = ∏ t, w (zc t))
    (D : (s : ℕ) → (Fin (s + 1) → (Fin B → Y)) → ℝ) (g : (s : ℕ) → (Fin s → (Fin B → Y)) → Fin B → Y → ℝ)
    (hD : ∀ s ω zc, D s (Fin.snoc ω zc) = ∑ t, g s ω t (zc t))
    (hmean : ∀ s ω t, ∑ y, w y * g s ω t y = 0) {r v : ℕ → ℝ}
    (hr : ∀ s ω t y, w y ≠ 0 → g s ω t y ≤ r s)
    (hv : ∀ s ω, ∑ t, ∑ y, w y * g s ω t y ^ 2 ≤ v s) :
    MgfUp ν D r v := by
  intro s ω κ hκ hκr
  have hrange : ∀ t y, w y ≠ 0 → κ * g s ω t y ≤ 1 := fun t y hy =>
    (mul_le_mul_of_nonneg_left (hr s ω t y hy) hκ.le).trans hκr
  calc ∑ zc, (ν zc).toReal * exp (κ * D s (Fin.snoc ω zc))
      = ∑ zc : Fin B → Y, (∏ t, w (zc t)) * exp (κ * ∑ t, g s ω t (zc t)) := by
        refine Finset.sum_congr rfl fun zc _ => ?_; rw [hν, hD]
    _ ≤ exp (κ ^ 2 * ∑ t, ∑ y, w y * g s ω t y ^ 2) :=
        prod_mgf w hw0 hw (g s ω) (hmean s ω) hrange
    _ ≤ exp (κ ^ 2 * v s) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hv s ω) (sq_nonneg κ))

end Prod

/-- **P0158's `IncrV` is a special case**: increments `≤ r s`, centred, with second moment `≤ v s`, satisfy
`MgfUp ν D r v`. -/
theorem mgfUp_of_incrV (D : (s : ℕ) → (Fin (s + 1) → Z) → ℝ) {r v : ℕ → ℝ} (hD : IncrV ν D r v) :
    MgfUp ν D r v := by
  intro s ω κ hκ hκr
  have h := Pool.P0023.sum_exp_le (fun z => (ν z).toReal) (fun z => ENNReal.toReal_nonneg) (sum_toReal_one ν)
    (fun z => D s (Fin.snoc ω z)) (κ := κ) (fun z _ =>
      (mul_le_mul_of_nonneg_left (hD.up s ω z) hκ.le).trans hκr)
  rw [hD.mean s ω, mul_zero, zero_add] at h
  exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD.var s ω) (sq_nonneg κ)))

end Pool.P0195
