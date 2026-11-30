import Pool.P0256.Split
import Pool.P0247.Win

/-!
# P0256's split probing remainder with window-form copy budgets and a path-dependent variance budget
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0065 Pool.P0210

namespace Pool.P0280

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)
  (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)

open Classical in
/-- **The budgets of `restDsplit` come out linearly.** With window-form copy budgets `r x t = ρ₁ + Σ_{[E x, t)} v`
(`v ≥ 0`, `ρ₁ ≥ 0`, P0233/P0243's `rOK`) and every thread fitting before `T`:
`restDsplit(v, r) ≤ restDsplit(0, r ≡ ρ₁) + 2·S'·(Σ_j x_j)·Σ_{[0,T)} v` (`S' = Σ_j sl_j`). The jump windows into a
coarse thread overlap at most `S'` times (P0247's `sum_win_le`), so all their budgets cost `|Wj|·ρ₁ + S'·Σ v`. -/
theorem restDsplit_le_win (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (hxr : ∀ j, 0 ≤ P.xr j) (fine : Fin P.D → Prop)
    [DecidablePred fine] (L : ℝ) (v : ℕ → ℝ) (hv : ∀ u, 0 ≤ v u) (ρ₀ c ρ₁ : ℝ) (hρ₁ : 0 ≤ ρ₁) :
    Pool.P0256.restDsplit P ℓ ωs φ hD hLv hlev fine T L v ρ₀ c
        (fun x t => ρ₁ + Pool.P0154.isum v (P.E x) t) ω ≤
      Pool.P0256.restDsplit P ℓ ωs φ hD hLv hlev fine T L (fun _ => 0) ρ₀ c (fun _ _ => ρ₁) ω +
        2 * (∑ j : Fin P.D, (P.sl j : ℝ)) * (∑ j : Fin P.D, P.xr j) * Pool.P0154.isum v 0 T := by
  set S' := ∑ j : Fin P.D, (P.sl j : ℝ)
  set V := Pool.P0154.isum v 0 T
  have hS0 : 0 ≤ S' := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hV0 : 0 ≤ V := Pool.P0154.isum_nonneg v hv 0 T
  have h0 : Pool.P0154.isum (fun _ => (0 : ℝ)) 0 T = 0 := by simp [Pool.P0154.isum]
  have hwin : ∀ j : Fin P.D, ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j,
      max 0 (ρ₁ + Pool.P0154.isum v (P.E i.1) i.2) ≤
      ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 ρ₁ + S' * V := by
    intro j
    have h := Pool.P0247.sum_win_le P ℓ ωs φ hD hLv hlev ω T hlay hfit v hv ρ₁ hρ₁ j
    have e : ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 ρ₁ =
        (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card * ρ₁ := by
      rw [Finset.sum_const, nsmul_eq_mul, max_eq_right hρ₁]
    rw [e]; exact h
  -- coarse part
  have hc : ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j * (S' * ρ₀ *
        (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1) + S' * V +
        S' * c * (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1)) +
        ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 (ρ₁ + Pool.P0154.isum v (P.E i.1) i.2)) ≤
      ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j * (S' * ρ₀ *
        (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1) + S' * 0 +
        S' * c * (Real.sqrt T * Real.sqrt (2 * (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card + 1)) +
        ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 ρ₁) +
      ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j * (2 * (S' * V)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hxr j)
    have := hwin j
    linarith
  have hcx : ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j * (2 * (S' * V)) ≤
      2 * S' * (∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j) * V := by
    rw [← Finset.sum_mul]; apply le_of_eq; ring
  have hsplit : ∑ j : Fin P.D, P.xr j =
      ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j + ∑ j ∈ univ.filter fine, P.xr j := by
    rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not univ fine P.xr).symm
  have hfx : 0 ≤ ∑ j ∈ univ.filter fine, P.xr j := Finset.sum_nonneg fun j _ => hxr j
  have hcx0 : 0 ≤ ∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j := Finset.sum_nonneg fun j _ => hxr j
  unfold Pool.P0256.restDsplit
  rw [h0]
  simp only [mul_zero, add_zero] at hc ⊢
  have hfine : S' * (∑ j ∈ univ.filter fine, P.xr j) * V ≤ 2 * S' * (∑ j ∈ univ.filter fine, P.xr j) * V := by
    have : 0 ≤ S' * (∑ j ∈ univ.filter fine, P.xr j) * V := by positivity
    linarith
  have hfin2 : 2 * S' * (∑ j ∈ univ.filter (fun j => ¬ fine j), P.xr j) * V +
      2 * S' * (∑ j ∈ univ.filter fine, P.xr j) * V = 2 * S' * (∑ j : Fin P.D, P.xr j) * V := by
    rw [hsplit]; ring
  nlinarith

open Classical in
/-- **In expectation, with a path-dependent budget** (window-form copy budgets): for `v ≥ 0` a function of the coin
path and any event `G` implying that every thread fits before `T`:
`E_T[[G]·restDsplit(v, r_win)] ≤ E_T[[G]·restDsplit(0, r ≡ ρ₁)] + 2S'·(Σ_j x_j)·E_T[[G]·Σ_{[0,T)} v]`. The first term
is budget-free (P0256's `restDsplit_le_count` bounds it by counts on fitting paths); the second is the learner's
budget (P0243's `budget_sum`: `≤ T·Cb` for `v = vOK`). -/
theorem good_restDsplit_win (hL : P.IsLaw) (rc₀ : RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hxr : ∀ j, 0 ≤ P.xr j) (fine : Fin P.D → Prop) [DecidablePred fine] (L : ℝ)
    (v : (ℕ → RC P) → ℕ → ℝ) (hv : ∀ ω u, 0 ≤ v ω u) (ρ₀ c ρ₁ : ℝ) (hρ₁ : 0 ≤ ρ₁)
    (G : (Fin T → RC P) → Prop)
    (hGfit : ∀ ω, G ω → ∀ t < T, Fits P.Lv P.sl (sp P ℓ (Pool.P0210.extR P rc₀ ω) ωs φ t)) :
    ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
      (if G ω then Pool.P0256.restDsplit P ℓ ωs φ hD hLv hlev fine T L (v (Pool.P0210.extR P rc₀ ω)) ρ₀ c
          (fun x t => ρ₁ + Pool.P0154.isum (v (Pool.P0210.extR P rc₀ ω)) (P.E x) t) (Pool.P0210.extR P rc₀ ω)
        else 0) ≤
      ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
        (if G ω then Pool.P0256.restDsplit P ℓ ωs φ hD hLv hlev fine T L (fun _ => 0) ρ₀ c (fun _ _ => ρ₁)
            (Pool.P0210.extR P rc₀ ω) else 0)
      + 2 * (∑ j : Fin P.D, (P.sl j : ℝ)) * (∑ j : Fin P.D, P.xr j) *
        ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
          (if G ω then Pool.P0154.isum (v (Pool.P0210.extR P rc₀ ω)) 0 T else 0) := by
  set K := 2 * (∑ j : Fin P.D, (P.sl j : ℝ)) * (∑ j : Fin P.D, P.xr j)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp := Pool.P0228.pw_nonneg P hL ω
  by_cases hg : G ω
  · simp only [hg, if_true]
    have h := restDsplit_le_win P ℓ ωs φ hD hLv hlev (Pool.P0210.extR P rc₀ ω) T hlay (hGfit ω hg) hxr fine L
      (v (Pool.P0210.extR P rc₀ ω)) (hv _) ρ₀ c ρ₁ hρ₁
    have := mul_le_mul_of_nonneg_left h hp
    nlinarith
  · simp only [hg, if_false, mul_zero, add_zero, le_refl]

end Pool.P0280
