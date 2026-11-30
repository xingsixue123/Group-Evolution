import Pool.P0228.ExpD

/-!
# P0228's `restD` with window-dependent ALG slacks `r x t = R0 + V[E x, t)`

P0233 (`rOK`) and P0241 give P0223's `hA` with `r x t = R0 + V[E x, t)`. A uniform bound `r ≤ Rb` (P0238's
`restD_le`) must take `Rb ≥ V[0,T)` and then pays `Σ_j x_j·|Wj|·V[0,T)`, about `n·V[0,T)`. Here the windows' multiplicity (P0223's
`mult_le`, at most `S' = Σ_j sl_j` per thread) is used instead: `Σ_{(x,t) ∈ Wj} V[E x, t) ≤ S'·V[0,T)`.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0065

namespace Pool.P0248

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)
  (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)

/-- **Decomposition.** `restD` with slack `r` is `restD` with zero slack plus `Σ_j x_j·Σ_{Wj} max 0 r`. -/
theorem restD_eq (T : ℕ) (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ) (r : ι → ℕ → ℝ) (ω : ℕ → RC P) :
    Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L v ρ₀ c r ω =
      Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L v ρ₀ c (fun _ _ => 0) ω +
        ∑ j : Fin P.D, P.xr j * ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, max 0 (r i.1 i.2) := by
  unfold Pool.P0228.restD
  simp only [max_self, Finset.sum_const_zero, add_zero]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Window sums by multiplicity.** For `r x t = R0 + V[E x, t)` with `R0 ≥ 0` and `v ≥ 0`, on fitting rounds,
`Σ_{(x,t) ∈ Wj} max 0 (r x t) ≤ |Wj|·R0 + S'·V[0,T)`. -/
theorem sum_Wj_le (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (j : Fin P.D)
    (v : ℕ → ℝ) (hv : ∀ u, 0 ≤ v u) (R0 : ℝ) (hR0 : 0 ≤ R0) :
    ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j,
        max 0 (R0 + Pool.P0154.isum v (P.E i.1) i.2) ≤
      (Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card * R0 +
        (∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T := by
  set W := Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j
  have hmax : ∀ i ∈ W, max 0 (R0 + Pool.P0154.isum v (P.E i.1) i.2) =
      R0 + Pool.P0154.isum v (P.E i.1) i.2 := fun i _ =>
    max_eq_right (add_nonneg hR0 (Pool.P0154.isum_nonneg v hv _ _))
  rw [Finset.sum_congr rfl hmax, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have he : ∀ i ∈ W, i.2 ≤ T := by
    intro i hi
    have hi' := hi
    unfold W Pool.P0223.Wj Pool.P0223.Wall at hi'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hi'
    exact hi'.1.1.1.2.le
  rw [Pool.P0154.sum_windows_eq W (fun i => P.E i.1) (fun i => i.2) v T he]
  unfold Pool.P0154.isum
  rw [Finset.range_eq_Ico, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  exact mul_le_mul_of_nonneg_right
    (Pool.P0223.mult_le P ℓ ωs φ hD hLv hlev ω T hlay hfit j u) (hv u)


/-- **Decomposition in `v`.** `restD` with variance sequence `v` is `restD` with `v = 0` plus
`Σ_j x_j·S'·V[0,T)`. -/
theorem restD_eq_v (T : ℕ) (L : ℝ) (v : ℕ → ℝ) (ρ₀ c : ℝ) (r : ι → ℕ → ℝ) (ω : ℕ → RC P) :
    Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L v ρ₀ c r ω =
      Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L (fun _ => 0) ρ₀ c r ω +
        (∑ j : Fin P.D, P.xr j) * ((∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T) := by
  have h0 : Pool.P0154.isum (fun _ => (0 : ℝ)) 0 T = 0 := by
    unfold Pool.P0154.isum; exact Finset.sum_const_zero
  unfold Pool.P0228.restD
  simp only [h0, mul_zero, add_zero]
  conv_rhs => rw [add_assoc, Finset.sum_mul Finset.univ (fun j => P.xr j), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Pathwise split** for window slacks `r x t = R0 + V[E x, t)`: on fitting rounds,
`restD(v, r) ≤ restD(0, 0) + Σ_j x_j·|Wj|·R0 + 2·κ·V[0,T)` with `κ = (Σ_j sl_j)(Σ_j x_j)`. -/
theorem restD_split (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (hxr : ∀ j, 0 ≤ P.xr j) (L : ℝ)
    (v : ℕ → ℝ) (hv : ∀ u, 0 ≤ v u) (ρ₀ c R0 : ℝ) (hR0 : 0 ≤ R0) :
    Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L v ρ₀ c (fun x t => R0 + Pool.P0154.isum v (P.E x) t) ω ≤
      Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L (fun _ => 0) ρ₀ c (fun _ _ => 0) ω +
        ∑ j : Fin P.D, P.xr j * ((Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card * R0) +
        2 * (((∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j) * Pool.P0154.isum v 0 T) := by
  rw [restD_eq P ℓ ωs φ hD hLv hlev T L v ρ₀ c _ ω, restD_eq_v P ℓ ωs φ hD hLv hlev T L v ρ₀ c _ ω]
  have hw : ∑ j : Fin P.D, P.xr j * ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j,
        max 0 (R0 + Pool.P0154.isum v (P.E i.1) i.2) ≤
      ∑ j : Fin P.D, P.xr j * ((Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card * R0 +
        (∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_Wj_le P ℓ ωs φ hD hLv hlev ω T hlay hfit j v hv R0 hR0) (hxr j)
  have e1 : ∑ j : Fin P.D, P.xr j * ((Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card * R0 +
        (∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T) =
      ∑ j : Fin P.D, P.xr j * ((Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j).card * R0) +
        (∑ j : Fin P.D, P.xr j) * ((∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T) := by
    have hm : (∑ j : Fin P.D, P.xr j) * ((∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T) =
        ∑ j : Fin P.D, P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) * Pool.P0154.isum v 0 T) := Finset.sum_mul _ _ _
    rw [hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1] at hw
  nlinarith [hw]

variable (rc₀ : RC P)

open Classical in
/-- **Good-event term with window slacks, in expectation (over `T` round coins).** For any event `G` inside "every
thread fits before `T`", path-dependent budgets `v ω ≥ 0` and slacks `r ω x t = R0 + V_ω[E x, t)`:
`E[[G]·restD(v, r)] ≤ E[[G]·(restD(0, 0) + Σ_j x_j·|Wj|·R0)] + 2κ·E[V[0,T)]`, `κ = (Σ_j sl_j)(Σ_j x_j)`. -/
theorem good_split (hL : P.IsLaw) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay) (hxr : ∀ j, 0 ≤ P.xr j) (L : ℝ)
    (G : (Fin T → RC P) → Prop)
    (hG : ∀ ω, G ω → ∀ t < T, Fits P.Lv P.sl (sp P ℓ (Pool.P0210.extR P rc₀ ω) ωs φ t))
    (v : (Fin T → RC P) → ℕ → ℝ) (hv : ∀ ω u, 0 ≤ v ω u) (ρ₀ c R0 : ℝ) (hR0 : 0 ≤ R0) :
    ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
        (if G ω then Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L (v ω) ρ₀ c
          (fun x t => R0 + Pool.P0154.isum (v ω) (P.E x) t) (Pool.P0210.extR P rc₀ ω) else 0) ≤
      ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
          (if G ω then Pool.P0228.restD P ℓ ωs φ hD hLv hlev T L (fun _ => 0) ρ₀ c (fun _ _ => 0)
              (Pool.P0210.extR P rc₀ ω) +
            ∑ j : Fin P.D, P.xr j * ((Pool.P0223.Wj P ℓ ωs φ hD hLv hlev (Pool.P0210.extR P rc₀ ω) T j).card * R0)
          else 0) +
        2 * ((∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j) *
          ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * Pool.P0154.isum (v ω) 0 T := by
  have hκ : 0 ≤ (∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j :=
    mul_nonneg (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => hxr j)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp := Pool.P0228.pw_nonneg P hL ω
  have hV := Pool.P0154.isum_nonneg (v ω) (hv ω) 0 T
  by_cases hg : G ω
  · simp only [hg, ite_true]
    have h := restD_split P ℓ ωs φ hD hLv hlev (Pool.P0210.extR P rc₀ ω) T hlay (hG ω hg) hxr L (v ω) (hv ω)
      ρ₀ c R0 hR0
    have := mul_le_mul_of_nonneg_left h hp
    nlinarith
  · simp only [hg, ite_false, mul_zero, zero_add]
    have h2 : 0 ≤ 2 * ((∑ j : Fin P.D, (P.sl j : ℝ)) * ∑ j : Fin P.D, P.xr j) *
        (Pool.P0202.pw (wR P) ω * Pool.P0154.isum (v ω) 0 T) :=
      mul_nonneg (mul_nonneg zero_le_two hκ) (mul_nonneg hp hV)
    exact h2

end Pool.P0248
