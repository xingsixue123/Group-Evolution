import Pool.P0134.Estimate
import Pool.P0104.Tests
import Pool.P0128.Tests

/-! Tests for P0134, on P0104's instance `prmEx` (two threads, two levels, `lev ≡ 0`, `Ns = 3`). -/

namespace Pool.P0134.Tests

open Pool.P0104 Pool.P0104.Tests Pool.P0128 Pool.P0128.Tests

local instance : NeZero prmEx.Ns := ⟨by decide⟩

/-- **Unbiasedness on a concrete instance**: averaging over the slots of a 2-unit horizon, the expected real loss
of unit `0` is at most the estimated loss plus the overflow indicator. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω' : Pool.P0082.SlotC 2 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K × Fin 4 → Bool) :
    ∑ yy : Fin 2 → Fin prmEx.Ns, Pool.P0070.wR (fun _ => 1 / (prmEx.Ns : ℝ)) yy * Areal prmEx 2 ℓ ω' yy 0 ≤
      ∑ yy : Fin 2 → Fin prmEx.Ns, Pool.P0070.wR (fun _ => 1 / (prmEx.Ns : ℝ)) yy *
        (Aest prmEx 2 ℓ ω' yy 0 + Ov prmEx 2 ℓ ω' yy 0) :=
  E_Areal_le prmEx 2 ℓ ω' (by decide) (by decide) (fun _ _ => show 0 + 1 < 2 by norm_num) 0 (by norm_num)

/-- The estimated loss is at most `Ns` and the real loss at most `1`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω' : Pool.P0082.SlotC 2 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K × Fin 4 → Bool)
    (yy : Fin 2 → Fin prmEx.Ns) (a : ℕ) :
    Aest prmEx 2 ℓ ω' yy a ≤ prmEx.Ns ∧ Areal prmEx 2 ℓ ω' yy a ≤ 1 :=
  ⟨Aest_le prmEx 2 ℓ ω' yy a, Areal_le_one prmEx 2 ℓ ω' yy a⟩

/-- `sum_wR_coord` with a coordinate-free integrand: equality case `E[c] ≤ E[c]`. -/
example (c : ℝ) :
    ∑ yy : Fin 2 → Fin 3, Pool.P0070.wR (fun _ => 1 / (3 : ℝ)) yy * c ≤
      ∑ yy : Fin 2 → Fin 3, Pool.P0070.wR (fun _ => 1 / (3 : ℝ)) yy * c :=
  sum_wR_coord (fun _ => 1 / 3) (fun _ => by norm_num) (by simp) ⟨0, by norm_num⟩ (fun _ => c) (fun _ => c)
    (fun _ _ => rfl) (fun _ => by simp [Finset.sum_const])

/-- **Negative control for `sum_wR_coord`'s hypothesis**: the average of `G = 1[coordinate 0 = 0]` over its own
coordinate is `1/3`, so `H = 0` does NOT bound it (and indeed `E[G] = 1/3 > 0`). -/
example : ¬ (∀ yy : Fin 1 → Fin 3, ∑ z : Fin 3, (1 / (3 : ℝ)) *
    (fun yy' : Fin 1 → Fin 3 => if yy' 0 = 0 then (1 : ℝ) else 0) (Function.update yy 0 z) ≤ 0) := by
  intro h
  have := h (fun _ => 0)
  simp at this
  norm_num at this

/-- **Positive control for the learner hypothesis `hA_Aest`** on `prmEx` with `NE = 4`: P0113's regime
`Hyp (pv prmEx) 4` holds (P0128's `hyp_pv_example`) and `η = 1/2 > 0`, so for every interval on which a copy `f`
is present the learner bound applies. -/
example (ℓ : Pool.P0001.LossSeq 2) (ω' : Pool.P0082.SlotC 4 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K × Fin 4 → Bool)
    (yy : Fin 4 → Fin prmEx.Ns) (f : Fin 4) (a b : ℕ) (hab : a ≤ b)
    (hpres : ∀ u, a ≤ u → u < b → presF prmEx 4 ℓ ω' yy u f) :
    ∑ u ∈ Finset.Ico a b, Aest prmEx 4 ℓ ω' yy u ≤
      Pool.P0095.Chat (pv prmEx).E (pv prmEx).thr0 (prmEx.Ns * (pv prmEx).θ) (pv prmEx).R (pv prmEx).K
        (pv prmEx).D (pv prmEx).Lv (pv prmEx).Bt (pv prmEx).lev prmEx.Ns (LF prmEx ℓ) (Pool.P0095.occSort prmEx.Ns)
        (Pool.P0082.ωsC (pv prmEx).E 4 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K ω')
        (Pool.P0082.φC 4 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K ω') (Pool.P0105.extY prmEx.Ns yy) f b -
      Pool.P0095.Chat (pv prmEx).E (pv prmEx).thr0 (prmEx.Ns * (pv prmEx).θ) (pv prmEx).R (pv prmEx).K
        (pv prmEx).D (pv prmEx).Lv (pv prmEx).Bt (pv prmEx).lev prmEx.Ns (LF prmEx ℓ) (Pool.P0095.occSort prmEx.Ns)
        (Pool.P0082.ωsC (pv prmEx).E 4 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K ω')
        (Pool.P0082.φC 4 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K ω') (Pool.P0105.extY prmEx.Ns yy) f a +
      prmEx.Ns * ((2 * (pv prmEx).L + 1) *
        (Real.log (Fintype.card (Pool.P0089.Spec (Fin 4) (pv prmEx).L)) + 2 * ((pv prmEx).δ / 2) * 4) /
          (pv prmEx).η) + prmEx.Ns * ((pv prmEx).η / 2) * ((b - a : ℕ) : ℝ) :=
  hA_Aest prmEx 4 ℓ hyp_pv_example (show (0 : ℝ) < 1 / 2 by norm_num) ω' yy f a b hab hpres

/-- The same instance fully closed on the empty interval `[0, 0)` (presence is vacuous there). -/
example (ℓ : Pool.P0001.LossSeq 2) (ω' : Pool.P0082.SlotC 4 (pv prmEx).D (pv prmEx).Lf (pv prmEx).K × Fin 4 → Bool)
    (yy : Fin 4 → Fin prmEx.Ns) :
    ∑ u ∈ Finset.Ico 0 0, Aest prmEx 4 ℓ ω' yy u ≤ prmEx.Ns * ((2 * (pv prmEx).L + 1) *
        (Real.log (Fintype.card (Pool.P0089.Spec (Fin 4) (pv prmEx).L)) + 2 * ((pv prmEx).δ / 2) * 4) /
          (pv prmEx).η) + prmEx.Ns * ((pv prmEx).η / 2) * ((0 - 0 : ℕ) : ℝ) := by
  have := hA_Aest prmEx 4 ℓ hyp_pv_example (show (0 : ℝ) < 1 / 2 by norm_num) ω' yy 0 0 0 le_rfl
    (fun u h1 h2 => absurd h2 (by omega))
  simpa using this

end Pool.P0134.Tests
