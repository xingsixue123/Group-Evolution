import Pool.P0234.Absorb

/-!
# ALG's term in expectation from a pathwise bound on a good event
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194

namespace Pool.P0254

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (rc₀ : RC P)

/-- P0234's `algTerm` as one expectation over `T` round coins. -/
theorem algTerm_eq (hL : P.IsLaw) (hN : 0 < P.N) (T : ℕ) (i : Fin n) :
    Pool.P0234.algTerm P ℓ ωs φ rc₀ T i =
      P.wE * ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
        ∑ u ∈ range T, (aPol P ℓ ωs φ (Pool.P0210.extR P rc₀ ω) u - ((ℓ u i).toNat : ℝ)) := by
  unfold Pool.P0234.algTerm
  rw [Pool.P0228.marg P rc₀ hL hN (fun ω u => P.wE * (aPol P ℓ ωs φ ω u - ((ℓ u i).toNat : ℝ)))
    (fun u ω ω' h => by rw [Pool.P0228.aPol_congr P ℓ ωs φ u h]) T]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum]; ring

open Classical in
/-- **Expectation step for ALG's term.** If on a good event `G` of the coin path ALG's excess over arm `i` is at most
`R ω + Σ_{u<T} V ω u`, then `algTerm ≤ wE·(E_T[[G]·R] + E_T[[G]·Σ_{u<T} V] + T·P(¬G))` (ALG's excess is `≤ T` on
every path). -/
theorem algTerm_le (hL : P.IsLaw) (hN : 0 < P.N) (T : ℕ) (i : Fin n) (G : (Fin T → RC P) → Prop)
    (R : (Fin T → RC P) → ℝ) (V : (Fin T → RC P) → ℕ → ℝ)
    (hG : ∀ ω, G ω → ∑ u ∈ range T, (aPol P ℓ ωs φ (Pool.P0210.extR P rc₀ ω) u - ((ℓ u i).toNat : ℝ)) ≤
      R ω + ∑ u ∈ range T, V ω u) :
    Pool.P0234.algTerm P ℓ ωs φ rc₀ T i ≤
      P.wE * (∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if G ω then R ω else 0)
        + ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if G ω then ∑ u ∈ range T, V ω u else 0)
        + T * ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω * (if G ω then 0 else 1)) := by
  rw [algTerm_eq P ℓ ωs φ rc₀ hL hN T i]
  have hwE : 0 ≤ P.wE := hL.2.1
  refine mul_le_mul_of_nonneg_left ?_ hwE
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp := Pool.P0228.pw_nonneg P hL ω
  have hle : ∑ u ∈ range T, (aPol P ℓ ωs φ (Pool.P0210.extR P rc₀ ω) u - ((ℓ u i).toNat : ℝ)) ≤ T := by
    calc _ ≤ ∑ _u ∈ range T, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
          have := Pool.P0228.aPol_le_one P ℓ ωs φ (Pool.P0210.extR P rc₀ ω) u
          have : (0 : ℝ) ≤ ((ℓ u i).toNat : ℝ) := Nat.cast_nonneg _
          linarith
      _ = T := by simp
  by_cases hg : G ω
  · simp only [hg, if_true, mul_zero, add_zero]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hG ω hg) hp
  · simp only [hg, if_false, mul_zero, zero_add, mul_one]
    have := mul_le_mul_of_nonneg_left hle hp
    linarith

end Pool.P0254
