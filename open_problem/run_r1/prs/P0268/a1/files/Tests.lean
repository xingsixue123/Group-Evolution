import Pool.P0268.AlgAge

namespace Pool.P0268.Tests

open Pool.P0268 Pool.P0194 Pool.P0212

/-- The capped margins are CONSTANT beyond the thread lifetime (`m ≥ lenOf j`), unlike P0250's `ΛP`, which grows
with the age through P0222's unbounded `Wocc` (P0249's `Wocc_unbounded`). -/
theorem ΛPc_const {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ)
    (ρG : AState ι → Finset ι → Option ι → Bool → ℝ) (T : ℕ) (δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ : ℝ) (Θn j m : ℕ)
    (hm : Pool.P0238.lenOf Θn T (Pool.P0225.withAlgG P η L N G γ wE ρG).Bt j ≤ m) :
    ΛPc P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn j m =
      ΛPc P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn j
        (Pool.P0238.lenOf Θn T (Pool.P0225.withAlgG P η L N G γ wE ρG).Bt j) := by
  unfold ΛPc; rw [min_eq_right hm, min_self]

end Pool.P0268.Tests
