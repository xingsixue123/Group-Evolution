-- evidence: other Ev.ixA_G_zero
import Pool.P0212.Alg

open Pool.P0212

/-- With grid `G = 0`, every IX estimate of the concrete ALG is `0`, whatever was drawn and observed. -/
theorem Ev.ixA_G_zero {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (L N : ℕ) (γ wE : ℝ) (σ : AState ι)
    (V : Finset ι) (ch : Option ι) (bit : Bool) (f : Option ι) :
    ixA η L N 0 γ wE σ V ch bit f = 0 := by
  unfold ixA; split_ifs <;> simp
