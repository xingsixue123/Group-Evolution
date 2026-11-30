-- evidence: other Ev.ixA_G_zero
import Pool.P0212.Learner

namespace Ev

/-- With grid `G = 0` every IX estimate of the concrete ALG is `0` (so `learner_hyp` then holds with all-zero
learner data: the learner learns nothing), whatever the draw, loss bit, `γ`, `wE`. -/
theorem ixA_G_zero {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (L N : ℕ) (γ wE : ℝ)
    (σ : Pool.P0212.AState ι) (V : Finset ι) (ch : Option ι) (bit : Bool) (f : Option ι) :
    Pool.P0212.ixA η L N 0 γ wE σ V ch bit f = 0 := by
  unfold Pool.P0212.ixA
  split_ifs <;> simp

end Ev
