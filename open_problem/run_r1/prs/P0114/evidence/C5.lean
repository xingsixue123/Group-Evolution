-- evidence: other Ev.SubC_fst
-- The A-component of SubC has exactly the state law of P0055's Sub (the claim "evolves exactly as in Sub", not proved in the PR).
import Pool.P0114.Basic

open Pool.P0001 Pool.P0055 Pool.P0114

namespace Ev

theorem SubC_fst {n : ℕ} (A : Machine n) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (G : Type) [Fintype G] (g0 : G)
    (h : ℕ → G → Bool → G) (ℓ : LossSeq n) (t : ℕ) :
    ((SubC A γ h0 h1 G g0 h).stateDist ℓ t).map Prod.fst = (Sub A γ h0 h1).stateDist ℓ t := by
  refine stateDist_map_lump (SubC A γ h0 h1 G g0 h) (Sub A γ h0 h1) Prod.fst ?_ ?_ ?_ ℓ t
  · change (A.init.map fun s => (s, g0)).map Prod.fst = A.init
    rw [PMF.map_comp]; exact PMF.map_id A.init
  · intro t x; rfl
  · intro t x a b
    change ((coin γ h0 h1).bind fun c =>
      (if c then A.next 0 x.1 a b else PMF.pure x.1).map fun s' => (s', h t x.2 c)).map Prod.fst =
      (coin γ h0 h1).bind fun c => if c then A.next 0 x.1 a b else PMF.pure x.1
    rw [PMF.map_bind]
    congr 1; funext c
    rw [PMF.map_comp]; exact PMF.map_id _

end Ev
