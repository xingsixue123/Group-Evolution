-- evidence: other Ev.bw_const_eq_wt
import Pool.P0046.Coins
import Pool.P0034.Coins

open Classical in
/-- `bw` at a constant probability is exactly P0034's `wt` (parallel API, no bridge in the PR). -/
theorem Ev.bw_const_eq_wt {ι : Type} [Fintype ι] (p : ℝ) (ω : ι → Bool) :
    Pool.P0046.bw (fun _ => p) ω = Pool.P0034.wt p ω := rfl

open Classical in
theorem Ev.bprob_const_eq_prob {ι : Type} [Fintype ι] (p : ℝ) (A : (ι → Bool) → Prop) :
    Pool.P0046.bprob (fun _ => p) A = Pool.P0034.prob p A := by
  unfold Pool.P0046.bprob Pool.P0034.prob
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : A ω
  · rw [Pool.P0034.ind_pos h]; simp [h]; rfl
  · rw [Pool.P0034.ind_neg h]; simp [h]

/-- Applying `fresh_slot` at concrete types (`Fin 1`, `Fin 2`) needs `convert`: its sum over
`σ → κ → Bool` uses a classical `DecidableEq σ` (from `open scoped Classical`), so `rw`/`exact` fail. -/
theorem Ev.fresh_slot_concrete (p : ℝ) :
    (∑ ω : Fin 1 → Fin 2 → Bool, Pool.P0046.bw2 (fun (_ : Fin 1) (_ : Fin 2) => p) ω *
      (((Finset.univ : Finset (Fin 2)).filter (fun c => ω 0 c = true)).card : ℝ)) =
    ∑ ω : Fin 1 → Fin 2 → Bool, Pool.P0046.bw2 (fun (_ : Fin 1) (_ : Fin 2) => p) ω *
        ∑ F ∈ (Finset.univ : Finset (Fin 2)).powerset,
          p ^ F.card * (1 - p) ^ ((Finset.univ : Finset (Fin 2)).card - F.card) * (F.card : ℝ) := by
  convert Pool.P0046.fresh_slot (σ := Fin 1) (κ := Fin 2) (fun _ _ => p) 0 p (fun _ => rfl)
    (fun _ => (Finset.univ : Finset (Fin 2))) (fun _ _ _ => rfl) (fun _ F => (F.card : ℝ))
