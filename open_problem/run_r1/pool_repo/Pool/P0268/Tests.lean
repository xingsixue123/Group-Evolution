import Pool.P0268.AlgAge
import Pool.P0249.Tests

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

/-- **The weakening is real**: when P0222's width grows (`Ls, M > 0`), at some age the capped margin is STRICTLY below
P0250's `ΛP` (`ΛPc j m < ΛP j m`), so the margin link `hΛ'` here is strictly weaker than P0250's. -/
theorem ΛPc_lt_ΛP {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (η : ℝ) (L N G : ℕ) (γ wE : ℝ)
    (ρG : AState ι → Finset ι → Option ι → Bool → ℝ) (T : ℕ) (δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ : ℝ) (Θn j : ℕ)
    (hcB : 0 ≤ (Pool.P0225.withAlgG P η L N G γ wE ρG).cB) (hLb : 0 ≤ Lb) (hLs : 0 < Ls) (hM : 0 < M) (hρ : 0 ≤ ρ)
    (hn : 0 < nn) (hT : 0 ≤ TT) (hΘ : 0 ≤ Θ) :
    ∃ m : ℕ, ΛPc P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ Θn j m <
      Pool.P0250.ΛP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ j m := by
  set K := Pool.P0250.ΛP P η L N G γ wE ρG T δ Ls Lb Lc Lt κ xmin M ρ nn TT Θ j
    (Pool.P0238.lenOf Θn T (Pool.P0225.withAlgG P η L N G γ wE ρG).Bt j) with hK
  obtain ⟨m, hm⟩ := Pool.P0249.Tests.Wocc_unbounded (xmin := xmin) hLs hM hρ hn hT hΘ
    (K - (Lt / κ + Pool.P0226.αT (ι := ι) η L T δ + Lc / (2 * (wE * γ)) + 0 +
      Pool.P0250.wP (Pool.P0250.AP P η L N G γ wE ρG T δ Ls Lc Lt κ xmin M ρ nn TT Θ) (Pool.P0250.BP P η L N G γ wE ρG Ls M)
        (Pool.P0225.withAlgG P η L N G γ wE ρG).Bt (Pool.P0225.withAlgG P η L N G γ wE ρG).D j))
  refine ⟨m, lt_of_le_of_lt (ΛPc_le P η L N G γ wE ρG T Θn j m hcB hLb hLs.le hM.le) ?_⟩
  have hw : 0 ≤ Pool.P0158.widV (m * (Pool.P0225.withAlgG P η L N G γ wE ρG).cB)
      (max 1 (Pool.P0225.withAlgG P η L N G γ wE ρG).cB) Lb :=
    Pool.P0226.widV_nonneg (le_trans zero_le_one (le_max_left _ _)) hLb
  rw [← hK]
  unfold Pool.P0250.ΛP
  linarith

end Pool.P0268.Tests
