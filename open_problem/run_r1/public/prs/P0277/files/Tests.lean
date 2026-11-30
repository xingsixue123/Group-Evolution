import Pool.P0277.Bad
import Pool.P0253.Tests
import Pool.P0251.Tests

/-! Tests for the bad-event term of the finite-twin machine. -/

namespace Pool.P0277.Tests

open Pool.P0236 Pool.P0212 Pool.P0194 Pool.P0215.Tests

/-- **`badTermP_twin_le` instantiates** on P0215's `parL` with the finite twin (`η = 1`, `ε = 1/2`, `L = 1`, `N = 2`,
`G = γ = 1`, `wE = 1/4`, `S = KM = T = 2`, `κ = 1/2`, `Ls = Lc = 5`): every hypothesis is discharged (joint
satisfiability). -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  badTermP_twin_le parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ hD_parL hLv_parL hlev_parL one_pos one_pos
    (by norm_num) (by norm_num) zero_le_one Pool.P0253.Tests.hS_parL Pool.P0253.Tests.isLaw_PG
    (show 0 < 2 by norm_num) one_pos (by norm_num [parL, Pool.P0194.Tests.par]) 2 (by norm_num) le_rfl rc₀
    (κ := 1 / 2) (by norm_num) (by norm_num) 5 5

/-- **`notFits_twin_eq`**: the twin's and the self-rounding ALG's fit-failure weights coincide on `parL`. -/
example (ℓ : Pool.P0001.LossSeq 2) (ωs : Fin 1 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin (PG parL 1 (1 / 2) 1 2 1 1 (1 / 4)).K → Fin 1 → Bool)
    (rc₀ : RC (withTwin parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2)) :=
  notFits_twin_eq parL 1 (1 / 2) 1 2 1 1 (1 / 4) 2 2 ℓ ωs φ 2 rc₀

section ArrTest

open Pool.P0201 Pool.P0221.Tests Pool.P0207.Tests2

attribute [local instance] Pool.P0082.coinFintype

/-- The finite twin of `mB.P` satisfies `IsLaw` (`withTwin` changes only ALG's fields, so this is `parBig_isLaw`). -/
theorem isLaw_twin_mB :
    (Pool.P0245.mTwin mB 1 (1 / 2) 1 2 1 1 (1 / 4) 2).P.IsLaw := parBig_isLaw

local notation "MTB" => Pool.P0245.mTwin mB 1 (1 / 2) 1 2 1 1 (1 / 4) 2

theorem mT_R : (MTB).P.R = 1 := rfl
theorem mT_θ : (MTB).P.θ = 212 := rfl
theorem mT_D : (MTB).P.D = 1 := rfl
theorem mT_Lv : (MTB).P.Lv = 2 := rfl
theorem mT_K : (MTB).P.K = 20 := rfl
theorem mT_sl (j : Fin (MTB).P.D) : (MTB).P.sl j = 53 := rfl
theorem mT_q : (MTB).q = 0 := rfl

/-- **`exp_badTermP_twin` instantiates** on P0221's `mB` (`parBig`: one thread of `53` slots of rate `1/106`,
`Ns = 53`, so `Σ_j sl_j = 53 ≤ Ns`; `ps = 1`, `q = 0`) with the finite twin (`η = 1`, `ε = 1/2`, `L = 1`, `N = 2`,
`G = γ = 1`, `wE = 1/4`, `KM = T = 2`, `κ = 1/2`, `Ls = Lc = 5`) and P0251's choices for its own test (`xmin = 1/106`,
`M00 = S' = 16`, `kk = 0`, `s0 = 2`, `δs = 0`): every hypothesis, P0253's and P0251's together, is discharged (joint
satisfiability only; the right-hand side is not small at this horizon). -/
example (ℓ : Pool.P0001.LossSeq 2) (rc₀ : RC (Pool.P0245.mTwin mB 1 (1 / 2) 1 2 1 1 (1 / 4) 2).P) :=
  exp_badTermP_twin (M0 := mB) (η := 1) (ε := 1 / 2) (L := 1) (N := 2) (G := 1) (γ := 1) (wE := 1 / 4) (KM := 2)
    (T := 2) (hD := by norm_num) (hLv := by norm_num)
    (hlev := fun r a => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a + 1 < 2
      rw [levB]; norm_num)
    (hG := one_pos) (hγ := one_pos) (hwE := by norm_num) (hε := by norm_num) (hη := one_pos)
    (hwE' := rfl) (hS := by simp) (hL := isLaw_twin_mB) (hTL := by norm_num) (hTK := le_rfl) (ℓ := ℓ) (rc₀ := rc₀)
    (κ := 1 / 2) (hκ0 := by norm_num) (hκ1 := by norm_num) (Ls := 5) (Lc := 5)
    (hlay := rfl) (hE := fun a b h => show a.val ≤ b.val from h) (hB := parBig_bt)
    (xmin := 1 / 106) (hxmin := by norm_num) (hx := fun _ => le_rfl) (hBm := by norm_num) (hR := le_rfl)
    (hT := by rw [mT_R, mT_θ]; norm_num) (M00 := 16) (kk := 0) (hM0 := by rw [mT_R]; norm_num)
    (hk := by norm_num) (hp := by rw [mT_q]; norm_num)
    (hlevLt := fun a _ r _ => by
      show Pool.P0085.levTh 0 (fun _ => 1) r a ≤ 0
      rw [levB])
    (s0 := 2) (δs := 0)
    (hs := fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F _ => ?_)
      have hF : F.card ≤ 2 := by
        have := Finset.card_le_univ F; simpa using this
      rw [ite_eq_right_iff.2 (fun h => absurd h (by omega)), mul_zero])
    (S' := 16) (hM0S := by norm_num) (hρS := by rw [mT_R, mT_K, mT_D, mT_Lv]; norm_num)
    (hsl := fun j => by rw [mT_sl, mT_D, mT_Lv]; norm_num)

end ArrTest

end Pool.P0277.Tests
