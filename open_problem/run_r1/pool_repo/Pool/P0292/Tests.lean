import Pool.P0292.Statement
import Pool.P0289.Probe

/-! Tests for the assembly. -/

namespace Pool.P0292.Tests

open Pool.P0292 Pool.P0284
open scoped Pool.P0290 Pool.P0201 Pool.P0287 Pool.P0050

/-- The family constant is positive and at least the memory constant. -/
example : 160 * 600001 ^ 2 * 5 ^ 26 ≤ CF 0 := by unfold CF; norm_num

/-- The bad-term numeric bound at a concrete horizon (`n = 1`, `T = 8`). -/
example : (Tp 8 : ℝ) * (2 * (1 / ((Tp 8 : ℝ) + 1) ^ 2) + (Fintype.card (Pool.P0261.CpG 1 (Tp 8)) *
    (2 * ((Tp 8 : ℝ) + 1) ^ 2 * Real.exp (-Lx 1 8)) + 2 * ((Tp 8 : ℝ) + 1) ^ 2 * Real.exp (-Lx 1 8)) +
      ((Fintype.card (Pool.P0261.CpG 1 (Tp 8)) : ℝ) + 2) * (((Tp 8 : ℝ) + 1) ^ 2 * Real.exp (-Lx 1 8))) ≤ 3 :=
  Tp_badB_le 1 8

/-- **The process-horizon regret bound applied** at `n = 2`, `T = 64`, `q = 1/32` (every hypothesis discharged). -/
example (A : Pool.P0050.CoinAlg 2) (ℓ : Pool.P0001.LossSeq 2)
    (ω₀ : Pool.P0201.Yc (famM 2 64 (1 / 32) A) × Pool.P0201.Zc (famM 2 64 (1 / 32) A))
    (rc₀ : Pool.P0194.RC (famM 2 64 (1 / 32) A).P) :=
  regret_famM_le 2 64 (1 / 32) A (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) ℓ ω₀ rc₀

section Open

attribute [local instance] Pool.P0082.coinFintype

open Classical in
/-- **The open hypothesis is P0289's quantity.** At P0284's machine, the left-hand side of `GoodBound` (P0258's
`goodTermP2` with P0243's budgets `vF`, `ρF`, `rF`, averaged over the arrays) is bounded by P0289's
`exp_goodTermP2_twin`: it is at most P0289's explicit `probeK0 … + probeK1 …·(Tp·Cb)` (stated with the constants, not existentially).
So discharging `GoodBound` is exactly evaluating P0289's `K₀ + K₁·Tp·Cb` at `famM` (P0288's step 2). P0289's margin
and occupancy hypotheses are binders here (P0275/P0282/P0284 supply them at `famM`). -/
example (n T : ℕ) [NeZero n] (q : ℝ) (A : Pool.P0050.CoinAlg n) (hq : 0 < q) (hq1 : q ≤ 1 / 32)
    (ℓ : Pool.P0001.LossSeq n) (rc₀ : Pool.P0194.RC (famM n T q A).P)
    (hxr : ∀ j, Pool.P0282.xf n (Tp T) (KcF n T q) ≤ (famM n T q A).P.xr j)
    (hρ : ∀ i, 1 ≤ i → ((famM n T q A).P.Bt (i - 1) : ℝ) ≤ 2 * (famM n T q A).P.Bt i)
    (hx0 : 1 / Pool.P0191.xrN (famM n T q A).P.xr 0 ≤ (KcF n T q : ℝ))
    (hx : ∀ i, 1 ≤ i → 1 / Pool.P0191.xrN (famM n T q A).P.xr i ≤
      max (KcF n T q : ℝ) ((Tp T : ℝ) / (n * (famM n T q A).P.Bt i)))
    (hΘn : ∀ f, (famM n T q A).P.thr0 f ≤ Pool.P0261.Dp (Tp T))
    (Λbar : ℕ → ℝ) (hΛ0 : ∀ i, 0 ≤ Λbar i) (hΛa : ∀ i i', i ≤ i' → Λbar i' ≤ Λbar i)
    (hΛn : ∀ x c, (famM n T q A).P.E x ≤ c → (famM n T q A).P.Λ x c ≤
      Λbar (Pool.P0065.curT (famM n T q A).P.E (famM n T q A).P.thr0 (famM n T q A).P.D (famM n T q A).P.Bt x (c + 1))) :
      ∑ arr, Pool.P0048.wtv (Pool.P0091.pC (famM n T q A).ps (famM n T q A).q) arr *
          Pool.P0258.goodTermP2 (famM n T q A).P (Pool.P0206.sh ℓ)
            (Pool.P0082.ωsC (famM n T q A).P.E (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr)
            (Pool.P0082.φC (Tp T) (famM n T q A).P.D (famM n T q A).Lf (famM n T q A).P.K arr)
            (famM_intended n T q A hq hq1).hD (famM_intended n T q A hq hq1).hLv (famM_intended n T q A hq hq1).hlev
            rc₀ (Tp T) (Lx n T) (vF n T q A ℓ rc₀ arr) (ρF n T q A) 0 (rF n T q A ℓ rc₀ arr)
            (Pool.P0282.xf n (Tp T) (KcF n T q)) ≤
        Pool.P0289.probeK0 (famM n T q A).P (Tp T) (Lx n T) (Pool.P0282.xf n (Tp T) (KcF n T q)) (KcF n T q) 2 n
            (Tp T) (Pool.P0261.Dp (Tp T)) (Pool.P0261.Dp (Tp T)) Λbar (ρF n T q A) (Pool.P0282.xf n (Tp T) (KcF n T q)) +
          Pool.P0289.probeK1 (famM n T q A).P * ((Tp T : ℝ) * Pool.P0243.Cb (ηA n T q) (NA n T q) (NA n T q) (ηA n T q) (wEA n T q A)
          (∑ j : Fin (M0 n T q A).P.D, ((M0 n T q A).P.sl j : ℝ)) (ηA n T q)) := by
  have hK := KcF_pos n T q hq
  have hTp := Tp_pos T
  have hw : 0 < wEA n T q A := by have := wEA_ge n T q A hq hq1; linarith
  have hη := ηA_pos n T q
  have hLx := Pool.P0290.Lx_pos n T
  have hxf : 0 < Pool.P0282.xf n (Tp T) (KcF n T q) := Pool.P0290.xf_pos (n := n) (T' := Tp T) hK
  exact Pool.P0289.exp_goodTermP2_twin (M0 n T q A) (ηA n T q) (εA n T q) (LA T) (NA n T q) (NA n T q)
    (ηA n T q) (wEA n T q A) (Tp T) (famM_intended n T q A hq hq1).hD (famM_intended n T q A hq hq1).hLv
    (famM_intended n T q A hq hq1).hlev (by show 0 < NA n T q; unfold NA; omega) hη hw
    (by unfold εA; have : (0 : ℝ) < Tp T := by exact_mod_cast hTp
        positivity) hη rfl
    (famM_isLaw n T q A hq hq1) (by show 1 ≤ NA n T q; unfold NA; omega) (κ := ηA n T q) (Lc := Lx n T) hη hLx.le
    (by show Tp T ≤ 2 ^ (Nat.clog 2 T + 1); unfold Tp; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    ℓ rc₀ (Pool.P0191.layOK_sort _) (Ls := Lx n T) (xmin := Pool.P0282.xf n (Tp T) (KcF n T q)) (M := KcF n T q)
    (ρ := 2) (nn := n) (TT := Tp T) (Θ := Pool.P0261.Dp (Tp T)) hLx.le hxf
    (Pool.P0290.xf_le_one (n := n) (T' := Tp T) hK) hxr (by exact_mod_cast NeZero.pos n) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by norm_num) (fun i => Nat.two_pow_pos _) hρ hx0 hx (Pool.P0261.Dp (Tp T)) hΘn le_rfl
    (by show (0 : ℝ) ≤ 1 / (q / 2); positivity) Λbar hΛ0 hΛa hΛn _ hxf.le

end Open

end Pool.P0292.Tests
