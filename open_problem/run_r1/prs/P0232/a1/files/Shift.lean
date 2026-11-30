import Pool.P0186.RecCert
import Pool.P0158.FreedV

/-!
# Interval-scale `htrue` widths fit P0186's constant `Ψ` (AM-GM shift)

P0186's `ActHyp.htrue` asks `Σ_{[s,s')} Atrue ≤ Σ_{[s,s')} A + Ψ` with ONE constant `Ψ`, which P0186's walk bound
charges once per record. An interval-scale bound `Σ Atrue ≤ Σ A + widV((s'−s)·ρ, ρ, L) + Σ bias` (P0224's shape) used
with `Ψ := widV(T·ρ, ρ, L)` gives a horizon-scale constant (≈ √T per record, ≈ n√T in total). Splitting
`2√(L·len·ρ) ≤ ε·len + L·ρ/ε` instead, and moving `ε + bias` per round into ALG's loss `A` and the variance term `V`
(both enter P0186's learner inequalities only in the combination `Σ A ≤ … + Σ V`), gives an `ActHyp` with the
constant `Ψ' = L·ρ/ε + 2ρL`, at the price of `Σ_u (ε + bias_u)` in the final bound.
-/

namespace Pool.P0232

/-- AM-GM: `widV(len·ρ, ρ, L) ≤ ε·len + L·ρ/ε + 2ρL` for `ε > 0`, `len, ρ, L ≥ 0`. -/
theorem widV_le_amgm {len ρ L ε : ℝ} (hlen : 0 ≤ len) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hε : 0 < ε) :
    Pool.P0158.widV (len * ρ) ρ L ≤ ε * len + L * ρ / ε + 2 * ρ * L := by
  unfold Pool.P0158.widV
  have hx : 0 ≤ ε * len := mul_nonneg hε.le hlen
  have hy : 0 ≤ L * ρ / ε := div_nonneg (mul_nonneg hL hρ) hε.le
  have hprod : len * ρ * L = (ε * len) * (L * ρ / ε) := by field_simp
  have hs : 2 * Real.sqrt (len * ρ * L) ≤ ε * len + L * ρ / ε := by
    rw [hprod, Real.sqrt_mul hx]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (Real.sqrt (ε * len) - Real.sqrt (L * ρ / ε))]
  linarith

section Shift

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E : ι → ℕ} {thr0 : ι → ℕ} {θ : ℝ}
  {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
  {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
  {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}

open Finset

/-- **Shift.** If `ActHyp` holds with some `Ψ` and, on every interval, `Σ Atrue ≤ Σ A + widV((s'−s)·ρ, ρ, L)
+ Σ bias`, then `ActHyp` holds with `A' = A + ε + bias`, `V' = V + ε + bias` and the constant
`Ψ' = L·ρ/ε + 2ρL` (all other data unchanged). -/
theorem actHyp_shift {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ}
    {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (bias : ℕ → ℝ) {ρ L ε : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hε : 0 < ε)
    (htrueW : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤
      ∑ u ∈ Ico s s', A u + Pool.P0158.widV (((s' - s : ℕ) : ℝ) * ρ) ρ L + ∑ u ∈ Ico s s', bias u) :
    Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI (fun u => A u + (ε + bias u)) Atrue
      (fun u => V u + (ε + bias u)) cB drawn bpol Bhat α Γ (L * ρ / ε + 2 * ρ * L) W WD WB where
  hL f s s' hss hP := by
    have h := H.hL f s s' hss hP
    simp only [Finset.sum_add_distrib]
    linarith
  hIX := H.hIX
  hlo := H.hlo
  hLB s s' hss := by
    have h := H.hLB s s' hss
    simp only [Finset.sum_add_distrib]
    linarith
  hIXB := H.hIXB
  hDr := H.hDr
  hBh := H.hBh
  htrue s s' hss := by
    have h := htrueW s s' hss
    have hw := widV_le_amgm (len := ((s' - s : ℕ) : ℝ)) (Nat.cast_nonneg _) hρ hL hε
    have hlen : ∑ _u ∈ Ico s s', ε = ε * ((s' - s : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    simp only [Finset.sum_add_distrib, hlen]
    linarith
  hfake := H.hfake
  haux := H.haux

/-- **Shift with an interval-linear learner constant.** If moreover ALG's learner inequalities hold with
`α0 + κ·(s'−s)` (a constant plus a per-round part, e.g. a per-round rounding error), then `ActHyp` holds with the
constant `α0`, `A' = A + ε + bias` and `V' = V + ε + bias + κ` (`κ ≥ 0` is charged per round in `V'`). -/
theorem actHyp_shift_lin {ℓ cI : ℕ → ι → ℝ} {A Atrue V cB drawn bpol Bhat : ℕ → ℝ} {α Γ Ψ : ℝ}
    {W WD WB : ℕ → ℝ}
    (H : Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI A Atrue V cB drawn bpol Bhat α Γ Ψ W WD WB)
    (bias : ℕ → ℝ) {ρ L ε α0 κ : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hLlin : ∀ f s s', s ≤ s' → Pool.P0186.PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α0 + κ * ((s' - s : ℕ) : ℝ) + ∑ u ∈ Ico s s', V u)
    (hLBlin : ∀ s s', s ≤ s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cB u + α0 + κ * ((s' - s : ℕ) : ℝ) + ∑ u ∈ Ico s s', V u)
    (htrueW : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤
      ∑ u ∈ Ico s s', A u + Pool.P0158.widV (((s' - s : ℕ) : ℝ) * ρ) ρ L + ∑ u ∈ Ico s s', bias u) :
    Pool.P0186.ActHyp E thr0 θ R K D Lv Bt lev upd aux0 ωs φ ℓ cI (fun u => A u + (ε + bias u)) Atrue
      (fun u => V u + (ε + bias u) + κ) cB drawn bpol Bhat α0 Γ (L * ρ / ε + 2 * ρ * L) W WD WB where
  hL f s s' hss hP := by
    have h := hLlin f s s' hss hP
    have hlen : ∑ _u ∈ Ico s s', κ = κ * ((s' - s : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    simp only [Finset.sum_add_distrib, hlen]
    linarith
  hIX := H.hIX
  hlo := H.hlo
  hLB s s' hss := by
    have h := hLBlin s s' hss
    have hlen : ∑ _u ∈ Ico s s', κ = κ * ((s' - s : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    simp only [Finset.sum_add_distrib, hlen]
    linarith
  hIXB := H.hIXB
  hDr := H.hDr
  hBh := H.hBh
  htrue s s' hss := (actHyp_shift H bias hρ hL hε htrueW).htrue s s' hss
  hfake := H.hfake
  haux := H.haux

end Shift

end Pool.P0232
