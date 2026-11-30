import Pool.P0276.Bad
import Pool.P0263.AbsorbSplit

/-!
# Tests for P0276
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0065

namespace Pool.P0276.Tests

attribute [local instance] Pool.P0082.coinFintype

/-- Positive control of `exp_term_le`: `T = 1`, `c = 6`, `L = 3·log 2 + log 6` gives `6·4·e^{−L} ≤ 1/2`. -/
example : (6 : ℝ) * ((((1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-(3 * Real.log (((1 : ℕ) : ℝ) + 1) + Real.log 6))) ≤
    1 / (((1 : ℕ) : ℝ) + 1) :=
  exp_term_le (by norm_num) le_rfl

/-- **Negative control** for `exp_term_le`: without the lower bound on `L` (here `L = 0`, `T = 1`, `c = 1`) the
conclusion is false: `1·4·e^0 = 4 > 1/2`. -/
theorem exp_term_needs_L : ¬ ((1 : ℝ) * ((((1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-0)) ≤ 1 / (((1 : ℕ) : ℝ) + 1)) := by
  norm_num

/-- `badExp_le` at `ι = Fin 2`, `T = 3`, `L = 3·log 4 + log 6`. -/
example : (Fintype.card (Fin 2) : ℝ) * (2 * (((3 : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (-(3 * Real.log (((3 : ℕ) : ℝ) + 1) + Real.log (2 * Fintype.card (Fin 2) + 2)))) +
    2 * (((3 : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (-(3 * Real.log (((3 : ℕ) : ℝ) + 1) + Real.log (2 * Fintype.card (Fin 2) + 2))) ≤
    1 / (((3 : ℕ) : ℝ) + 1) :=
  badExp_le le_rfl

/-- `avg_le` on a two-point weight: `½·1 + ½·3 ≤ ½·0 + ½·2 + 1`. -/
example : ∑ a : Fin 2, (fun _ => (1 / 2 : ℝ)) a * (fun a : Fin 2 => if a = 0 then (1 : ℝ) else 3) a ≤
    ∑ a : Fin 2, (fun _ => (1 / 2 : ℝ)) a * (fun a : Fin 2 => if a = 0 then (0 : ℝ) else 2) a + 1 :=
  avg_le _ _ _ 1 (fun _ => by norm_num) (by simp) (fun a => by fin_cases a <;> simp <;> norm_num)

section Compose

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι)

open Classical in
/-- **Composition check (generic `P`).** P0257's `sum_not_fitAll_le` is accepted verbatim as `badTermP_avg`'s
hypothesis `hB`, giving `E_arr[badTermP] ≤ ovfB + exponential terms + E_arr[P(¬AlgOK)]` under P0185/P0257's
hypotheses. -/
example (hlay : P.lay = sortLay P.sl) (hL : P.IsLaw) (hN : 0 < P.N) {T Lt : ℕ}
    (ℓ : LossSeq n) (rc₀ : RC P) {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hE : Monotone P.E) (hB : BtHyp P.D P.Bt) (hLv : 0 < P.Lv)
    (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    {xmin : ℝ} (hxmin : 0 < xmin) (hx : ∀ j, xmin ≤ P.xr j) (hBm : (1 : ℝ) ≤ 1 / xmin)
    (hR : 1 ≤ P.R) (hT : 1 / xmin * T ≤ 2 ^ (P.R - 1) * P.θ) (M0 : ℝ) (kk : ℕ) (hM0 : 16 * P.R ≤ M0)
    (hk : 4 * P.R * kk ≤ M0) (hp : q * (Real.exp 1 - 1) ≤ 1 / (32 * P.R))
    (hlevLt : ∀ a < T, ∀ r < P.D, P.lev r a ≤ Lt) (s0 : ℕ) (δs : ℝ)
    (hs : ∀ a r : ℕ, a < T → r < P.D →
      ∑ F ∈ (Finset.univ.filter fun c => P.E c = a ∧ P.thr0 c = r).powerset,
        ps ^ F.card * (1 - ps) ^ ((Finset.univ.filter fun c => P.E c = a ∧ P.thr0 c = r).card - F.card) *
          (if s0 < F.card then 1 else 0) ≤ δs)
    (S' : ℕ) (hM0S : M0 ≤ S')
    (hρS : (1 - 1 / (4 * P.R : ℝ)) ^ P.K * ((S' : ℝ) + (s0 + P.D * P.Lv * S')) ≤ S')
    (hsl : ∀ j, (P.D : ℝ) * ((s0 + P.D * P.Lv * S') + (P.Lv - 1 : ℕ) * S') + P.D * s0 + 1 ≤ P.sl j)
    (L ρ₀ c : ℝ) (v : (Pool.P0082.SlotC T P.D Lt P.K × ι → Bool) → (ℕ → RC P) → ℕ → ℝ)
    (r : (Pool.P0082.SlotC T P.D Lt P.K × ι → Bool) → (ℕ → RC P) → ι → ℕ → ℝ) :
    ∑ ω2, Pool.P0048.wtv (Pool.P0091.pC (NE := T) (D := P.D) (Lt := Lt) (K := P.K) ps q) ω2 *
      Pool.P0246.badTermP P ℓ (Pool.P0082.ωsC P.E T P.D Lt P.K ω2) (Pool.P0082.φC T P.D Lt P.K ω2) rc₀ T L
        (v ω2) ρ₀ c (r ω2) ≤
    (T * P.D * δs + T * P.D * (Lt + 1) * P.K * Pool.P0042.delta (Fintype.card ι) q P.R kk M0) +
      (Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)) + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)) +
      ∑ ω2, Pool.P0048.wtv (Pool.P0091.pC (NE := T) (D := P.D) (Lt := Lt) (K := P.K) ps q) ω2 *
        ∑ ω : Fin T → RC P, Pool.P0202.pw (wR P) ω *
          (if Pool.P0228.AlgOK P ℓ (Pool.P0082.ωsC P.E T P.D Lt P.K ω2) (Pool.P0082.φC T P.D Lt P.K ω2) T
              (v ω2 (Pool.P0210.extR P rc₀ ω)) ρ₀ c (r ω2 (Pool.P0210.extR P rc₀ ω)) (Pool.P0210.extR P rc₀ ω)
            then 0 else 1) :=
  badTermP_avg P hL ℓ rc₀ hps hq0 hq1 L ρ₀ c v r _
    (Pool.P0257.sum_not_fitAll_le P hlay hL hN ℓ rc₀ hps hq0 hq1 hE hB hLv hlev hxmin hx hBm hR hT M0 kk hM0 hk hp
      hlevLt s0 δs hs S' hM0S hρS hsl)

end Compose

section Machine

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : Pool.P0201.MPar n ι)

open Classical in
/-- **Machine form.** The array average of `badTermP` exactly as it appears in P0263's `regret_le_absorbedS`
(arrays `Arr (pp m) T`, law `pC m.ps m.q`, shifted losses `sh ℓ`, array-dependent budgets) is an instance of
`badTermP_avg` (with `P := m.P`, `Lt := m.Lf`). -/
example {T : ℕ} (hL : m.P.IsLaw) (ℓ : LossSeq n) (rc₀ : RC m.P) (L ρ₀ c : ℝ)
    (v : (Pool.P0116.Arr (Pool.P0201.pp m) T → Bool) → (ℕ → RC m.P) → ℕ → ℝ)
    (r : (Pool.P0116.Arr (Pool.P0201.pp m) T → Bool) → (ℕ → RC m.P) → ι → ℕ → ℝ) (B : ℝ)
    (hB : ∑ arr : Pool.P0116.Arr (Pool.P0201.pp m) T → Bool, Pool.P0048.wtv (Pool.P0091.pC m.ps m.q) arr *
      ∑ rc : Fin T → RC m.P, Pool.P0202.pw (wR m.P) rc *
        (if Pool.P0257.FitAll m.P T (Pool.P0206.sh ℓ) rc₀ (Pool.P0082.ωsC m.P.E T m.P.D m.Lf m.P.K arr)
            (Pool.P0082.φC T m.P.D m.Lf m.P.K arr) rc then 0 else 1) ≤ B) :
    ∑ arr : Pool.P0116.Arr (Pool.P0201.pp m) T → Bool, Pool.P0048.wtv (Pool.P0091.pC m.ps m.q) arr *
      Pool.P0246.badTermP m.P (Pool.P0206.sh ℓ) (Pool.P0082.ωsC m.P.E T m.P.D m.Lf m.P.K arr)
        (Pool.P0082.φC T m.P.D m.Lf m.P.K arr) rc₀ T L (v arr) ρ₀ c (r arr) ≤
    B + (Fintype.card ι * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)) + 2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)) +
      ∑ arr : Pool.P0116.Arr (Pool.P0201.pp m) T → Bool, Pool.P0048.wtv (Pool.P0091.pC m.ps m.q) arr *
        ∑ ω : Fin T → RC m.P, Pool.P0202.pw (wR m.P) ω *
          (if Pool.P0228.AlgOK m.P (Pool.P0206.sh ℓ) (Pool.P0082.ωsC m.P.E T m.P.D m.Lf m.P.K arr)
              (Pool.P0082.φC T m.P.D m.Lf m.P.K arr) T
              (v arr (Pool.P0210.extR m.P rc₀ ω)) ρ₀ c (r arr (Pool.P0210.extR m.P rc₀ ω)) (Pool.P0210.extR m.P rc₀ ω)
            then 0 else 1) :=
  badTermP_avg (T := T) (Lt := m.Lf) (ps := m.ps) (q := m.q) m.P hL (Pool.P0206.sh ℓ) rc₀ m.hps m.hq.1 m.hq.2
    L ρ₀ c v r B hB

end Machine

end Pool.P0276.Tests
