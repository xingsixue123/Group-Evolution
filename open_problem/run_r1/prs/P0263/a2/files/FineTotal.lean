import Pool.P0256.Split
import Pool.P0263.FineCount

/-!
# The fine-thread part of the split credit, in closed form

`Σ_{j ∈ fine} x_j·Σ_{(x,t) ∈ Wj}(t − E x) ≤ Σ_{j ∈ fine} x_j·S'·(T / Bt j + 1)·2·Bt j` for halving epochs.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0176 Pool.P0065

namespace Pool.P0263

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)
  (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)

open Classical in
/-- **Fine threads cost `≲ 2S'·x_j·(T + Bt j)` each.** With P0065's `BtHyp`, epochs halving below thread `Θn` and entry
threads `≤ Θn`: `Σ_{j ∈ fine} x_j·Σ_{(x,t) ∈ Wj}(t − E x) ≤ Σ_{j ∈ fine} x_j·S'·(T / Bt j + 1)·(2·Bt j)`. -/
theorem fine_total_le (ω : ℕ → RC P) (T : ℕ) (hlay : Pool.P0191.LayOK P.sl P.lay)
    (hfit : ∀ t < T, Fits P.Lv P.sl (sp P ℓ ω ωs φ t)) (hxr : ∀ j, 0 ≤ P.xr j) (hB : BtHyp P.D P.Bt)
    (Θn : ℕ) (hhalf : ∀ k, k + 2 ≤ Θn → 2 * P.Bt (k + 1) ≤ P.Bt k) (hΘ : ∀ x, P.thr0 x ≤ Θn)
    (fine : Fin P.D → Prop) [DecidablePred fine] :
    ∑ j ∈ univ.filter fine, P.xr j *
        ∑ i ∈ Pool.P0223.Wj P ℓ ωs φ hD hLv hlev ω T j, ((i.2 - P.E i.1 : ℕ) : ℝ) ≤
      ∑ j ∈ univ.filter fine, P.xr j * ((∑ j : Fin P.D, (P.sl j : ℝ)) *
        ((T / P.Bt j + 1 : ℕ) : ℝ) * ((2 * P.Bt j : ℕ) : ℝ)) := by
  refine (Pool.P0256.fine_le P ℓ ωs φ hD hLv hlev ω T hlay hfit hxr hB.pos Θn hΘ fine).trans ?_
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hxr j)
  have hS0 : 0 ≤ ∑ j : Fin P.D, (P.sl j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have h1 : (((range T).filter (fun t => canonT P.D P.Bt t = j)).card : ℝ) ≤ ((T / P.Bt j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Pool.P0263.card_canonT_le hB T j
  have h2 : ((∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) : ℕ) : ℝ) ≤ ((2 * P.Bt j : ℕ) : ℝ) := by
    exact_mod_cast Pool.P0263.sum_Bt_le j.1 Θn hhalf
  have h3 : (0 : ℝ) ≤ ((range T).filter (fun t => canonT P.D P.Bt t = j)).card := Nat.cast_nonneg _
  calc (∑ j : Fin P.D, (P.sl j : ℝ)) * ((range T).filter (fun t => canonT P.D P.Bt t = j)).card *
        ((∑ k ∈ Finset.Icc (j.1 + 1) Θn, P.Bt (k - 1) : ℕ) : ℝ)
      ≤ (∑ j : Fin P.D, (P.sl j : ℝ)) * ((range T).filter (fun t => canonT P.D P.Bt t = j)).card *
          ((2 * P.Bt j : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hS0 h3)
    _ ≤ (∑ j : Fin P.D, (P.sl j : ℝ)) * ((T / P.Bt j + 1 : ℕ) : ℝ) * ((2 * P.Bt j : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hS0) (Nat.cast_nonneg _)

end Pool.P0263
