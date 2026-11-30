import Pool.P0213.Full
import Pool.P0204.Tests

open Finset Pool.P0001 Pool.P0050 Pool.P0181 Pool.P0204 Pool.P0204.Tests

namespace Pool.P0213.Tests

open Classical in
/-- In the one-copy instance, member sets have at most one element, so the size indicator vanishes (`δ = 0`). -/
theorem hsize_parT (ℓ : LossSeq 2) (T : ℕ) (ω : ℕ → RC (parT 2)) :
    ∑ ω2 : Pool.P0073.SlotT T (parT 2).D 0 (parT 2).K → Fin 1 → Bool,
        Pool.P0046.bw2 (Pool.P0073.qOfT (parT 2).K (parT 2).D (1 / 2) (1 / 2)) ω2 *
          (if ∀ t < T, (Pool.P0095.members (parT 2).D (parT 2).Lv (sp (parT 2) ℓ ω
            (Pool.P0073.ωsOfT (parT 2).E (parT 2).K (parT 2).D ω2) (Pool.P0073.φOfT (parT 2).K (parT 2).D ω2) t)).card
              ≤ 1 then (0 : ℝ) else 1) ≤ 0 := by
  refine le_of_eq (Finset.sum_eq_zero fun ω2 _ => ?_)
  rw [if_pos (fun t _ => (Finset.card_le_univ _).trans (by simp)), mul_zero]

/-- **`probe_full` instantiated** (joint satisfiability; `m = 1`, `δ = 0`, `ps = p = 1/2`, `NE = T`). -/
theorem probe_full_parT (ℓ : LossSeq 2) (T : ℕ) (rc0 : RC (parT 2)) :
    ∑ ω2 : Pool.P0073.SlotT T (parT 2).D 0 (parT 2).K → Fin 1 → Bool,
        Pool.P0046.bw2 (Pool.P0073.qOfT (parT 2).K (parT 2).D (1 / 2) (1 / 2)) ω2 *
        Pool.P0129.expect (Pool.P0187.nu (parT 2) (by norm_num) (by norm_num)) T (fun ω =>
          ∑ t ∈ range T, ∑ y : Fin (parT 2).S, Pool.P0187.probeVal (parT 2) ℓ
            (Pool.P0073.ωsOfT (parT 2).E (parT 2).K (parT 2).D ω2) (Pool.P0073.φOfT (parT 2).K (parT 2).D ω2)
            (Pool.P0187.ext (parT 2) rc0 ω) t y)
      ≤ (0 + Wd (parT 2) 1 T + (parT 2).Bmin) * (1 / 2 * ((univ.filter (fun x => (parT 2).E x < T)).card : ℝ))
        + ((parT 2).S : ℝ) * T * ((Fintype.card (Fin 1) : ℝ) * ((T : ℝ) + 1) * Real.exp (-1) + 0) :=
  Pool.P0213.probe_full (parT 2) ℓ (by norm_num) (by norm_num) rc0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) T
    le_rfl 1 (fun V _ => places_occT V) 0 (hsize_parT ℓ T) (by norm_num) (by norm_num) hlev_parT (by norm_num)
    (fun _ _ => rfl) hqc_parT 0 le_rfl (fun _ _ => le_rfl) one_pos

end Pool.P0213.Tests
