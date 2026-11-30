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

namespace Pool.P0213.Tests2

/-- Two copies on two slot positions (positions 0 and 1); position 2 is a BASE position. -/
def occU (V : Finset (Fin 2)) (y : Fin 3) : Option (Fin 2) :=
  if h : y.val < 2 then (if (⟨y.val, h⟩ : Fin 2) ∈ V then some ⟨y.val, h⟩ else none) else none

/-- A two-copy instance with P0156's test parameters (`θ` free, `R = 1`, `K = 10`, `D = 1`, `Lv = 2`), `S = 3`
positions of which two are slots, `cB = 3`. -/
noncomputable abbrev parU (θ : ℝ) : Par 2 (Fin 2) where
  E _ := 0
  thr0 _ := 0
  θ := θ
  R := 1
  K := 10
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 3
  N := 1
  occ := occU
  arm x := x
  Lw _ _ := 1
  isSlot y := decide (y.val < 2)
  isBase y := decide (y.val = 2)
  cB := 3
  Bmin := 1
  Λ _ _ := 0
  AB := Pool.P0189.Tests.flip
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  occ_slot V y x h := by
    unfold occU at h; split_ifs at h with h1 h2; simp [h1]
  occ_mem V y x h := by
    unfold occU at h; split_ifs at h with h1 h2; cases h; exact h2
  slot_base y h := by simp at h; simp; omega
  draw_mem _ _ _ _ h := by simp at h

theorem places_occU (V : Finset (Fin 2)) : Places (occU V) V := by
  refine ⟨fun y y' x hy hy' => ?_, fun x => ?_⟩
  · unfold occU at hy hy'
    split_ifs at hy hy' with h1 h2 h3 h4
    cases hy; simp only [Option.some.injEq, Fin.mk.injEq] at hy'
    exact Fin.ext hy'.symm
  · constructor
    · rintro ⟨y, hy⟩; unfold occU at hy; split_ifs at hy with h1 h2; cases hy; exact h2
    · intro hx; exact ⟨⟨x.val, by omega⟩, by simp [occU, x.isLt, hx]⟩

theorem hqc_parU (θ : ℝ) : Pool.P0189.qB (parU θ) * (parU θ).cB = 1 := by
  unfold Pool.P0189.qB
  have : (Finset.univ.filter fun y : Fin 3 => decide (y.val = 2) = true).card = 1 := by decide
  simp only [this]; norm_num

/-- Slot positions limit the layout (`card_le_slots`): here at most two members can be placed. -/
theorem card_le_two (θ : ℝ) (V : Finset (Fin 2)) : V.card ≤ 2 :=
  (Pool.P0213.card_le_slots (parU θ) V (places_occU V)).trans
    (by show (Finset.univ.filter fun y : Fin 3 => decide (y.val < 2) = true).card ≤ 2; decide)

open Classical in
/-- **`hsize_of_sizes` instantiated** (P0156's test parameters, `ps = 1/2`, `p = 0`, `s0 = 2`, `S′ = 16`,
`m = 52`, `NE = T`, `θ = 3T`): the size hypothesis of `probe_full` holds with P0156's δ. -/
theorem hsize_parU (ℓ : LossSeq 2) (T : ℕ) (ω : ℕ → RC (parU (3 * T))) :
    ∑ ω2 : Pool.P0073.SlotT T (parU (3 * T)).D 0 (parU (3 * T)).K → Fin 2 → Bool,
        Pool.P0046.bw2 (Pool.P0073.qOfT (parU (3 * T)).K (parU (3 * T)).D (1 / 2) 0) ω2 *
          (if ∀ t < T, (Pool.P0095.members (parU (3 * T)).D (parU (3 * T)).Lv (sp (parU (3 * T)) ℓ ω
            (Pool.P0073.ωsOfT (parU (3 * T)).E (parU (3 * T)).K (parU (3 * T)).D ω2)
            (Pool.P0073.φOfT (parU (3 * T)).K (parU (3 * T)).D ω2) t)).card ≤ 52 then (0 : ℝ) else 1)
      ≤ (T : ℝ) * 10 * Pool.P0042.delta 2 0 1 0 16 := by
  have hB : Pool.P0065.BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  refine le_trans (Pool.P0213.hsize_of_sizes (parU (3 * T)) ℓ (NE := T) (Lt := 0) (1 / 2) 0 ⟨by norm_num, by norm_num⟩ le_rfl
    (by norm_num) (fun _ _ => rfl) (fun _ _ _ => le_rfl) hB (by norm_num) (fun _ _ => by norm_num) (by norm_num)
    le_rfl (by simp) 16 0 (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ _ => le_rfl) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F hF => ?_)
      have : F.card ≤ 2 := (Finset.card_le_card (Finset.mem_powerset.1 hF)).trans
        ((Finset.card_le_univ _).trans (by simp))
      simp [show ¬ (2 < F.card) by omega])
    16 le_rfl (by norm_num) (by norm_num) 52 (by norm_num) T le_rfl ω) (le_of_eq ?_)
  simp

open Classical in
/-- **`probe_full` fed by `hsize_of_sizes`** on the two-copy instance (joint satisfiability of the whole chain;
`hlay` holds for every member set). -/
theorem probe_full_parU (ℓ : LossSeq 2) (T : ℕ) (rc0 : RC (parU (3 * T))) :
    ∑ ω2 : Pool.P0073.SlotT T (parU (3 * T)).D 0 (parU (3 * T)).K → Fin 2 → Bool,
        Pool.P0046.bw2 (Pool.P0073.qOfT (parU (3 * T)).K (parU (3 * T)).D (1 / 2) 0) ω2 *
        Pool.P0129.expect (Pool.P0187.nu (parU (3 * T)) (by norm_num) (by norm_num)) T (fun ω =>
          ∑ t ∈ range T, ∑ y : Fin (parU (3 * T)).S, Pool.P0187.probeVal (parU (3 * T)) ℓ
            (Pool.P0073.ωsOfT (parU (3 * T)).E (parU (3 * T)).K (parU (3 * T)).D ω2)
            (Pool.P0073.φOfT (parU (3 * T)).K (parU (3 * T)).D ω2) (Pool.P0187.ext (parU (3 * T)) rc0 ω) t y)
      ≤ (0 + Wd (parU (3 * T)) 1 T + (parU (3 * T)).Bmin) *
          (1 / 2 * ((univ.filter (fun x => (parU (3 * T)).E x < T)).card : ℝ))
        + ((parU (3 * T)).S : ℝ) * T * ((Fintype.card (Fin 2) : ℝ) * ((T : ℝ) + 1) * Real.exp (-1)
          + (T : ℝ) * 10 * Pool.P0042.delta 2 0 1 0 16) :=
  Pool.P0213.probe_full (parU (3 * T)) ℓ (by norm_num) (by norm_num) rc0 (1 / 2) 0 (by norm_num) (by norm_num) T
    le_rfl 52 (fun V _ => places_occU V) _ (hsize_parU ℓ T) (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    (by norm_num) (fun _ _ => rfl) (hqc_parU _) 0 le_rfl (fun _ _ => le_rfl) one_pos

end Pool.P0213.Tests2
