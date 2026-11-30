import Pool.P0178.UnitLaw

/-! Tests for multiplicity layouts and the unit-draw law step. -/

namespace Pool.P0178.Tests

open Finset Pool.P0178

/-- Member `0` holds two slots, members `1, 2` one each. -/
def m3 : ℕ → Fin 3 → ℕ := fun _ x => if x = 0 then 2 else 1

theorem s02 : (({0, 2} : Finset (Fin 3)).sort (· ≤ ·)) = [0, 2] := by
  have h := Finset.sort_insert (s := ({2} : Finset (Fin 3))) (a := 0) (r := (· ≤ ·)) (by decide) (by decide)
  rw [Finset.sort_singleton] at h
  exact h

theorem s01 : (({0, 1} : Finset (Fin 3)).sort (· ≤ ·)) = [0, 1] := by
  have h := Finset.sort_insert (s := ({1} : Finset (Fin 3))) (a := 0) (r := (· ≤ ·)) (by decide) (by decide)
  rw [Finset.sort_singleton] at h
  exact h

theorem l02 : Pool.P0105.lastList (0 : Fin 3) {0, 2} = [2, 0] := by
  unfold Pool.P0105.lastList
  rw [show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide, Finset.sort_singleton, if_pos (by decide)]; rfl

theorem l01 : Pool.P0105.lastList (0 : Fin 3) {0, 1} = [1, 0] := by
  unfold Pool.P0105.lastList
  rw [show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide, Finset.sort_singleton, if_pos (by decide)]; rfl

theorem fits02 : MFits 4 m3 0 {0, 2} := by unfold MFits; decide

/-- Block layout of `[0, 2]` with `m3`: positions `0, 1 ↦ 0`, `2 ↦ 2`, `3 ↦ none`. -/
example : blockAt (m3 0) [0, 2] 0 = some 0 ∧ blockAt (m3 0) [0, 2] 1 = some 0 ∧ blockAt (m3 0) [0, 2] 2 = some 2 ∧
    blockAt (m3 0) [0, 2] 3 = none := by decide

/-- Slot counts: in 4 slots, `0` holds 2, `2` holds 1, `1` (not listed) holds none. -/
example : (univ.filter (fun y : Fin 4 => mOcc 4 (m3 0) [0, 2] y = some 0)).card = 2 ∧
    (univ.filter (fun y : Fin 4 => mOcc 4 (m3 0) [0, 2] y = some 2)).card = 1 ∧
    (univ.filter (fun y : Fin 4 => mOcc 4 (m3 0) [0, 2] y = some 1)).card = 0 := by decide

/-- Positive control: `{0, 2}` fits in 4 slots, so entry order and copy-last (`c = 0`) are multi-compatible
although `0` sits first in one layout and last in the other. -/
example : Pool.P0163.MCompat (mSort 4 m3 0 {0, 2}) (mLast 4 m3 0 0 {0, 2}) :=
  mcompat_sort_last 4 m3 0 0 {0, 2} fits02

/-- The two layouts really differ (copy `0` moved to the end). -/
example : mSort 4 m3 0 {0, 2} 0 = some 0 ∧ mLast 4 m3 0 0 {0, 2} 0 = some 2 := by
  unfold mSort mLast; rw [s02, l02]; decide

/-- **Negative control: without the fit the layouts are not multi-compatible.** With 2 slots, `{0, 1}` needs 3:
entry order shows only `0` (twice), copy last (`c = 0`) shows `1` and then one slot of `0`. Hence the cap
(`capM`) and the fits path in `law_vec_sort_last`. -/
example : ¬ Pool.P0163.MCompat (mSort 2 m3 0 {0, 1}) (mLast 2 m3 0 0 {0, 1}) := by
  intro h
  have := h (some 1)
  unfold mSort mLast at this
  rw [s01, l01] at this
  have e1 : (univ.filter (fun y : Fin 2 => mOcc 2 (m3 0) [0, 1] y = some 1)).card = 0 := by decide
  have e2 : (univ.filter (fun y : Fin 2 => mOcc 2 (m3 0) [1, 0] y = some 1)).card = 1 := by decide
  have : (0 : ℕ) = 1 := by
    rw [← e1, ← e2]
    convert this using 3
  exact absurd this (by decide)

/-- The capped layouts are multi-compatible even when the members do not fit (both observe nothing). -/
example : Pool.P0163.MCompat (capM 2 m3 (mSort 2 m3) 0 {0, 1}) (capM 2 m3 (mLast 2 m3 0) 0 {0, 1}) :=
  mcompat_cap 2 m3 0 0 {0, 1}

/-- Copy last: the slots of a member other than the copy do not depend on the copy's presence. -/
example (y : Fin 4) :
    mLast 4 m3 0 0 {0, 2} y = some 2 ↔ mLast 4 m3 0 0 (({0, 2} : Finset (Fin 3)).erase 0) y = some 2 :=
  mLast_erase 4 m3 0 0 {0, 2} y (by decide)

/-- Unit observations: per-round slot permutations relabel the slot vectors of a unit. -/
example : Relab (μV 4 3) (vecLay (mSort 4 m3 0) {0, 2})
    (vecLay (mLast 4 m3 0 0) {0, 2}) :=
  relab_vec _ _ _ (mcompat_sort_last 4 m3 0 0 {0, 2} fits02)

/-- A concrete unit update: each member's data grow by the number of rounds of the unit in which it is observed. -/
noncomputable def cntU : ℕ → (ℕ → ℕ → Finset (Fin 3)) → (Fin 3 → ℕ → ℝ) → Unit → (Fin 2 → Option (Fin 3)) →
    (Fin 3 → ℝ) × Unit :=
  fun _ _ _ _ o => (fun x => ∑ r, if o r = some x then 1 else 0, ())

open Classical in
/-- **`law_vec_sort_last` instantiated**: for the update `cntU`, 2 rounds per unit, 4 slots, multiplicities `m3`,
copy `c = 0`, and the event "member `2` has positive data at unit `T`", entry order and copy last give the same
probability on fitting paths. -/
example (E thr0 : Fin 3 → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (ωs : Fin 3 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → Fin 3 → Bool) (T : ℕ) :
    ∑ ω : Fin T → Fin 2 → Fin 4, Pool.P0070.wR (μV 4 2) ω *
        (if FitsPath E thr0 θ R K D Lv Bt lev cntU () ωs φ (MFits 4 m3) (fun a => vecLay (mSort 4 m3 a)) T (extD ω) ∧
            0 < (traj E thr0 θ R K D Lv Bt lev cntU () ωs φ (fun a => vecLay (mSort 4 m3 a)) T (extD ω) T).est 2 T
          then 1 else 0) =
      ∑ ω : Fin T → Fin 2 → Fin 4, Pool.P0070.wR (μV 4 2) ω *
        (if FitsPath E thr0 θ R K D Lv Bt lev cntU () ωs φ (MFits 4 m3) (fun a => vecLay (mLast 4 m3 0 a)) T
              (extD ω) ∧
            0 < (traj E thr0 θ R K D Lv Bt lev cntU () ωs φ (fun a => vecLay (mLast 4 m3 0 a)) T (extD ω) T).est 2 T
          then 1 else 0) :=
  law_vec_sort_last E thr0 θ R K D Lv Bt lev 4 2 cntU () ωs φ m3 0 T
    (fun tr => 0 < (tr T).est 2 T)

open Classical in
/-- **`law_traj` instantiated** with the capped multiplicity layouts (related by `relab_vec` and `mcompat_cap` at every
unit and member set), the update `cntU`, and the same event. -/
example (E thr0 : Fin 3 → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (ωs : Fin 3 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → Fin 3 → Bool) (T : ℕ) :
    ∑ ω : Fin T → Fin 2 → Fin 4, Pool.P0070.wR (μV 4 2) ω *
        (if 0 < (traj E thr0 θ R K D Lv Bt lev cntU () ωs φ (fun a => vecLay (capM 4 m3 (mLast 4 m3 0) a)) T
          (extD ω) T).est 2 T then 1 else 0) =
      ∑ ω : Fin T → Fin 2 → Fin 4, Pool.P0070.wR (μV 4 2) ω *
        (if 0 < (traj E thr0 θ R K D Lv Bt lev cntU () ωs φ (fun a => vecLay (capM 4 m3 (mSort 4 m3) a)) T
          (extD ω) T).est 2 T then 1 else 0) := by
  classical
  exact law_traj E thr0 θ R K D Lv Bt lev cntU () ωs φ (μV 4 2)
    (fun a => vecLay (capM 4 m3 (mSort 4 m3) a)) (fun a => vecLay (capM 4 m3 (mLast 4 m3 0) a))
    (fun a V => relab_vec _ _ V (mcompat_cap 4 m3 0 a V)) T
    (fun tr => if 0 < (tr T).est 2 T then 1 else 0)

end Pool.P0178.Tests
