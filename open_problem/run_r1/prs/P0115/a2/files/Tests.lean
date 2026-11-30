import Pool.P0115.FOFreed
import Pool.P0105.Tests

/-! Tests for P0115. -/

namespace Pool.P0115.Tests

open Pool.P0105

/-- A concrete slot process: one copy, one slot, always present and always in slot `0`. -/
def Vf1 : (u : ℕ) → (Fin u → Fin 1) → Finset (Fin 1) := fun _ _ => {0}
def ocf1 : (u : ℕ) → (Fin u → Fin 1) → Fin 1 → Option (Fin 1) := fun _ _ _ => some 0

theorem layout1 : SlotLayout 1 Vf1 ocf1 := by
  intro u h _ g _
  simp [Vf1, ocf1]

/-- **Positive control:** `errIncr_freedman` applies to the concrete process (`κ = 1`, unit losses, unit weights):
`P(Σ errIncr − T ≥ x) ≤ e^{−x}`. Here the observation is deterministic and every increment is `0`. -/
example (ν : PMF (Fin 1)) (hν : ∀ z, (ν z).toReal = 1 / (1 : ℕ)) (T : ℕ) (x : ℝ) :
    Pool.P0092.probGe ν T (fun ω => Pool.P0092.runSum (errIncr 1 (fun _ _ => 1) Vf1 ocf1 (fun _ _ => 1)) T ω -
      1 * ∑ u ∈ Finset.range T, ((1 : ℕ) : ℝ) * ∑ x' : Fin 1, ((fun _ _ => (1 : ℝ)) u x') ^ 2) (x / 1) ≤
      Real.exp (-x) :=
  errIncr_freedman 1 (fun _ _ => 1) Vf1 ocf1 ν hν layout1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) one_pos (by norm_num) T x

/-- The second-moment bound on the concrete process: the increment is `0`, so its second moment `0 ≤ s·Σw² = 1`. -/
example (u : ℕ) (h : Fin u → Fin 1) :
    ∑ z : Fin 1, (1 / ((1 : ℕ) : ℝ)) * errIncr 1 (fun _ _ => 1) Vf1 ocf1 (fun _ _ => 1) u (Fin.snoc h z) ^ 2 ≤
      ((1 : ℕ) : ℝ) * ∑ x : Fin 1, ((fun _ _ => (1 : ℝ)) u x) ^ 2 :=
  errIncr_sq 1 (fun _ _ => 1) Vf1 ocf1 layout1 (fun _ _ => by norm_num) (fun _ _ => 1) u h

/-- The tuning inequality at `s = 2`, `len = 8`, `x = 1`: `κ = min (1/2) (1/4) = 1/4` and
`κ·s·len + x/κ = 4 + 4 = 8 ≤ 2·√16 + 4 = 12`. -/
example : min (1 / (2 : ℝ)) (Real.sqrt (1 / (2 * 8))) * (2 * 8) + 1 / min (1 / (2 : ℝ)) (Real.sqrt (1 / (2 * 8))) ≤
    2 * Real.sqrt (2 * 8 * 1) + 2 * 2 * 1 :=
  (tune_le (sR := 2) (len := 8) (x := 1) (by norm_num) (by norm_num) (by norm_num)).2.2

/-! ### A genuinely random process (`s = 2`): one copy, always a member, in slot `0` of `2`

The increment is `2·1 − 1 = 1` on slot `0` and `0 − 1 = −1` on slot `1`, so the variance part of
`errIncr_freedman` is exercised (the conditional second moment is `1`, the budget `s·Σw² = 2`). -/

def V2 : (u : ℕ) → (Fin u → Fin 2) → Finset (Fin 1) := fun _ _ => {0}
def oc2 : (u : ℕ) → (Fin u → Fin 2) → Fin 2 → Option (Fin 1) := fun _ _ y => if y = 0 then some 0 else none

theorem layout2 : SlotLayout 2 V2 oc2 := by
  intro u h hc g hg
  simp [V2, oc2, Fin.sum_univ_two, hg]

/-- The increment really is random: `+1` on slot `0`, `−1` on slot `1`. -/
example (u : ℕ) (h : Fin u → Fin 2) :
    errIncr 2 (fun _ _ => 1) V2 oc2 (fun _ _ => 1) u (Fin.snoc h 0) = 1 ∧
      errIncr 2 (fun _ _ => 1) V2 oc2 (fun _ _ => 1) u (Fin.snoc h 1) = -1 := by
  constructor <;> (unfold errIncr; simp [V2, oc2]) <;> norm_num

/-- **Positive control (non-degenerate):** `errIncr_freedman` at `s = 2`, `κ = 1/2`. -/
example (ν : PMF (Fin 2)) (hν : ∀ z, (ν z).toReal = 1 / (2 : ℕ)) (T : ℕ) (x : ℝ) :
    Pool.P0092.probGe ν T (fun ω => Pool.P0092.runSum (errIncr 2 (fun _ _ => 1) V2 oc2 (fun _ _ => 1)) T ω -
      (1 / 2) * ∑ u ∈ Finset.range T, ((2 : ℕ) : ℝ) * ∑ x' : Fin 1, ((fun _ _ => (1 : ℝ)) u x') ^ 2)
      (x / (1 / 2)) ≤ Real.exp (-x) :=
  errIncr_freedman 2 (fun _ _ => 1) V2 oc2 ν hν layout2 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (by norm_num) (by norm_num) T x

/-- **Positive control (non-degenerate):** the lower tail `errIncr_freedman_lower` at `s = 2`, `κ = 1`. -/
example (ν : PMF (Fin 2)) (hν : ∀ z, (ν z).toReal = 1 / (2 : ℕ)) (T : ℕ) (x : ℝ) :
    Pool.P0092.probGe ν T (fun ω => -Pool.P0092.runSum (errIncr 2 (fun _ _ => 1) V2 oc2 (fun _ _ => 1)) T ω -
      1 * ∑ u ∈ Finset.range T, ((2 : ℕ) : ℝ) * ∑ x' : Fin 1, ((fun _ _ => (1 : ℝ)) u x') ^ 2)
      (x / 1) ≤ Real.exp (-x) :=
  errIncr_freedman_lower 2 (fun _ _ => 1) V2 oc2 ν hν layout2 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp) (by norm_num) le_rfl T x

/-! ### The headline theorems instantiate on the FO process: three copies, two slots, entry-order layout -/

/-- `fo_interval_freedman` and `fo_interval_freedman_lower` apply with every hypothesis discharged
(`Fin 3` copies, `s = 2`, `occSort`, uniform slots from P0105's `exists_uniform`, unit losses, `[1, 4)` in `T = 5`). -/
example (E thr0 : Fin 3 → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ) (ωs : Fin 3 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → Fin 3 → Bool) : True := by
  obtain ⟨ν, hν⟩ := Pool.P0105.Tests.exists_uniform 2
  have h1 := fo_interval_freedman E thr0 θ R K D Lv Bt lev 2 (fun _ _ => 1) (Pool.P0095.occSort 2) ωs φ ν hν
    (slotSum_occSort 2) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) 0 (a := 1) (b := 4) (T := 5)
    (by norm_num) (by norm_num) (x := 1) one_pos
  have h2 := fo_interval_freedman_lower E thr0 θ R K D Lv Bt lev 2 (fun _ _ => 1) (Pool.P0095.occSort 2) ωs φ ν hν
    (slotSum_occSort 2) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) 0 (a := 1) (b := 4) (T := 5)
    (by norm_num) (by norm_num) (x := 1) one_pos
  trivial

/-- `Vat_forced_card_le` applies to a never-sampled copy (`ωs = fun _ => false`) on the same instance. -/
example (E thr0 : Fin 3 → ℕ) (θ : ℝ) (R K D Lv : ℕ) (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ → ℕ → Fin K → Fin 3 → Bool) (y : ℕ → Fin 2) (u : ℕ) :
    (Pool.P0105.Vat E thr0 θ R K D Lv Bt lev 2 (fun _ _ => 1) (Pool.P0095.occLast 2 0)
        (Pool.P0065.forceS (fun _ => false) 0) (Pool.P0065.forceF K φ 0) y u).card ≤
      (Pool.P0105.Vat E thr0 θ R K D Lv Bt lev 2 (fun _ _ => 1) (Pool.P0095.occSort 2) (fun _ => false) φ y u).card
        + 1 :=
  Vat_forced_card_le E thr0 θ R K D Lv Bt lev 2 (fun _ _ => 1) (c := 0) (ωs := fun _ => false) rfl φ y u

end Pool.P0115.Tests
