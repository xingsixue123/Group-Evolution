import Pool.P0075.ChainHedge
/-!
# Non-vacuity of `covered_hedge_le`

Two copies (`0` the chain member with loss `0`, `1` the comparator with loss `1`, both entering at
`0`), horizon `2`, three specialists for copy `0` (awake at `{0}`, `{1}`, `{0,1}`: the dyadic pieces
of `[0,2)`). Every hypothesis of `covered_hedge_le` is met (with the cover by the chain `[0]`,
`θ = 0`), and the theorem is applied.
-/
namespace Pool.P0075.Tests
open Pool.P0075 Pool.P0054

def awx (u : ℕ) (i : Fin 3) : Bool :=
  if i = 0 then decide (u = 0) else if i = 1 then decide (u = 1) else decide (u < 2)

def specx (_ : Fin 2) (p : ℕ × ℕ) : Fin 3 := if p.2 = 0 then (if p.1 = 0 then 0 else 1) else 2

lemma pieces_x (p : ℕ × ℕ) (h : p.1 + 2 ^ p.2 ≤ 2) (hd : Dy p) :
    p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) := by
  obtain ⟨a, l⟩ := p
  simp only [Dy] at hd h
  rcases Nat.lt_or_ge l 2 with hl | hl
  · interval_cases l
    · simp at h; interval_cases a <;> simp
    · simp at h; have : a = 0 := by omega
      subst this; simp
  · have : 2 ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    simp at this; omega

example : ∑ u ∈ Finset.Ico 0 2,
      (algLoss (fun _ : Fin 3 => (1:ℝ)) 1 awx (fun _ _ => 0) u - (fun (u : ℕ) (k : Fin 2) =>
        if k = 0 then (0:ℝ) else 1) u 1) ≤
      0 + (1 : ℕ) * ((2 * 1 + 1) * Real.log 3 / 1) +
        1 / 2 * ∑ u ∈ Finset.Ico 0 2, algVar (fun _ : Fin 3 => (1:ℝ)) 1 awx (fun _ _ => 0) u := by
  have := covered_hedge_le (κ := Fin 2) (q := fun _ : Fin 3 => (1:ℝ)) (η := 1) (aw := awx)
    (c := fun _ _ => 0) (fun _ => one_pos) one_pos (fun _ _ => le_rfl) 2 1 2 (by norm_num) le_rfl
    (fun _ => 0) (fun u k => if k = 0 then (0:ℝ) else 1) specx (fun k => k = 0)
    (by
      intro f hf p hp _ hpt u hu
      rcases pieces_x p hpt hp with rfl | rfl | rfl <;> simp [awx, specx] <;> omega)
    (by intro f hf p _ _ _ u _ _; simp [hf])
    (Λ := Real.log 3) (Real.log_nonneg (by norm_num)) (by intro f _ p; norm_num)
    (θ := 0) (F := {0}) (j := 1) (m := 1) (by simp)
    ⟨[0], by simp, by simp, ⟨le_rfl, by norm_num⟩, by
      simp [Pool.P0030.pieceSum, Pool.P0030.Lint, Pool.P0061.cumL]⟩
  simpa using this

end Pool.P0075.Tests

namespace Pool.P0075.Tests2
open Pool.P0075 Pool.P0054

/-!
A nondegenerate instance of `chain_hedge_le`: a two-member chain `[0, 1]` with a breakpoint at the
entry time `E 1 = 1`. Copy `0` (loss 1) has specialists on the dyadic pieces `{0}`, `{1}`, `{0,1}`
of `[0,2)`; copy `1` (loss 0, entering at 1) has a specialist on `{1}`. The specialists' losses
are not all zero, so the Hedge actually incurs loss.
-/

def aw4 (u : ℕ) (i : Fin 4) : Bool :=
  if i = 0 then decide (u = 0) else if i = 1 then decide (u = 1)
  else if i = 2 then decide (u < 2) else decide (u = 1)

def spec4 (f : Fin 2) (p : ℕ × ℕ) : Fin 4 :=
  if f = 0 then (if p.2 = 0 then (if p.1 = 0 then 0 else 1) else 2) else 3

def E4 (f : Fin 2) : ℕ := if f = 0 then 0 else 1

def ℓ4 (_ : ℕ) (f : Fin 2) : ℝ := if f = 0 then 1 else 0

def c4 (_ : ℕ) (i : Fin 4) : ℝ := if i = 3 then 0 else 1

lemma pieces2 (p : ℕ × ℕ) (h : p.1 + 2 ^ p.2 ≤ 2) (hd : Dy p) :
    p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) := Pool.P0075.Tests.pieces_x p h hd

theorem chain2 :
    ∑ u ∈ Finset.Ico 0 2, algLoss (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 u ≤
      Pool.P0030.pieceSum E4 (Pool.P0061.cumL ℓ4) 2 [0, 1] 0 +
        ([0, 1] : List (Fin 2)).length * ((2 * ((1 : ℕ) : ℝ) + 1) * Real.log 4 / 1) +
        1 / 2 * ∑ u ∈ Finset.Ico 0 2, algVar (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 u :=
  chain_hedge_le (κ := Fin 2) (q := fun _ : Fin 4 => (1:ℝ)) (η := 1) (aw := aw4) (c := c4)
    (fun _ => one_pos) one_pos (by intro u i; unfold c4; split_ifs <;> norm_num)
    2 1 2 (by norm_num) le_rfl E4 ℓ4 spec4 (fun _ => True)
    (by
      intro f _ p hp hEf hpt u hu
      rcases pieces2 p hpt hp with rfl | rfl | rfl <;> fin_cases f <;>
        simp_all [aw4, spec4, E4] <;> omega)
    (by
      intro f _ p hp hEf hpt u _ _
      rcases pieces2 p hpt hp with rfl | rfl | rfl <;> fin_cases f <;>
        simp_all [c4, spec4, E4, ℓ4])
    (Λ := Real.log 4) (Real.log_nonneg (by norm_num)) (by intro f _ p; norm_num)
    [0, 1] 0 ⟨by simp [E4], by simp [E4], by simp [E4], by simp [E4]⟩ (fun _ _ => trivial)

/-- The left side is genuinely positive here: the Hedge loses something at round `0`. -/
example : 0 < algLoss (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 0 := by
  unfold algLoss
  have h0 : Pool.P0019.sprob (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 0 0 * c4 0 0 > 0 := by
    have : 0 < Pool.P0019.sprob (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 0 0 := by
      unfold Pool.P0019.sprob
      simp only [aw4, decide_true, ite_true]
      exact div_pos (Pool.P0019.sw_pos (fun _ => one_pos) 0 0)
        (Pool.P0019.awakeMass_pos_of_awake (fun j => Pool.P0019.sw_pos (fun _ => one_pos) 0 j)
          (i := 0) (by simp [aw4]))
    simpa [c4] using this
  have hnn : ∀ j, 0 ≤ Pool.P0019.sprob (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 0 j * c4 0 j := by
    intro j
    exact mul_nonneg (Pool.P0019.sprob_nonneg (fun _ => one_pos) 0 j)
      (by unfold c4; split_ifs <;> norm_num)
  calc (0:ℝ) < Pool.P0019.sprob (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 0 0 * c4 0 0 := h0
    _ ≤ ∑ j, Pool.P0019.sprob (fun _ : Fin 4 => (1:ℝ)) 1 aw4 c4 0 j * c4 0 j :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ 0)

end Pool.P0075.Tests2
