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
