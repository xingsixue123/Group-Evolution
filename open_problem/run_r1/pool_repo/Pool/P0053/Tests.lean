import Pool.P0053.MergeLoop

/-! Tests for the merge loop and the level schedule. -/

namespace Pool.P0053.Tests

open Finset Pool.P0040 Pool.P0053

open scoped Classical

/-- Positive control: the cap keeps at most `M` experts. -/
example : (capTo 2 ({1, 2, 3} : Finset ℕ)).card ≤ 2 := card_capTo_le 2 _

/-- Positive control: the cap is the identity on small pools. -/
example : capTo 5 ({1, 2, 3} : Finset ℕ) = {1, 2, 3} := capTo_of_card_le (by decide)

/-- Negative control: the cap really truncates a pool larger than `M`. -/
example : capTo 2 ({1, 2, 3} : Finset ℕ) ≠ {1, 2, 3} := by
  intro h
  have := card_capTo_le 2 ({1, 2, 3} : Finset ℕ)
  rw [h] at this
  exact absurd this (by decide)

/-- The cap keeps the earliest experts: `3` (the latest of three) is dropped with `M = 2`. -/
example : (3 : ℕ) ∉ capTo 2 ({1, 2, 3} : Finset ℕ) := by
  intro h
  have h2 := (mem_filter.1 h).2
  have : (({1, 2, 3} : Finset ℕ).filter (· < 3)) = {1, 2} := by decide
  rw [this] at h2
  exact absurd h2 (by decide)

/-- Zero iterations: the loop law is the point mass at the initial pool. -/
example (p : ℝ) (Cov : Finset ℕ → ℕ → Prop) (W : Finset ℕ) :
    loopPr p Cov 0 W (fun V => V = W) = 1 := by simp [loopPr_zero]

/-- A filter step never adds experts, so an event about pools larger than the start has probability `0`
(negative control for `loopPr`). -/
example (Cov : Finset ℕ → ℕ → Prop) (W : Finset ℕ) (k : ℕ) :
    loopPr (1 / 2 : ℝ) Cov k W (fun V => W.card < V.card) = 0 :=
  loopPr_eq_zero (by norm_num) (by norm_num) k W fun V hV h => absurd (card_le_card hV) (not_le.2 h)

/-- With the empty filter (`p = 0`) and the true cover, nothing that has entered is covered: one iteration keeps
the pool. -/
example (e : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (t₁ : ℕ) (W : Finset ℕ) (hW : ∀ x ∈ W, e x < t₁) :
    loopPr (0 : ℝ) (Covered e c t₁) 1 W (fun V => V = W) = 1 := by
  have hfs : filterSet (Covered e c t₁) W ∅ = W := by
    apply subset_antisymm (filterSet_subset W ∅)
    intro x hx
    unfold filterSet
    rw [mem_union, mem_filter]
    refine Or.inr ⟨hx, notMem_empty x, ?_⟩
    rintro ⟨g, hg, -⟩
    exact notMem_empty _ (hg.1 (e x) (mem_Ico.2 ⟨le_rfl, hW x hx⟩)).1
  rw [loopPr_succ, sum_eq_single (∅ : Finset ℕ)]
  · simp [wt, hfs, loopPr_zero]
  · intro F _ hne
    have : 0 < F.card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    simp [wt, zero_pow this.ne']
  · simp

/-- Deterministic cap on the schedule, for any merge realizations (here: merges that keep everything). -/
example (ent : ℕ → Finset ℕ) (τ j : ℕ) :
    (levels 3 ent (fun _ => 1) (fun _ _ X => X) τ j).card ≤ 3 :=
  levels_card_le 3 ent _ _ τ j

/-- Non-vacuity of `no_truncation`: its hypotheses hold for a concrete run (one entrant per epoch, one merge per
epoch, merges that keep at most one expert), so its conclusion is not obtained from contradictory assumptions. -/
example (τ : ℕ) :
    capTo 2 ((fun (_ _ : ℕ) (X : Finset ℕ) => capTo 1 X) τ 0 (mergeInput 2 ((fun (_ _ : ℕ) (X : Finset ℕ) => capTo 1 X) τ)
      (epochStart 2 (fun τ => {τ}) (fun _ => 1) (fun _ _ X => capTo 1 X) τ) 0)) =
    (fun (_ _ : ℕ) (X : Finset ℕ) => capTo 1 X) τ 0 (mergeInput 2 ((fun (_ _ : ℕ) (X : Finset ℕ) => capTo 1 X) τ)
      (epochStart 2 (fun τ => {τ}) (fun _ => 1) (fun _ _ X => capTo 1 X) τ) 0) := by
  have h := no_truncation 2 (fun τ => ({τ} : Finset ℕ)) (fun _ => 1) (fun _ _ X => capTo 1 X) 1 (1 : ℝ)
    (by norm_num) (by norm_num) (fun τ => by simp) (fun _ => le_rfl)
    (fun τ k _ => le_trans (by exact_mod_cast card_capTo_le 1 _) (le_max_left _ _))
  exact h.2 τ 0 (by norm_num)

end Pool.P0053.Tests
