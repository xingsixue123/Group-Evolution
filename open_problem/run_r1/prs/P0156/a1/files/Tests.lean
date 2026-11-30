import Pool.P0156.ZRun

/-! Tests for the generic process and the retirement process. -/

namespace Pool.P0156.Tests

open Pool.P0065 Pool.P0073 Pool.P0095 Pool.P0109 Pool.P0156

/-- **Satisfiability** of `prob_members_large_Z` (as P0109's test: two copies, one thread, two levels, `s = 3`,
`NE = 2`, `p = 0`, `s0 = |ι|`). As there, the failure bound is `≈ 152 > 1` in this trivial regime: this only checks
that the hypotheses can be met, for any retirement rule. -/
example (occ : Finset (Fin 2) → Fin 3 → Option (Fin 2)) (y : ℕ → Fin 3) (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) :
    True := by
  have hB : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
  have := prob_members_large_Z (fun _ : Fin 2 => 0) (fun _ => 0) 6 1 10 1 2 (fun _ => 1) (fun _ _ => 0) 3
    (fun _ _ => 1) occ y rh (NE := 2) (Lt := 0) 16 0 (ps := 1 / 2) (p := 0) ⟨by norm_num, by norm_num⟩ le_rfl
    (by norm_num) (fun _ _ _ => le_rfl) hB (by norm_num) (fun _ _ => by norm_num) (by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => le_rfl) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ _ => le_rfl) 2 0
    (fun a r _ _ => by
      refine le_of_eq (Finset.sum_eq_zero fun F hF => ?_)
      have : F.card ≤ 2 := (Finset.card_le_card (Finset.mem_powerset.1 hF)).trans
        ((Finset.card_le_univ _).trans (by simp))
      simp [show ¬ (2 < F.card) by omega])
    16 le_rfl (by norm_num) (by norm_num)
  trivial

/-- One copy entering at unit 0 in the single thread; always-retire rule; the copy is in slot 0, which is observed;
its loss is `0`. -/
noncomputable abbrev Z1 := zRun (ι := Fin 1) (fun _ => 0) (fun _ => 0) 1 1 1 1 2 (fun _ => 1) (fun _ _ => 0) 1
  (fun _ _ => 0) (occSort 1) (fun _ => 0) (fun _ _ _ => true) (fun _ => true) (fun _ _ _ _ _ => false)

/-- The copy is a start-pool member at unit 0. -/
theorem mem0 : (0 : Fin 1) ∈ members 1 2 (startPools (fun _ : Fin 1 => 0) (fun _ => 0) 1 2 (fun _ => 1)
    (fun _ => true) 0 (Z1 0).pools) := by
  have hc : canonT 1 (fun _ : ℕ => 1) 0 = 0 := Nat.le_zero.mp (canonT_le_of_dvd (by simp))
  simp only [members, Finset.mem_biUnion, Finset.mem_range]
  refine ⟨0, by norm_num, 0, by norm_num, ?_⟩
  unfold startPools sample
  rw [if_pos ⟨rfl, by simp, by norm_num⟩]
  apply Finset.mem_union_right
  simp [newAtT]

/-- **Retirement happens**: with the always-retire rule the copy is retired after unit 0. -/
theorem retired1 : (0 : Fin 1) ∈ (Z1 1).aux :=
  (mem_aux_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 0).2 (Or.inr ⟨mem0, rfl⟩)

/-- **Fake increment**: once retired, the copy's data grow by `1` per unit although it is the observed copy and
its true loss is `0` (an active observed copy would gain `s·L = 0`). -/
theorem fake_increment : gChat (ι := Fin 1) (fun _ => 0) (fun _ => 0) 1 1 1 1 2 (fun _ => 1) (fun _ _ => 0)
      (zUpd 1 2 1 (fun _ _ => 0) (occSort 1) (fun _ => 0) (fun _ _ _ => true)) ∅ (fun _ => true)
      (fun _ _ _ _ _ => false) 0 2 =
    gChat (ι := Fin 1) (fun _ => 0) (fun _ => 0) 1 1 1 1 2 (fun _ => 1) (fun _ _ => 0)
      (zUpd 1 2 1 (fun _ _ => 0) (occSort 1) (fun _ => 0) (fun _ _ _ => true)) ∅ (fun _ => true)
      (fun _ _ _ _ _ => false) 0 1 + 1 := by
  rw [gChat_succ]
  congr 1
  exact zInc_retired _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 retired1

/-- **Negative control**: with the never-retire rule the same copy is never retired. -/
theorem not_retired (a : ℕ) :
    (0 : Fin 1) ∉ (zRun (ι := Fin 1) (fun _ => 0) (fun _ => 0) 1 1 1 1 2 (fun _ => 1) (fun _ _ => 0) 1
      (fun _ _ => 0) (occSort 1) (fun _ => 0) (fun _ _ _ => false) (fun _ => true) (fun _ _ _ _ _ => false) a).aux := by
  rw [aux_noRetire]; simp

end Pool.P0156.Tests
