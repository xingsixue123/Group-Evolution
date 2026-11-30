import Pool.P0190.Machine

/-! # Tests for the C10 machine -/

open Pool.P0001 Pool.P0050

namespace Pool.P0190.Tests

open Pool.P0190

/-- A constant coin algorithm pulling arm `1`. -/
noncomputable abbrev cst : CoinAlg 2 where
  S := Unit
  Y := Unit
  Z := Unit
  μ := PMF.pure ()
  ν := PMF.pure ()
  s0 := ()
  act _ _ _ := 1
  upd _ _ _ _ _ := ()

/-- One copy (arm `0`, entering at round `1`), one slot position holding it when it is a member, constant BASE on
arm `1`, retirement margin `lam`. -/
noncomputable abbrev par (lam : ℝ) : Pool.P0181.Par 2 (Fin 1) where
  E _ := 1
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 1
  N := 1
  occ V _ := if (0 : Fin 1) ∈ V then some 0 else none
  arm _ := 0
  Lw _ _ := 1
  isSlot _ := true
  isBase _ := false
  cB := 1
  Bmin := 1
  Λ _ _ := lam
  AB := cst
  σA := Unit
  sA0 := ()
  draw _ _ _ := none
  updA _ _ _ _ _ := ()
  occ_slot _ _ _ _ := rfl
  occ_mem V _ x h := by
    by_cases h0 : (0 : Fin 1) ∈ V
    · simp only [if_pos h0, Option.some.injEq] at h; rw [← h]; exact h0
    · simp [h0] at h
  slot_base _ _ := rfl
  draw_mem _ _ _ _ h := by simp at h

noncomputable abbrev mp (lam : ℝ) : MPar 2 (Fin 1) where
  P := par lam
  mw _ _ := 1
  Lf := 0
  Ns := 2
  TT := 10
  TB := 10
  Tc := 10
  ps := 1 / 2
  q := 1 / 2
  hps := by norm_num
  hq := by norm_num
  fA := inferInstance
  nS := ⟨by norm_num⟩
  nN := ⟨by norm_num⟩

theorem hom (lam : ℝ) : Pool.P0173.CoinHom (mach (mp lam)) := mach_hom _

theorem mem (lam : ℝ) :
    (mach (mp lam)).toMachine.memBits ≤ (cst).toMachine.memBits +
      ((mp lam).Ns * Real.logb 2 (Fintype.card (Fin 1) * 2 ^ ((pp (mp lam)).Lt + 1) * (2 * ((mp lam).TB + 1)) + 1) +
        ((mp lam).Ns * (mp lam).Ns : ℕ) * Real.logb 2 ((mp lam).TT + 1) + Real.logb 2 ((mp lam).TB + 1) +
        Real.logb 2 (Fintype.card (par lam).σA) + Real.logb 2 ((mp lam).Tc + 1) + Real.logb 2 (par lam).S +
        Real.logb 2 (par lam).N) :=
  memBits_mach_le _

/-- Negative control: at the initial state the pool is empty, so the slot position plays BASE's arm `1`, not the
copy's arm `0`. -/
theorem empty_slot_plays_base (lam : ℝ) (y : Yc (mp lam)) : (mach (mp lam)).act 0 (mach (mp lam)).s0 y = 1 := by
  simp only [mach]
  have hm : memb (mp lam) (Pool.P0104.emptyRaw (pp (mp lam))) = ∅ := by
    ext c
    simp [memb, Pool.P0095.members, Pool.P0104.pl, Pool.P0104.emptyRaw]
  simp [playM, occM, armM, bA, hm]

theorem pl_empty (lam : ℝ) (r : ℕ) : Pool.P0104.pl (pp (mp lam)) (Pool.P0104.emptyRaw (pp (mp lam))) r = fun _ => ∅ := by
  funext l; unfold Pool.P0104.pl Pool.P0104.emptyRaw; split_ifs <;> rfl

/-- The pool after round `0` from the initial state (the clock is `0`). -/
theorem upd0_pool (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) :
    ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 = poolUpd (mp lam) (mach (mp lam)).s0 y b z.2 := by
  simp only [mach]
  apply validate_poolUpd
  calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    _ ≤ 2 := by simp

/-- Positive control (sampling): when the update coin of round `0` samples copy `0` (entry round `1`), the copy is
in the stored pool after round `0`, as a non-retired member with BASE count `0` at entry. -/
theorem sampled_in (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    (0 : Fin 1) ∈ Pool.P0078.U ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 := by
  rw [upd0_pool, Pool.P0078.mem_U]
  refine ⟨0, ?_⟩
  show (0 : Fin 1) ∈ Pool.P0104.mkP (pp (mp lam)) (Pool.P0065.startPools (par lam).E (par lam).thr0 (par lam).D
    (par lam).Lv (par lam).Bt (Pool.P0104.ωz (pp (mp lam)) z.2) (0 + 1) _) 0
  simp only [Pool.P0104.mkP, Pool.P0065.startPools, Pool.P0065.sample]
  rw [if_pos (by simp [pp])]
  refine Finset.mem_union_right _ ?_
  simp [Pool.P0065.newAtT, Pool.P0104.ωz, hz]

theorem nsp (lam : ℝ) (ωs : Fin 1 → Bool) (P : ℕ → ℕ → Finset (Fin 1)) (hP : ∀ r l, (0 : Fin 1) ∉ P r l)
    (hω : ωs 0 = false) (r l : ℕ) :
    (0 : Fin 1) ∉ Pool.P0065.startPools (par lam).E (par lam).thr0 (par lam).D (par lam).Lv (par lam).Bt ωs 1 P r l := by
  simp only [Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT]
  split_ifs <;> simp [hP, hω]

/-- Negative control (sampling): when the coin does not sample copy `0`, the stored pool after round `0` is empty. -/
theorem not_sampled (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = false) :
    Pool.P0078.U ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 = ∅ := by
  rw [upd0_pool]
  ext c
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  simp only [Finset.notMem_empty, iff_false, Pool.P0078.mem_U, not_exists]
  intro k
  refine nsp lam _ _ (fun r l hc => ?_) hz _ _
  have hpl := pl_empty lam r
  simp only at hc
  split_ifs at hc
  · obtain ⟨i, hi⟩ := Pool.P0063.mem_mergeUpTo _ _ _ _ _ _ _ _ _ _ _ hc
    have : Pool.P0104.pl (pp (mp lam)) ((mach (mp lam)).s0.1.1) r i = ∅ := by
      show Pool.P0104.pl (pp (mp lam)) (Pool.P0104.emptyRaw (pp (mp lam))) r i = ∅
      rw [hpl]
    rw [this] at hi; simp at hi
  · have : Pool.P0104.pl (pp (mp lam)) ((mach (mp lam)).s0.1.1) r l = ∅ := by
      show Pool.P0104.pl (pp (mp lam)) (Pool.P0104.emptyRaw (pp (mp lam))) r l = ∅
      rw [hpl]
    rw [this] at hc; simp at hc

theorem s0_memb (lam : ℝ) : memb (mp lam) ((mach (mp lam)).s0.1.1) = ∅ := by
  ext c; simp [memb, Pool.P0095.members, Pool.P0104.pl, mach, Pool.P0104.emptyRaw]

theorem s0_U (lam : ℝ) (c : Fin 1) : c ∉ Pool.P0078.U ((mach (mp lam)).s0.1.1) := by
  simp [Pool.P0078.U, mach, Pool.P0104.emptyRaw]

/-- Positive control (codes): the sampled copy enters as NOT retired, with BASE's count at its entry (`0`: no BASE
round yet). -/
theorem new_code (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    retF (mp lam) ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 0 = 0 ∧
      (kE (mp lam) ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 0 : ℕ) = 0 := by
  have hmem := sampled_in lam y b z hz
  rw [upd0_pool] at hmem
  unfold retF kE
  rw [upd0_pool, poolUpd_code _ _ _ _ _ hmem, if_neg (s0_U lam 0)]
  refine ⟨rfl, ?_⟩
  simp [Pool.P0104.capF, kBn, mach]

/-- Rule (b″) at the initial state (clock `0`, `Bmin = 1`, no data, no BASE round yet): the comparison reads
`Λ ≤ cB·(BASE count at entry)`, a count in `[0, TB] = [0, 10]`; it fires for the margin `−1` (positive control) and
not for the margin `100` (negative control). -/
theorem rule_fires (y : Yc (mp (-1))) (b : Bool) : rhM (mp (-1)) (mach (mp (-1))).s0 y b 0 = true := by
  have h1 : βM (mp (-1)) (mach (mp (-1))).s0 y b 0 = 0 := by simp [βM, retS, s0_memb]
  simp only [rhM, h1]
  simp [kBn, mach, Pool.P0104.emptyRaw]
  exact le_trans (by norm_num : (-1 : ℝ) ≤ 0) (Nat.cast_nonneg _)

theorem rule_quiet (y : Yc (mp 100)) (b : Bool) : rhM (mp 100) (mach (mp 100)).s0 y b 0 = false := by
  have h1 : βM (mp 100) (mach (mp 100)).s0 y b 0 = 0 := by simp [βM, retS, s0_memb]
  simp only [rhM, h1]
  simp [kBn, mach, Pool.P0104.emptyRaw]
  exact lt_of_lt_of_le (by exact_mod_cast (Fin.isLt _ : _ < (mp 100).TB + 1)) (by norm_num)

/-- Negative control (retirement needs membership): with an empty pool nobody retires, even when the rule fires. -/
theorem no_member_no_retire (y : Yc (mp (-1))) (b : Bool) : retN (mp (-1)) (mach (mp (-1))).s0 y b = ∅ := by
  simp [retN, retS, s0_memb]

end Pool.P0190.Tests
