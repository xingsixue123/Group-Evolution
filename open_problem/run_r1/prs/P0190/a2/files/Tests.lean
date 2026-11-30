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

/-- One copy (arm `0`, entering at process round `0`), one slot position holding it when it is a member, constant
BASE on arm `1`, retirement margin `lam`; epochs of length `1000` (no merge in the first rounds). -/
noncomputable abbrev par (lam : ℝ) : Pool.P0181.Par 2 (Fin 1) where
  E _ := 0
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1000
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

/-- Negative control: the dummy round `0` plays BASE's arm `1`, not the copy's arm `0`. -/
theorem dummy_plays_base (lam : ℝ) (y : Yc (mp lam)) : (mach (mp lam)).act 0 (mach (mp lam)).s0 y = 1 := by
  simp [mach, playM, bA]

/-- The state after the dummy round. -/
theorem upd0 (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) :
    (mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z =
      (Pool.P0104.validate (pp (mp lam)) (initPool (mp lam) z.2), (), 0, (), Pool.P0104.capF 10 1) := by
  simp [mach, updM]

theorem upd0_pool (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) :
    ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 = initPool (mp lam) z.2 := by
  rw [upd0]
  apply validate_initPool
  calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    _ ≤ 2 := by simp

theorem mem_U_initPool (lam : ℝ) (j : Pool.P0104.Jd (pp (mp lam)) → Bool) :
    (0 : Fin 1) ∈ Pool.P0078.U (initPool (mp lam) j) ↔ j (Sum.inr 0) = true := by
  simp only [initPool, Pool.P0078.mem_U, Pool.P0104.mkP, Pool.P0065.startPools, Pool.P0065.sample,
    Pool.P0065.inherit, Pool.P0065.newAtT, Pool.P0104.ωz]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk <;> simp_all
  · intro hj
    refine ⟨⟨0, by simp [Pool.P0104.Prm.Lt, pp]⟩, ?_⟩
    rw [if_pos (by simp [pp])]
    refine Finset.mem_union_right _ ?_
    simp [pp]; exact hj

/-- Positive control (sampling): when the dummy round's update coin samples copy `0` (entry at process round `0`),
the copy is in the stored pool after the dummy round. -/
theorem sampled_in (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    (0 : Fin 1) ∈ Pool.P0078.U ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 := by
  rw [upd0_pool, mem_U_initPool]; exact hz

/-- Negative control (sampling): otherwise the stored pool is empty. -/
theorem not_sampled (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = false) :
    Pool.P0078.U ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z).1.1 = ∅ := by
  rw [upd0_pool]
  ext c
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  simp only [Finset.notMem_empty, iff_false]
  rw [mem_U_initPool, hz]; decide

/-- The sampled state after the dummy round. -/
noncomputable def s1 (lam : ℝ) (z : Zc (mp lam)) : St (mp lam) :=
  (Pool.P0104.validate (pp (mp lam)) (initPool (mp lam) z.2), (), 0, (), Pool.P0104.capF 10 1)

theorem upd0_s1 (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) :
    (mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z = s1 lam z := upd0 lam y b z

theorem s1_pool (lam : ℝ) (z : Zc (mp lam)) : (s1 lam z).1.1 = initPool (mp lam) z.2 := by
  rw [← upd0_s1 lam ((0 : Fin 1), (0 : Fin 1), ()) false z, upd0_pool]

theorem s1_clock (lam : ℝ) (z : Zc (mp lam)) : ((s1 lam z).2.2.2.2 : ℕ) = 1 := rfl

theorem s1_code (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    retF (mp lam) (s1 lam z).1.1 0 = 0 ∧ (kE (mp lam) (s1 lam z).1.1 0 : ℕ) = 0 := by
  have hmem : (0 : Fin 1) ∈ Pool.P0078.U (initPool (mp lam) z.2) := (mem_U_initPool lam _).2 hz
  have hd : Pool.P0104.decH (pp (mp lam)) ((initPool (mp lam) z.2).2.2 0) 0 = (0, 0) := by
    show Pool.P0104.decH (pp (mp lam)) (if (0 : Fin 1) ∈ Pool.P0078.U (initPool (mp lam) z.2) then
      Pool.P0104.encH (pp (mp lam)) (fun _ => (0, 0)) else 0) 0 = _
    rw [if_pos hmem, Pool.P0104.decH_encH]
  unfold retF kE
  rw [s1_pool, hd]
  exact ⟨rfl, rfl⟩

/-- Positive control (codes): the sampled copy enters NOT retired, with BASE count `0` at entry. -/
theorem new_code (lam : ℝ) (y : Yc (mp lam)) (b : Bool) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    ((mach (mp lam)).upd 0 (mach (mp lam)).s0 y b z) = s1 lam z ∧
      retF (mp lam) (s1 lam z).1.1 0 = 0 ∧ (kE (mp lam) (s1 lam z).1.1 0 : ℕ) = 0 :=
  ⟨upd0 lam y b z, s1_code lam z hz⟩

theorem s1_memb (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    (0 : Fin 1) ∈ memb (mp lam) (s1 lam z).1.1 := by
  rw [memb_eq_U _ (by norm_num) (by norm_num), s1_pool, mem_U_initPool]; exact hz

theorem s1_not_ret (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) :
    (0 : Fin 1) ∉ retS (mp lam) (s1 lam z).1.1 := by
  simp only [retS, Finset.mem_filter, not_and]
  intro _; rw [(s1_code lam z hz).1]; decide

/-- Positive control (a member on its slot): in machine round `1` (process round `0`) the slot plays the sampled
copy's arm `0`. -/
theorem member_played (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp lam)) :
    (mach (mp lam)).act 1 (s1 lam z) y = 0 := by
  show playM (mp lam) (s1 lam z) y = 0
  have hc : ((s1 lam z).2.2.2.2 : ℕ) = 1 := s1_clock lam z
  unfold playM
  rw [if_neg (by rw [hc]; decide)]
  simp only [occM, s1_memb lam z hz, s1_not_ret lam z hz, if_false, if_true]
  rfl

/-- Positive control (credit): the observed bit `b` of the member's slot is credited with weight `mw = 1`. -/
theorem member_credited (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp lam)) (b : Bool) :
    βM (mp lam) (s1 lam z) y b 0 = b.toNat := by
  have hocc : (mp lam).P.occ (memb (mp lam) (s1 lam z).1.1) y.1 = some 0 := if_pos (s1_memb lam z hz)
  unfold βM
  simp [s1_not_ret lam z hz, s1_memb lam z hz]

theorem s1_table (lam : ℝ) (z : Zc (mp lam)) : ((s1 lam z).1.1.2.1 0 0 : ℕ) = 0 := by
  rw [s1_pool]; rfl

theorem s1_kBn (lam : ℝ) (z : Zc (mp lam)) (y : Yc (mp lam)) (b : Bool) : kBn (mp lam) (s1 lam z) y b = 0 := rfl

/-- Positive control (rule (b″) on a member): with margin `−1` the member retires at the end of machine round `1`
(process round `0`, `Bmin = 1`): its data since entry minus BASE's (both counts `0`) is `b ≥ −1`. -/
theorem retire_fires (z : Zc (mp (-1))) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp (-1))) (b : Bool) :
    (0 : Fin 1) ∈ retN (mp (-1)) (s1 (-1) z) y b := by
  unfold retN
  refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨s1_memb (-1) z hz, ?_⟩)
  unfold rhM
  rw [member_credited (-1) z hz y b, s1_table, s1_kBn, (s1_code (-1) z hz).2]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  refine ⟨by simp [rd, s1_clock], ?_⟩
  show (-1 : ℝ) ≤ _
  have : (0 : ℝ) ≤ ((0 + b.toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at this ⊢
  linarith

/-- Negative control (rule (b″) on a member): with margin `100` the member does not retire (`b ≤ 1 < 100`). -/
theorem retire_quiet (z : Zc (mp 100)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp 100)) (b : Bool) :
    (0 : Fin 1) ∉ retN (mp 100) (s1 100 z) y b := by
  unfold retN
  rw [Finset.mem_union, not_or]
  refine ⟨s1_not_ret 100 z hz, fun h => ?_⟩
  have h2 := (Finset.mem_filter.1 h).2
  unfold rhM at h2
  rw [member_credited 100 z hz y b, s1_table, s1_kBn, (s1_code 100 z hz).2] at h2
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
  have h3 := h2.2
  have hb : ((0 + b.toNat : ℕ) : ℝ) ≤ 1 := by cases b <;> simp
  change (100 : ℝ) ≤ _ at h3
  push_cast at h3 hb
  linarith

/-- The pool after machine round `1` (process round `0`): no merge (`1000 ∤ 1`), so the member stays. -/
theorem s2_pool (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp lam)) (b : Bool)
    (z' : Zc (mp lam)) :
    ((mach (mp lam)).upd 1 (s1 lam z) y b z').1.1 = poolUpd (mp lam) (s1 lam z) y b z'.2 ∧
      (0 : Fin 1) ∈ Pool.P0078.U (poolUpd (mp lam) (s1 lam z) y b z'.2) := by
  constructor
  · show (updM (mp lam) (s1 lam z) y b z').1.1 = _
    unfold updM
    rw [if_neg (by rw [s1_clock]; decide)]
    apply validate_poolUpd
    calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ ≤ 2 := by simp
  · have hcan : Pool.P0065.canonT (par lam).D (par lam).Bt 1 = 0 :=
      Nat.le_zero.mp (Pool.P0065.canonT_le (D := (par lam).D) (Bt := (par lam).Bt) 1)
    have hpl : (0 : Fin 1) ∈ Pool.P0104.pl (pp (mp lam)) (s1 lam z).1.1 0 0 := by
      have h := s1_memb lam z hz
      rw [s1_pool] at h ⊢
      have hU := (mem_U_initPool lam z.2).2 hz
      unfold Pool.P0104.pl
      rw [dif_pos ⟨by simp [pp], by simp [pp, Pool.P0104.Prm.Lt]⟩]
      simp only [initPool, Pool.P0104.mkP, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.newAtT,
        Pool.P0104.ωz]
      rw [if_pos (by simp [pp])]
      refine Finset.mem_union_right _ ?_
      simp [pp]; exact hz
    rw [Pool.P0078.mem_U]
    refine ⟨⟨0, by simp [pp, Pool.P0104.Prm.Lt]⟩, ?_⟩
    simp only [poolUpd, Pool.P0104.mkP, rd, s1_clock, Pool.P0065.startPools, Pool.P0065.sample,
      Pool.P0065.inherit]
    simp only [Nat.zero_div, Nat.zero_mod, hcan]
    simp [pp]
    exact hpl

theorem s2_memb (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp lam)) (b : Bool)
    (z' : Zc (mp lam)) : (0 : Fin 1) ∈ memb (mp lam) ((mach (mp lam)).upd 1 (s1 lam z) y b z').1.1 := by
  rw [memb_eq_U _ (by norm_num) (by norm_num), (s2_pool lam z hz y b z').1]
  exact (s2_pool lam z hz y b z').2

theorem s2_retF (lam : ℝ) (z : Zc (mp lam)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp lam)) (b : Bool)
    (z' : Zc (mp lam)) :
    retF (mp lam) ((mach (mp lam)).upd 1 (s1 lam z) y b z').1.1 0 =
      if (0 : Fin 1) ∈ retN (mp lam) (s1 lam z) y b then 1 else 0 := by
  unfold retF
  have hU : (0 : Fin 1) ∈ Pool.P0078.U (s1 lam z).1.1 :=
    (memb_eq_U (mp lam) (by norm_num) (by norm_num) _) ▸ s1_memb lam z hz
  rw [(s2_pool lam z hz y b z').1, poolUpd_code _ _ _ _ _ (s2_pool lam z hz y b z').2, if_pos hU]
  exact if_congr Iff.rfl rfl rfl

theorem s2_clock (lam : ℝ) (z : Zc (mp lam)) (y : Yc (mp lam)) (b : Bool) (z' : Zc (mp lam)) :
    (((mach (mp lam)).upd 1 (s1 lam z) y b z').2.2.2.2 : ℕ) = 2 := by
  show ((updM (mp lam) (s1 lam z) y b z').2.2.2.2 : ℕ) = 2
  unfold updM
  rw [if_neg (by rw [s1_clock]; decide)]
  rfl

/-- Positive control (a retired member is no longer played): after the member retires in round `1` (margin `−1`),
the slot plays BASE's arm `1` in round `2`. -/
theorem retired_not_played (z : Zc (mp (-1))) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp (-1))) (b : Bool)
    (z' : Zc (mp (-1))) (y' : Yc (mp (-1))) :
    (mach (mp (-1))).act 2 ((mach (mp (-1))).upd 1 (s1 (-1) z) y b z') y' = 1 := by
  show playM (mp (-1)) ((mach (mp (-1))).upd 1 (s1 (-1) z) y b z') y' = 1
  have hm := s2_memb (-1) z hz y b z'
  have hr : (0 : Fin 1) ∈ retS (mp (-1)) ((mach (mp (-1))).upd 1 (s1 (-1) z) y b z').1.1 := by
    refine Finset.mem_filter.2 ⟨hm, ?_⟩
    rw [s2_retF (-1) z hz y b z', if_pos (retire_fires z hz y b)]
  unfold playM
  rw [if_neg (by rw [s2_clock]; decide)]
  simp only [occM, hm, hr, if_false, if_true]
  rfl

/-- Negative control: with margin `100` the member does not retire and is still played (arm `0`) in round `2`. -/
theorem quiet_still_played (z : Zc (mp 100)) (hz : z.2 (Sum.inr 0) = true) (y : Yc (mp 100)) (b : Bool)
    (z' : Zc (mp 100)) (y' : Yc (mp 100)) :
    (mach (mp 100)).act 2 ((mach (mp 100)).upd 1 (s1 100 z) y b z') y' = 0 := by
  show playM (mp 100) ((mach (mp 100)).upd 1 (s1 100 z) y b z') y' = 0
  have hm := s2_memb 100 z hz y b z'
  have hr : (0 : Fin 1) ∉ retS (mp 100) ((mach (mp 100)).upd 1 (s1 100 z) y b z').1.1 := by
    intro h
    have h2 := (Finset.mem_filter.1 h).2
    rw [s2_retF 100 z hz y b z', if_neg (retire_quiet z hz y b)] at h2
    exact absurd h2 (by decide)
  unfold playM
  rw [if_neg (by rw [s2_clock]; decide)]
  simp only [occM, hm, hr, if_false, if_true]
  rfl

end Pool.P0190.Tests
