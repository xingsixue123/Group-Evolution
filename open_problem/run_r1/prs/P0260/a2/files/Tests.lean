import Pool.P0260.Walk

/-!
# Tests for the coarse-thread walk
-/

namespace Pool.P0260.Tests

open Finset Pool.P0156 Pool.P0065 Pool.P0168 Pool.P0186 Pool.P0135 Pool.P0105 Pool.P0260

/-! ### The grid condition on (b″)-ends is needed -/

/-- Finest walk epoch `2`. -/
def B2 : ℕ → ℕ := fun _ => 2

/-- Negative control: a (b″)-end at round `1`, OFF the finest walk grid `2`, makes the walk leave the grid: the
next record is a free one-round bad record (which the bad count does not charge). -/
theorem off_grid_free : walkB 1 2 B2 (fun u _ => if u = 0 then .bev 1 0 else .bad) (fun _ => .bad) 3 (.grid 0 0) =
    [⟨0, 1, 0, false, .bev 1 0⟩, ⟨1, 2, 1, true, .bad⟩] := by
  simp [walkB, next, B2]

/-- Positive control: the same (b″)-end moved onto the grid (round `2`) keeps every record on the grid. -/
theorem on_grid : walkB 1 4 B2 (fun u _ => if u = 0 then .bev 2 0 else .bad) (fun _ => .bad) 4 (.grid 0 0) =
    [⟨0, 2, 0, false, .bev 2 0⟩, ⟨2, 4, 0, false, .bad⟩] := by
  simp [walkB, next, B2, Pool.P0057.canon]

/-! ### A process whose finest thread has no comparator copies -/

/-- Two threads: thread `0` of epoch `2`, thread `1` of epoch `1` (forced by `BtHyp.last`). -/
def Bt2 : ℕ → ℕ := fun j => if j = 0 then 2 else 1

lemma hB2 : BtHyp 2 Bt2 :=
  ⟨by norm_num, fun r => by unfold Bt2; split_ifs <;> norm_num,
    fun r hr => by have : r = 0 := by omega
                   subst this; simp [Bt2], rfl⟩

/-- Two copies, both in thread `0`, entering at rounds `0` and `2`: NO copy of the finest thread exists. -/
def E2 : Fin 2 → ℕ := fun i => 2 * i.val
def thr2 : Fin 2 → ℕ := fun _ => 0
def cst : ℕ → ℕ → Fin 2 := fun _ a => ⟨(a / 2) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- With `D = 2` walk levels the comparator hypothesis `hthr` fails: there is no copy with `thr0 = 1`. -/
theorem no_finest_copy : ¬ ∀ j a, j < 2 → Bt2 j ∣ a → a < 4 → thr2 (cst j a) = j := by
  intro h
  have := h 1 0 (by norm_num) (by simp [Bt2]) (by norm_num)
  simp [thr2] at this

noncomputable def upd0 : ℕ → (ℕ → ℕ → Finset (Fin 2)) → (Fin 2 → ℕ → ℝ) → Finset (Fin 2) →
    (Fin 2 → ℝ) × Finset (Fin 2) := fun _ _ _ _ => (fun _ => 0, ∅)

lemma hE2 : ∀ j a, j < 1 → Bt2 j ∣ a → a < 4 → E2 (cst j a) = a := by
  intro j a hj hd ha
  have hj0 : j = 0 := by omega
  subst hj0
  obtain ⟨k, rfl⟩ := hd
  simp only [Bt2, if_true] at ha ⊢
  have hk : k < 2 := by omega
  simp [E2, cst, Nat.mul_div_cancel_left k (by norm_num : 0 < 2), Nat.mod_eq_of_lt hk]

lemma hthr2 : ∀ j a, j < 1 → Bt2 j ∣ a → a < 4 → thr2 (cst j a) = j := by
  intro j a hj _ _; simp [thr2]; omega

/-- **Positive control for `hypB_outMix_upto`**: with walk levels `Rw = 1 < D = 2` the mixed outcomes satisfy
`HypB` although the finest thread has no comparator copy. -/
theorem hyp_upto (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) :
    HypB 1 4 Bt2
      (fun τ r => outMix E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) upd0 ∅ (fun _ => upd0) (fun _ => ∅) (2 - 1) 4 ωs φ
        (cst r τ))
      (fun _ => .bad) :=
  hypB_outMix_upto hB2 (by norm_num) (fun _ _ => by norm_num) (by simp [Bt2]) (by norm_num) (by norm_num) cst
    (fun _ => upd0) (fun _ => ∅) hE2 hthr2

lemma aux_zero (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) :
    ∀ a, (gRun E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) upd0 ∅ ωs φ a).aux = ∅
  | 0 => rfl
  | _ + 1 => rfl

/-- No retirement in this run, so the grid hypothesis `hret` of `run_bound_mix_upto` holds (vacuously) for sampled
copies. -/
theorem hret_sampled (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (j a e : ℕ) :
    ¬ RetAt E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) upd0 ∅ (fun _ => upd0) (fun _ => ∅) 4 (fun _ => true) φ
      (cst j a) e := by
  intro h
  simp only [RetAt, if_true] at h
  have := (aRet_spec h).2.2.1
  rw [aux_zero] at this
  simp at this


/-! ### A run with an ACTUAL (b″)-retirement on the `Bt (Rw - 1)` grid, and the main bound at `Rw = 1 < D = 2` -/

/-- Increments: the fake `+1` for retired copies (P0156's convention), `0` otherwise; copy `0` is retired at the end
of unit `1`, i.e. it is in the retired set from boundary `2` on (a multiple of `Bt 0 = 2`). -/
noncomputable def updR : ℕ → (ℕ → ℕ → Finset (Fin 2)) → (Fin 2 → ℕ → ℝ) → Finset (Fin 2) →
    (Fin 2 → ℝ) × Finset (Fin 2) := fun a _ _ aux => (fun x => if x ∈ aux then 1 else 0, if a = 1 then {0} else aux)

lemma auxR (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) :
    ∀ a, (gRun E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ ωs φ a).aux = if a ≤ 1 then ∅ else {0}
  | 0 => rfl
  | a + 1 => by
    show (if a = 1 then ({0} : Finset (Fin 2)) else (gRun E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ ωs φ a).aux) = _
    rw [auxR φ ωs a]
    by_cases h1 : a = 1
    · subst h1; simp
    · rw [if_neg h1]; by_cases h0 : a = 0
      · subst h0; simp
      · rw [if_neg (by omega), if_neg (by omega)]

lemma incrR (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) (u : ℕ) (x : Fin 2) :
    incrOf (gChat E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ ωs φ) u x =
      if x ∈ (gRun E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ ωs φ u).aux then 1 else 0 := by
  unfold incrOf gChat
  rw [gRun_succ_est]
  simp only [gStep, show ¬ (u + 1 ≤ u) from by omega, if_false, le_refl, if_true, gInc, updR]
  ring

lemma incrR_nonneg (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) (u : ℕ) (x : Fin 2) :
    0 ≤ incrOf (gChat E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ ωs φ) u x := by
  rw [incrR]; split_ifs <;> norm_num

/-- Positive control: comparator copy `0` (thread `0`, entry `0`) IS retired, at boundary `2 = Bt 0`. -/
theorem retires_on_grid (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) :
    RetAt E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ (fun _ => updR) (fun _ => ∅) 4 (fun _ => true) φ
      (cst 0 0) 2 := by
  classical
  simp only [RetAt, if_true, aRet]
  have hex : ∃ y, E2 (cst 0 0) < y ∧ y ≤ 4 ∧
      cst 0 0 ∈ (gRun E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ (fun _ => true) φ y).aux :=
    ⟨2, by simp [E2, cst], by norm_num, by rw [auxR]; simp [cst]⟩
  rw [dif_pos hex, Option.some_inj, Nat.find_eq_iff]
  refine ⟨⟨by simp [E2, cst], by norm_num, by rw [auxR]; simp [cst]⟩, fun m hm ⟨h1, _, h3⟩ => ?_⟩
  rw [auxR, if_pos (by omega)] at h3
  simp at h3

/-- `hret` for this run: every comparator retirement is at a multiple of `Bt 0 = 2`. -/
theorem hretR (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) : ∀ j a, j < 1 → Bt2 j ∣ a → a < 4 → ∀ e,
    RetAt E2 thr2 (0 : ℝ) 1 1 2 2 Bt2 (fun _ _ => 0) updR ∅ (fun _ => updR) (fun _ => ∅) 4 (fun _ => true) φ
      (cst j a) e → Bt2 (1 - 1) ∣ e := by
  intro j a _ _ _ e h
  simp only [RetAt, if_true] at h
  obtain ⟨h1, -, h3, h4⟩ := aRet_spec h
  rw [auxR] at h3
  split_ifs at h3 with he
  · simp at h3
  · have hc : cst j a = 0 := by simpa using h3
    rw [hc] at h1 h4
    by_cases he2 : e = 2
    · subst he2; simp [Bt2]
    · exfalso
      have := h4 2 (by simp [E2]) (by omega)
      rw [auxR] at this; simp at this

/-- **`run_bound_mix_upto` instantiated at `Rw = 1 < D = 2`** on a run where comparator copy `0` actually retires on
the `Bt 0 = 2` grid (`retires_on_grid`), with `hret` discharged (`hretR`), all copies sampled (the coupling is never
used), zero losses and zero widths. Joint satisfiability only; both sides are `0`. -/
example (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) :=
  run_bound_mix_upto (ι := Fin 2) (E := E2) (thr0 := thr2) (θ := 0) (R := 1) (K := 1) (D := 2) (Lv := 2)
    (Bt := Bt2) (lev := fun _ _ => 0) (upd := updR) (aux0 := ∅) (U := fun _ => updR) (A0 := fun _ => ∅)
    (T := 4) (ωs := fun _ => true) (φ := φ) (α := 0) (Γ := 0) (Ψ := 0) (Bep := 0)
    (hB := hB2) (hLv := by norm_num) (hlev := fun _ _ => by norm_num) (hT := by simp [Bt2])
    (Rw := 1) (hRw0 := by norm_num) (hRw := by norm_num) (cstar := cst) (hE := hE2) (hthr := hthr2)
    (hcoup := fun _ _ _ _ _ h => by simp at h)
    (ℓ := fun _ _ => 0) (cI := fun _ _ => 0) (g := fun _ => 0) (hg := fun _ _ _ _ _ _ => rfl)
    (A := fun _ => 0) (Atrue := fun _ => 0) (V := fun _ => 0) (cB := fun _ => 0) (drawn := fun _ => 0)
    (bpol := fun _ => 0) (Bhat := fun _ => 0) (W := fun _ => 0) (WD := fun _ => 0) (WB := fun _ => 0)
    (Λ := fun _ _ => 0) (hα := le_rfl) (hΓ := le_rfl) (hW0 := fun _ => le_rfl) (hWm := fun _ _ _ => le_rfl)
    (hθ := le_rfl) (hR1 := le_rfl)
    (H := ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp,
      fun f s s' _ _ => by
        simp only [Finset.sum_const_zero, add_zero]
        exact Finset.sum_nonneg fun u _ => incrR_nonneg φ _ u f,
      fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ => by simp, fun f u _ => incrR_nonneg φ _ u f,
      fun u => by rw [auxR, auxR]; split_ifs <;> simp_all <;> omega⟩)
    (hup := fun j a hj hd ha e hae _ hnot => by
      simp only [recD, if_true, Finset.sum_const_zero, add_zero]
      refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_)
      rw [incrR, if_neg]
      intro hmem
      rcases Nat.lt_or_ge a u with hlt | hle
      · exact hnot u hlt (Finset.mem_Ico.1 hu).2 (by simpa [recAux] using hmem)
      · have hua : u = a := le_antisymm hle (Finset.mem_Ico.1 hu).1
        subst hua
        rw [auxR] at hmem
        split_ifs at hmem with h1
        · simp at hmem
        · have hc : cst j u = 0 := by simpa using hmem
          have hEu := hE2 j u hj hd ha
          rw [hc] at hEu; simp [E2] at hEu; omega)
    (hrule := fun j a _ _ _ e _ => by
      simp only [recD, if_true, Finset.sum_const_zero, sub_zero]
      exact Finset.sum_nonneg fun u _ => incrR_nonneg φ _ u _)
    (hBep := fun _ => by simp) (f := fun _ => 0) (a := fun _ => 0) (c := 0) (w := fun _ => 0)
    (ha := fun _ _ => le_rfl) (hc0 := le_rfl) (hbig := fun _ _ _ _ => by simp) (hsmall := fun _ _ => le_rfl)
    (hf := fun _ => by simp) (hfB := by simp) (hΛ := fun _ _ => by simp) (hw := fun i _ => by simp)
    (hret := hretR φ)


/-- **`run_bound_mix_tr_upto` (P0229's horizon-restricted, length-dependent form) instantiated at `Rw = 1 < D = 2`**
on the same retiring run (`retires_on_grid`, `hretR`). Joint satisfiability only. -/
example (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) :=
  run_bound_mix_tr_upto (ι := Fin 2) (E := E2) (thr0 := thr2) (θ := 0) (R := 1) (K := 1) (D := 2) (Lv := 2)
    (Bt := Bt2) (lev := fun _ _ => 0) (upd := updR) (aux0 := ∅) (U := fun _ => updR) (A0 := fun _ => ∅)
    (T := 4) (ωs := fun _ => true) (φ := φ) (α := 0) (Γ := 0) (Bep := 0)
    hB2 (by norm_num) (fun _ _ => by norm_num) (by simp [Bt2])
    (Rw := 1) (by norm_num) (by norm_num) cst hE2 hthr2
    (fun _ _ _ _ _ h => by simp at h)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    le_rfl le_rfl le_rfl (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    le_rfl (fun _ _ _ => le_rfl) le_rfl (fun _ _ _ => le_rfl) le_rfl le_rfl
    ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp,
      fun f s s' _ _ _ => by
        simp only [Finset.sum_const_zero, add_zero]
        exact Finset.sum_nonneg fun u _ => incrR_nonneg φ _ u f,
      fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ _ _ _ => by simp, fun f u _ _ => incrR_nonneg φ _ u f,
      fun u => by rw [auxR, auxR]; split_ifs <;> simp_all <;> omega⟩
    (fun u f _ => incrR_nonneg φ _ u f)
    (fun j a hj hd ha e hae _ hnot => by
      simp only [recD, if_true, Finset.sum_const_zero, add_zero]
      refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_)
      rw [incrR, if_neg]
      intro hmem
      rcases Nat.lt_or_ge a u with hlt | hle
      · exact hnot u hlt (Finset.mem_Ico.1 hu).2 (by simpa [recAux] using hmem)
      · have hua : u = a := le_antisymm hle (Finset.mem_Ico.1 hu).1
        subst hua
        rw [auxR] at hmem
        split_ifs at hmem with h1
        · simp at hmem
        · have hc : cst j u = 0 := by simpa using hmem
          have hEu := hE2 j u hj hd ha
          rw [hc] at hEu; simp [E2] at hEu; omega)
    (fun j a _ _ _ e _ => by
      simp only [recD, if_true, Finset.sum_const_zero, sub_zero]
      exact Finset.sum_nonneg fun u _ => incrR_nonneg φ _ u _)
    (fun _ _ => by simp) le_rfl (fun _ => 0) (fun _ => 0) 0 (fun _ => 0)
    (fun _ _ => le_rfl) le_rfl (fun _ _ _ _ => by simp) (fun _ _ => le_rfl)
    (fun _ => by simp) (by simp) (fun _ _ => by simp) (fun i _ => by simp)
    (hretR φ)

end Pool.P0260.Tests
