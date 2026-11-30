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

end Pool.P0260.Tests
