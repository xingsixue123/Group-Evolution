import Pool.P0229.Trunc
import Pool.P0186.Tests

/-!
# Tests for the horizon truncation
-/

namespace Pool.P0229.Tests

open Finset Pool.P0229

/-- Positive: truncation keeps exactly the rounds before `T`. -/
theorem sum_tr_example : ∑ u ∈ Ico 0 5, tr 3 (fun _ => (1 : ℝ)) u = 3 := by
  rw [sum_tr]; simp

/-- Truncation does not change sums over `range T`. -/
theorem sum_range_example (f : ℕ → ℝ) : ∑ u ∈ range 4, tr 4 f u = ∑ u ∈ range 4, f u := sum_range_tr 4 f

/-- A sequence that is `0` before `T = 1` and `1` afterwards. -/
def A1 : ℕ → ℝ := fun u => if u < 1 then 0 else 1

/-- The horizon-restricted inequality `Σ A ≤ Σ 0` holds on every interval inside `[0, 1)`. -/
theorem restricted_holds : ∀ s s', s ≤ s' → s' ≤ 1 → ∑ u ∈ Ico s s', A1 u ≤ ∑ u ∈ Ico s s', (0 : ℝ) := by
  intro s s' _ h
  refine Finset.sum_le_sum fun u hu => ?_
  have : u < 1 := lt_of_lt_of_le (Finset.mem_Ico.1 hu).2 h
  simp [A1, this]

/-- Negative control: the unrestricted inequality FAILS for the original sequence (interval `[1, 2)`), so the
restricted hypotheses alone do not give P0186's unrestricted fields; truncation is needed. -/
theorem unrestricted_fails : ¬ ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', A1 u ≤ ∑ u ∈ Ico s s', (0 : ℝ) := by
  intro h
  have := h 1 2 (by norm_num)
  norm_num [A1] at this

/-- Positive: after truncation to `[0, 1)` the unrestricted inequality holds (via `tr_ineq`). -/
theorem truncated_holds : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', tr 1 A1 u ≤ ∑ u ∈ Ico s s', tr 1 (fun _ => (0 : ℝ)) u +
    (fun _ => (0 : ℝ)) (s' - s) := by
  intro s s' hss
  exact tr_ineq (T := 1) (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) A1 (fun _ => 0) (fun _ => 0) le_rfl
    (fun _ _ _ => le_rfl) (fun s s' h1 h2 _ => by simpa using restricted_holds s s' h1 h2) hss trivial

open Pool.P0156 Pool.P0065 Pool.P0168 Pool.P0186 Pool.P0135 Pool.P0105 Pool.P0186.Tests

/-- **Non-vacuity of `run_bound_mix_tr` with a nonconstant, length-dependent `Ψ`** (P0186's trivial pool: two copies,
one thread of one unit, horizon 2, all copies sampled, no retirement, zero data). Here the learner's true loss is
`Atrue = 1` at EVERY round (also after the horizon) while its estimate is `A = 0`, so `htrue` needs the slack
`Ψ n = n` (the interval length): no constant `Ψ` would do on all of ℕ, and P0186's unrestricted `htrue` fails for the
untruncated sequence with any constant. The walk bound then reads `Σ_{u<2} 1 ≤ 2·a₀` with `a₀ = 1`
(records cost `f n = Ψ n = n`). -/
theorem run_bound_tr_example (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) :
    ∑ u ∈ Finset.range 2, ((fun _ => (1 : ℝ)) u - (fun _ => (0 : ℝ)) u - (fun _ => (0 : ℝ)) u) ≤
      (2 : ℕ) * (fun _ => (1 : ℝ)) 0 + ∑ j ∈ Finset.Ico 1 1, ((fun _ => 1 : ℕ → ℕ) (j - 1) : ℝ) *
          (nBadB 2 (fun _ => 1) (fun τ r => outMix E2 (fun _ => 0) (0 : ℝ) 1 1 1 2 (fun _ => 1) (fun _ _ => 0) upd0
            ∅ (fun _ => upd0) (fun _ => ∅) (1 - 1) 2 (fun _ => true) φ (cstar2 r τ)) (j - 1) : ℝ) *
            (fun _ => (1 : ℝ)) j +
        (nBadB 2 (fun _ => 1) (fun τ r => outMix E2 (fun _ => 0) (0 : ℝ) 1 1 1 2 (fun _ => 1) (fun _ _ => 0) upd0
          ∅ (fun _ => upd0) (fun _ => ∅) (1 - 1) 2 (fun _ => true) φ (cstar2 r τ)) (1 - 1) : ℝ) * 0 :=
  run_bound_mix_tr (ι := Fin 2) (E := E2) (thr0 := fun _ => 0) (θ := 0) (R := 1) (K := 1) (D := 1) (Lv := 2)
    (Bt := fun _ => 1) (lev := fun _ _ => 0) (upd := upd0) (aux0 := ∅) (U := fun _ => upd0) (A0 := fun _ => ∅)
    (T := 2) (ωs := fun _ => true) (φ := φ) (α := 0) (Γ := 0) (Bep := 1)
    (hB := hB1) (hLv := by norm_num) (hlev := fun _ _ => by norm_num) (hT := by norm_num) (cstar := cstar2)
    (hE := fun j a _ _ ha => by simp [E2, cstar2, Nat.mod_eq_of_lt ha]) (hthr := fun j _ hj _ _ => by show 0 = j; omega)
    (hcoup := fun _ _ _ _ _ h => by simp at h)
    (ℓ := fun _ _ => 0) (cI := fun _ _ => 0) (g := fun _ => 0) (hg := fun _ _ _ _ _ _ _ => rfl)
    (A := fun _ => 0) (Atrue := fun _ => 1) (V := fun _ => 0) (cB := fun _ => 0) (drawn := fun _ => 0)
    (bpol := fun _ => 0) (Bhat := fun _ => 0) (Ψ := fun n => n) (W := fun _ => 0) (WD := fun _ => 0)
    (WB := fun _ => 0) (Λ := fun _ n => n) (hα := le_rfl) (hΓ := le_rfl) (hΨ0 := by simp)
    (hΨm := fun _ _ h => Nat.cast_le.2 h) (hW0 := fun _ => le_rfl) (hWm := fun _ _ _ => le_rfl)
    (hWD0 := le_rfl) (hWDm := fun _ _ _ => le_rfl) (hWB0 := le_rfl) (hWBm := fun _ _ _ => le_rfl)
    (hθ := le_rfl) (hR1 := le_rfl)
    (H := ⟨fun _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => by simp,
      fun f s s' h _ _ => by rw [sum_Ico_incrOf _ _ h, gChat_zero', gChat_zero']; simp,
      fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun s s' h _ => by simp [Nat.cast_sub h], fun f u _ h => by rw [aux_zero] at h; simp at h,
      fun u => by rw [aux_zero, aux_zero]⟩)
    (hinc := fun u f _ => by
      unfold incrOf; rw [gChat_zero', gChat_zero']; simp)
    (hup := fun j a _ _ _ e hae _ _ => by
      simp only [recD, if_true]
      rw [sum_Ico_incrOf _ _ hae, gChat_zero', gChat_zero']; simp)
    (hrule := fun j a _ _ _ e hr => by
      simp only [RetAt, if_true] at hr
      have h3 := (aRet_spec hr).2.2.1
      rw [aux_zero] at h3; simp at h3)
    (hBep := fun _ _ => by simp) (hBep0 := by norm_num) (f := fun n => n) (a := fun _ => 1) (c := 0)
    (w := fun _ => 0) (ha := fun _ _ => zero_le_one) (hc0 := le_rfl) (hbig := fun _ _ _ _ => by simp)
    (hsmall := fun n hn => by simp at hn; simp [hn]) (hf := fun _ => by simp) (hfB := by simp)
    (hΛ := fun _ _ => by simp) (hw := fun i _ => by simp)

end Pool.P0229.Tests
