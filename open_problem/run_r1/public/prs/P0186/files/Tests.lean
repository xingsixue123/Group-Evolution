import Pool.P0186.RunMix

/-!
# Tests for the mixed walk outcomes and the per-run bound
-/

namespace Pool.P0186.Tests

open Finset Pool.P0156 Pool.P0065 Pool.P0168 Pool.P0186 Pool.P0135 Pool.P0105
/-- Update rule with zero increments and no retirement. -/
noncomputable def upd0 : ℕ → (ℕ → ℕ → Finset (Fin 2)) → (Fin 2 → ℕ → ℝ) → Finset (Fin 2) →
    (Fin 2 → ℝ) × Finset (Fin 2) := fun _ _ _ _ => (fun _ => 0, ∅)
def E2 : Fin 2 → ℕ := fun i => i.val
def cstar2 : ℕ → ℕ → Fin 2 := fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩
lemma est_zero (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) :
    ∀ a x t, (gRun E2 (fun _ => 0) (0 : ℝ) 1 1 1 2 (fun _ => 1) (fun _ _ => 0) upd0 ∅ ωs φ a).est x t = 0
  | 0, x, t => rfl
  | a + 1, x, t => by
    simp only [gRun, gStep, upd0]
    split_ifs
    · exact est_zero φ ωs a x t
    · rw [est_zero φ ωs a x a]; ring
lemma gChat_zero' (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) (x : Fin 2) (t : ℕ) :
    gChat E2 (fun _ => 0) (0 : ℝ) 1 1 1 2 (fun _ => 1) (fun _ _ => 0) upd0 ∅ ωs φ x t = 0 :=
  est_zero φ ωs t x t
lemma aux_zero (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) (ωs : Fin 2 → Bool) :
    ∀ a, (gRun E2 (fun _ => 0) (0 : ℝ) 1 1 1 2 (fun _ => 1) (fun _ _ => 0) upd0 ∅ ωs φ a).aux = ∅
  | 0 => rfl
  | _ + 1 => rfl
lemma hB1 : BtHyp 1 (fun _ => 1) := ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩
/-- **Joint satisfiability of `run_bound_mix`'s hypotheses** (DEGENERATE instance, the trivial regime): two copies,
one thread of one unit, horizon 2, all copies sampled (the coupling is never used), no retirement (`upd0` retires
nothing, so `hfake` is vacuous), zero losses, zero data, zero widths and margins; both sides are `0`. It shows only
that the hypotheses can hold together, not that they hold when retirement happens. -/
example (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) :=
  run_bound_mix (ι := Fin 2) (E := E2) (thr0 := fun _ => 0) (θ := 0) (R := 1) (K := 1) (D := 1) (Lv := 2)
    (Bt := fun _ => 1) (lev := fun _ _ => 0) (upd := upd0) (aux0 := ∅) (U := fun _ => upd0) (A0 := fun _ => ∅)
    (T := 2) (ωs := fun _ => true) (φ := φ) (α := 0) (Γ := 0) (Ψ := 0) (Bep := 0)
    (hB := hB1) (hLv := by norm_num) (hlev := fun _ _ => by norm_num) (hT := by norm_num) (cstar := cstar2)
    (hE := fun j a _ _ ha => by simp [E2, cstar2, Nat.mod_eq_of_lt ha]) (hthr := fun j _ hj _ _ => by show 0 = j; omega)
    (hcoup := fun _ _ _ _ _ h => by simp at h)
    (ℓ := fun _ _ => 0) (cI := fun _ _ => 0) (g := fun _ => 0) (hg := fun _ _ _ _ _ _ => rfl)
    (A := fun _ => 0) (Atrue := fun _ => 0) (V := fun _ => 0) (cB := fun _ => 0) (drawn := fun _ => 0)
    (bpol := fun _ => 0) (Bhat := fun _ => 0) (W := fun _ => 0) (WD := fun _ => 0) (WB := fun _ => 0)
    (Λ := fun _ _ => 0) (hα := le_rfl) (hΓ := le_rfl) (hW0 := fun _ => le_rfl) (hWm := fun _ _ _ => le_rfl)
    (hθ := le_rfl) (hR1 := le_rfl)
    (H := ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp,
      fun f s s' h _ => by rw [sum_Ico_incrOf _ _ h, gChat_zero', gChat_zero']; simp,
      fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp,
      fun _ _ _ => by simp, fun f u h => by rw [aux_zero] at h; simp at h,
      fun u => by rw [aux_zero, aux_zero]⟩)
    (hup := fun j a _ _ _ e hae _ _ => by
      simp only [recD, if_true]
      rw [sum_Ico_incrOf _ _ hae, gChat_zero', gChat_zero']; simp)
    (hrule := fun j a _ _ ha2 e hr => by
      have hae : a ≤ e := by
        simp only [RetAt, if_true] at hr
        have h1 := (aRet_spec hr).1
        have hEa : E2 (cstar2 j a) = a := by simp [E2, cstar2, Nat.mod_eq_of_lt ha2]
        omega
      simp only [recD, if_true]
      rw [sum_Ico_incrOf _ _ hae, gChat_zero', gChat_zero']; simp)
    (hBep := fun _ => by simp) (f := fun _ => 0) (a := fun _ => 0) (c := 0) (w := fun _ => 0)
    (ha := fun _ _ => le_rfl) (hc0 := le_rfl) (hbig := fun _ _ _ _ => by simp) (hsmall := fun _ _ => le_rfl)
    (hf := fun _ => by simp) (hfB := by simp) (hΛ := fun _ _ => by simp) (hw := fun i _ => by simp)
/-- **Control: retired members are not actively present.** A member in the actual run's retired set at some unit of
`[s, s')` is not `PresAct` there, so the learner hypotheses `hL`, `hIX`, `hlo` never concern it on such an interval
(retired chain pieces go through the base meta-arm, `piece_of_presA`). -/
theorem retired_not_presAct {ι : Type*} [LinearOrder ι] [Fintype ι] (E thr0 : ι → ℕ) (θ : ℝ) (R K D Lv : ℕ)
    (Bt : ℕ → ℕ) (lev : ℕ → ℕ → ℕ)
    (upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι) (aux0 : Finset ι)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin K → ι → Bool) {f : ι} {s s' u : ℕ} (h1 : s ≤ u) (h2 : u < s')
    (hf : f ∈ (gRun E thr0 θ R K D Lv Bt lev upd aux0 ωs φ u).aux) :
    ¬ PresAct E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' := fun h => h.2 u h1 h2 hf
end Pool.P0186.Tests
