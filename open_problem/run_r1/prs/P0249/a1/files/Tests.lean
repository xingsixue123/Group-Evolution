import Pool.P0249.AgeWalk
import Pool.P0186.Tests

namespace Pool.P0249.Tests

open Finset Pool.P0156 Pool.P0065 Pool.P0168 Pool.P0186 Pool.P0135 Pool.P0105 Pool.P0186.Tests

/-- **Why the restriction is needed.** P0222's width `Wocc` is unbounded in the length (`L > 0`, `M > 0`), so a
margin function satisfying P0186/P0235's UNRESTRICTED `hΛ` (`Λ' j m ≥ Wocc m` for every `m`) is unbounded in the
age, and cannot be dominated by any per-thread constant `Λbar j` (P0238's clock hypothesis). -/
theorem Wocc_unbounded {L xmin M ρ nn TT Θ : ℝ} (hL : 0 < L) (hM : 0 < M) (hρ : 0 ≤ ρ) (hn : 0 < nn) (hT : 0 ≤ TT)
    (hΘ : 0 ≤ Θ) (B : ℝ) : ∃ m : ℕ, B < Pool.P0222.Wocc L xmin M ρ nn TT Θ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - 2 * L / xmin) ^ 2 / (4 * L * M))
  refine ⟨m, ?_⟩
  unfold Pool.P0222.Wocc
  have h0 : 0 ≤ Θ * (ρ * TT / nn) := by positivity
  have hLM : 0 < 4 * L * M := by positivity
  have hm' : (B - 2 * L / xmin) ^ 2 < 4 * L * M * m := by
    rw [div_lt_iff₀ hLM] at hm; linarith
  have hs : (B - 2 * L / xmin) < 2 * Real.sqrt (L * (m * M + Θ * (ρ * TT / nn))) := by
    have h1 : (B - 2 * L / xmin) ^ 2 < (2 * Real.sqrt (L * (m * M + Θ * (ρ * TT / nn)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  linarith

/-- **Age bound on an instance.** With epochs `Bt = (2, 1, 1, …)`, a copy entering thread `1` at round `0` whose
current thread at round `1` is still `1` has age `1 ≤ Bt 0 = 2`. (`age_le` with `Θn = 1`.) -/
example : (1 : ℕ) - 0 ≤ ∑ i ∈ Finset.Icc 1 1, (fun r : ℕ => if r = 0 then 2 else 1) (i - 1) := by decide

/-- **Joint satisfiability of `run_bound_mix_age`** on P0186's degenerate test instance (two copies, one thread of one
unit, horizon 2, all sampled, no retirement, zero data): `hΛ` is now asked only for ages `≤ lenOf 0 = 2`. -/
example (φ : ℕ → ℕ → ℕ → Fin 1 → Fin 2 → Bool) :=
  Pool.P0249.run_bound_mix_age (ι := Fin 2) (E := E2) (thr0 := fun _ => 0) (θ := 0) (R := 1) (K := 1) (D := 1)
    (Lv := 2) (Bt := fun _ => 1) (lev := fun _ _ => 0) (upd := upd0) (aux0 := ∅) (U := fun _ => upd0)
    (A0 := fun _ => ∅) (T := 2) (ωs := fun _ => true) (φ := φ) (α := 0) (Γ := 0) (Ψ := 0) (Bep := 0)
    0 (fun _ => le_rfl)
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
    (hf := fun _ => by simp) (hfB := by simp) (hΛ := fun _ _ _ => by simp) (hw := fun i _ => by simp)

end Pool.P0249.Tests
