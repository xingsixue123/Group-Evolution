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

/-- Epochs `(2, 1, 1, …)`. -/
def BtA : ℕ → ℕ := fun r => if r = 0 then 2 else 1

theorem BtA_pos (i : ℕ) : 0 < BtA i := by unfold BtA; split_ifs <;> norm_num

/-- With two threads and epochs `(2, 1, …)`, round `1` is canonically in thread `1` (`2 ∤ 1`). -/
theorem canonT_one : canonT 2 BtA 1 = 1 := by
  unfold canonT
  rw [Nat.find_eq_iff]
  refine ⟨Or.inr le_rfl, fun r hr => ?_⟩
  have : r = 0 := by omega
  subst this
  simp [BtA]

/-- A copy entering at round `0` in thread `1` is still in thread `1` at round `1`. -/
theorem curT_one : curT (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) 2 BtA 0 1 = 1 := by
  simp [curT, canonT_one]

/-- **`age_le` applied on a two-thread instance** (thread `j = 1 ≥ 1`, `Θn = 1`): the copy's age `1` at round `1` is
at most `Σ_{i∈[1,1]} Bt(i−1) = Bt 0 = 2`. -/
theorem age_le_instance :
    1 - 0 ≤ ∑ i ∈ Finset.Icc 1 1, BtA (i - 1) :=
  Pool.P0249.age_le (E := fun _ : Fin 1 => 0) (thr0 := fun _ : Fin 1 => 1) (D := 2) (Bt := BtA) BtA_pos 1 0 le_rfl
    le_rfl (Nat.zero_le 1) curT_one

/-- `age_le_lenOf` on the same copy: the age is at most `lenOf 1 10 BtA 1 = 2 < 10 = T`, so for thread `1` the
restricted `hΛ` asks nothing beyond age `2`, while the unrestricted one would ask it up to (and beyond) `T`. -/
theorem lenOf_one : Pool.P0238.lenOf 1 10 BtA 1 = 2 := by
  simp [Pool.P0238.lenOf, BtA]

theorem age_le_lenOf_instance :
    1 - 0 ≤ Pool.P0238.lenOf 1 10 BtA (curT (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) 2 BtA 0 1) :=
  Pool.P0249.age_le_lenOf (E := fun _ : Fin 1 => 0) (thr0 := fun _ : Fin 1 => 1) (D := 2) (Bt := BtA) BtA_pos 1 10 0
    le_rfl (Nat.zero_le 1) (by norm_num)

/-- **The regime the PR is about: a per-thread bounded margin meets the RESTRICTED `hΛ` but not the unrestricted one.**
With `Λ' j m := C + Wocc(lenOf j)` (constant in the age `m`, so bounded per thread by `Λbar j = C + Wocc(lenOf j)`),
every age `m ≤ lenOf j` satisfies `Wocc m + C ≤ Λ' j m` (Wocc is monotone), while for `L, M > 0` some age violates it
(Wocc is unbounded). -/
theorem restricted_not_unrestricted {L xmin M ρ nn TT Θ C : ℝ} (hL : 0 < L) (hM : 0 < M) (hρ : 0 ≤ ρ) (hn : 0 < nn)
    (hT : 0 ≤ TT) (hΘ : 0 ≤ Θ) (Θn T : ℕ) (Bt : ℕ → ℕ) :
    (∀ j m, m ≤ Pool.P0238.lenOf Θn T Bt j →
      Pool.P0222.Wocc L xmin M ρ nn TT Θ m + C ≤ C + Pool.P0222.Wocc L xmin M ρ nn TT Θ (Pool.P0238.lenOf Θn T Bt j)) ∧
    (∀ (j : ℕ) (_m : ℕ), C + Pool.P0222.Wocc L xmin M ρ nn TT Θ (Pool.P0238.lenOf Θn T Bt j) ≤
      C + Pool.P0222.Wocc L xmin M ρ nn TT Θ (Pool.P0238.lenOf Θn T Bt j)) ∧
    ¬ (∀ j m, Pool.P0222.Wocc L xmin M ρ nn TT Θ m + C ≤
      C + Pool.P0222.Wocc L xmin M ρ nn TT Θ (Pool.P0238.lenOf Θn T Bt j)) := by
  refine ⟨fun j m hm => ?_, fun _ _ => le_rfl, fun h => ?_⟩
  · have := Pool.P0222.Wocc_mono (L := L) (xmin := xmin) (M := M) (ρ := ρ) (nn := nn) (TT := TT) (Θ := Θ)
      hL.le hM.le hm
    linarith
  · obtain ⟨m, hm⟩ := Wocc_unbounded (xmin := xmin) hL hM hρ hn hT hΘ
      (Pool.P0222.Wocc L xmin M ρ nn TT Θ (Pool.P0238.lenOf Θn T Bt 1))
    have := h 1 m
    linarith

/-- The same on the two-thread instance: for thread `1` (`lenOf = 2`) with `L = M = 1`, the bounded margin
`Λ' 1 m = Wocc 2` meets the restricted condition at every reachable age `m ≤ 2` and fails it at some larger age. -/
theorem restricted_instance :
    (∀ m, m ≤ Pool.P0238.lenOf 1 10 BtA 1 →
      Pool.P0222.Wocc 1 1 1 0 1 0 0 m + 0 ≤ 0 + Pool.P0222.Wocc 1 1 1 0 1 0 0 (Pool.P0238.lenOf 1 10 BtA 1)) ∧
    ¬ (∀ m, Pool.P0222.Wocc 1 1 1 0 1 0 0 m + 0 ≤ 0 + Pool.P0222.Wocc 1 1 1 0 1 0 0 (Pool.P0238.lenOf 1 10 BtA 1)) := by
  refine ⟨fun m hm => (restricted_not_unrestricted (L := 1) (xmin := 1) (M := 1) (ρ := 0) (nn := 1) (TT := 0)
    (Θ := 0) (C := 0) one_pos one_pos le_rfl one_pos le_rfl le_rfl 1 10 BtA).1 1 m hm, fun h' => ?_⟩
  obtain ⟨m, hm⟩ := Wocc_unbounded (xmin := 1) (L := 1) (M := 1) (ρ := 0) (nn := 1) (TT := 0) (Θ := 0) one_pos one_pos
    le_rfl one_pos le_rfl le_rfl (Pool.P0222.Wocc 1 1 1 0 1 0 0 (Pool.P0238.lenOf 1 10 BtA 1))
  have := h' m
  linarith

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
