import Pool.P0244.Params
import Pool.P0173.StepClass

namespace Pool.P0244.Tests

open Pool.P0244 Pool.P0121.TM

/-- Concrete values at `n = 2`, `T = 16`: `D = 6` threads, `Bt 0 = 32 > 16`, `Bt 5 = 1`, `Bm = 2`. -/
theorem values16 : Dn 16 = 6 ∧ Bt 16 0 = 32 ∧ Bt 16 5 = 1 ∧ Bm 2 16 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Inverse rates at `n = 2`, `T = 16`, `Kc = 1`: capped at thread 0 (`kx = 1`), floored at the finest threads
(`kx = Bm = 2`). -/
theorem kx16 : kx 2 16 1 0 = 1 ∧ kx 2 16 1 5 = 2 := by
  refine ⟨?_, ?_⟩ <;> decide


/-- The instance with the intended cap `Kc = 4·D²·Sl·Kq` (`Kq = 1`), `wB = 1/4`, a trivial ALG and BASE. -/
noncomputable abbrev parT (T : ℕ) : Pool.P0194.ParD 2 (CpG 2 T) :=
  parC 2 T (Kc 2 T 1) (Sl 2 T) (1 / 4) (θc 2 T 1) (Rc T) (Kf 2 T) (Lv T) (Ld T) (fun _ _ => 0)
    (Pool.P0173.trivCoin 2 (by norm_num)) 1 Unit () (fun _ _ _ => none) (fun _ _ _ _ _ => ())
    (fun _ _ _ _ h => by simp at h)

theorem parT_isLaw (T : ℕ) : (parT T).IsLaw := by
  refine parC_isLaw (Kc_pos (le_refl 1)) (by norm_num) ?_
  have := slot_weight_le (n := 2) (T := T) (le_refl 1)
  norm_num at this ⊢; linarith

theorem parT_cw (T : ℕ) : (parT T).cB * (parT T).wB = 1 := parC_cw (by norm_num)

theorem parT_kappa (T : ℕ) :
    (∑ j : Fin (parT T).D, ((parT T).sl j : ℝ)) * ∑ j : Fin (parT T).D, (parT T).xr j ≤ (parT T).wE :=
  parC_kappa_le (Kc_pos (le_refl 1)) (by norm_num) (hKc4 (le_refl 1))

theorem parT_bt (T : ℕ) : Pool.P0065.BtHyp (parT T).D (parT T).Bt := btHyp T

/-- **Negative control: the rate cap is needed.** Without it (`Kc = 1`) the coarsest thread has rate `1`
(`kx 0 = 1`), so with `2` slots per thread the slot weight already exceeds `1` and the round kinds are not a law. -/
theorem no_cap_not_law (T : ℕ) :
    ¬ (parC 2 T 1 2 (1 / 4) 1 (Rc T) (Kf 2 T) (Lv T) (Ld T) (fun _ _ => 0)
      (Pool.P0173.trivCoin 2 (by norm_num)) 1 Unit () (fun _ _ _ => none) (fun _ _ _ _ _ => ())
      (fun _ _ _ _ h => by simp at h)).IsLaw := by
  rintro ⟨-, hE, hx, -⟩
  have h0 : xr 2 T 1 0 = 1 := by
    unfold xr kx
    have : T / (2 * Bt T 0) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (T_lt_Bt0 T) (by omega))
    rw [this]; simp
  have hD : 0 < Dn T := by unfold Dn; omega
  change 0 ≤ 1 - 1 / 4 - ∑ j : Fin (Dn T), ((2 : ℕ) : ℝ) * xr 2 T 1 j at hE
  have hge : ((2 : ℕ) : ℝ) * xr 2 T 1 (⟨0, hD⟩ : Fin (Dn T)) ≤ ∑ j : Fin (Dn T), ((2 : ℕ) : ℝ) * xr 2 T 1 j :=
    Finset.single_le_sum (f := fun j : Fin (Dn T) => ((2 : ℕ) : ℝ) * xr 2 T 1 j)
      (fun j _ => mul_nonneg (by norm_num) (xr_pos (le_refl 1) j).le) (Finset.mem_univ _)
  simp only [Fin.val_mk, h0] at hge
  norm_num at hge
  linarith

/-- **Why grid copies.** With P0121's full copy type, P0238's entry count of the coarsest thread is `T` (a copy of
thread 0 "enters" at every round): here `T = 4`, `n = 1`, count `4`. -/
theorem full_type_count :
    ((Finset.range 4).filter (fun t => ∃ y : Cp 1 4 (Dn 4), E 1 4 (Dn 4) y = t ∧ thr0 1 4 (Dn 4) y = 0)).card = 4 := by
  decide

/-- With grid copies the same count is at most `4/Bt 4 0 + 1 = 1` (`Bt 4 0 = 8`). -/
theorem grid_type_count :
    ((Finset.range 4).filter (fun t => ∃ y : CpG 1 4, E 1 4 (Dn 4) y.1 = t ∧ thr0 1 4 (Dn 4) y.1 = 0)).card ≤ 1 := by
  have h := entry_count_le (n := 1) (T := 4) 0
  have hb : Bt 4 0 = 8 := by decide
  rw [hb] at h
  simpa using h

/-- `OneSlot` on the instance (P0194's `Intended` static part). -/
theorem parT_oneSlot (T : ℕ) : (parT T).OneSlot := parC_oneSlot

/-- Example: the generic static bundle `parC_static` (`IsLaw`, `cB·wB = 1`, `κ ≤ wE`) at `Kq = 3`, `wB = 1/2`. -/
example (T : ℕ) :=
  parC_static (n := 2) (T := T) (Kq := 3) (wB := 1 / 2) (θ := 0) (R := 1) (K := 1) (Lv := 2) (Ld := 1)
    (AB := Pool.P0173.trivCoin 2 (by norm_num)) (N := 1) (σA := Unit) (sA0 := ())
    (draw := fun _ _ _ => none) (updA := fun _ _ _ _ _ => ()) (by norm_num) (by norm_num) le_rfl
    (Λ' := fun _ _ => 0) (draw_mem' := fun _ _ _ _ h => by simp at h)

/-- P0222's occupancy hypotheses in P0222's exact form on the instance, with `M = Kc` and `ρ = 2`. -/
theorem parT_occ (T : ℕ) :
    1 / Pool.P0191.xrN (parT T).xr 0 ≤ (Kc 2 T 1 : ℝ) ∧
    (∀ i, 1 ≤ i → 1 / Pool.P0191.xrN (parT T).xr i ≤
      max (Kc 2 T 1 : ℝ) ((T : ℝ) / ((2 : ℕ) * (parT T).Bt i))) ∧
    (∀ i, 1 ≤ i → ((parT T).Bt (i - 1) : ℝ) ≤ 2 * (parT T).Bt i) :=
  ⟨parC_hx0 (Kc_pos le_rfl), fun i hi => parC_hx (Kc_pos le_rfl) i hi, fun i hi => parC_hρ i hi⟩

/-- **Limitation (reviewer A's evidence, now a lemma)**: at `T = 16`, `n = 2` the finest thread (epoch `1`) receives a
grid copy at all `16` rounds. -/
theorem finest_dense16 :
    ((Finset.range 16).filter (fun t => ∃ y : CpG 2 16, E 2 16 (Dn 16) y.1 = t ∧ thr0 2 16 (Dn 16) y.1 = Dp 16)).card
      = 16 := (finest_thread_dense (n := 2) (T := 16) (Kc := 1)).2.1

end Pool.P0244.Tests
