-- evidence: other Ev.finest_thread
import Pool.P0244.Params

open Pool.P0244 Pool.P0121.TM

/-- In `parC`'s thread family the finest thread `Dp T` has epoch `1` ROUND (not `Bm ≈ √(T/n)` rounds), a grid copy of
it enters at EVERY round `t < T` (P0238's entry count `N_{Dp}` is exactly `T`, so `entry_count_le` is tight there), and
when the cap is below the floor (`Kc ≤ Bm`, i.e. large `T/n`) its rate is exactly `1/Bm`, so the per-item extra check
cost `x·Bmin` of P0166 §1.1 is `1` per item: `≥ T` in total over that thread's items. -/
theorem Ev.finest_thread {n T Kc : ℕ} [NeZero n] :
    Bt T (Dp T) = 1 ∧
    ((Finset.range T).filter (fun t => ∃ y : CpG n T, E n T (Dn T) y.1 = t ∧ thr0 n T (Dn T) y.1 = Dp T)).card = T ∧
    (1 ≤ Kc → Kc ≤ Bm n T → 1 ≤ T / n → xr n T Kc (Dp T) * (Bm n T : ℝ) = 1) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨by unfold Bt; simp, ?_, ?_⟩
  · have hsub : (Finset.range T).filter
        (fun t => ∃ y : CpG n T, E n T (Dn T) y.1 = t ∧ thr0 n T (Dn T) y.1 = Dp T) = Finset.range T := by
      apply Finset.filter_true_of_mem
      intro t ht
      rw [Finset.mem_range] at ht
      have hD : Dn T = Dp T + 1 := rfl
      have hlt : t * (Dn T * n) + Dp T * n < T * Dn T * n := by
        have h1 : t * (Dn T * n) + Dp T * n < (t + 1) * (Dn T * n) := by rw [hD]; nlinarith
        have h2 : (t + 1) * (Dn T * n) ≤ T * (Dn T * n) := Nat.mul_le_mul_right _ ht
        nlinarith
      let c : Cp n T (Dn T) := ⟨t * (Dn T * n) + Dp T * n, hlt⟩
      have hE : E n T (Dn T) c = t := by
        show (t * (Dn T * n) + Dp T * n) / (Dn T * n) = t
        have hpos : 0 < Dn T * n := Nat.mul_pos (by rw [hD]; omega) hn
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by rw [hD]; nlinarith)]
        simp
      have hth : thr0 n T (Dn T) c = Dp T := by
        show (t * (Dn T * n) + Dp T * n) / n % Dn T = Dp T
        rw [show t * (Dn T * n) + Dp T * n = (t * Dn T + Dp T) * n by ring, Nat.mul_div_cancel _ hn,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hD]; omega)]
      have hgrid : Bt T (thr0 n T (Dn T) c) ∣ E n T (Dn T) c := by
        rw [hth]; unfold Bt; simp
      exact ⟨⟨c, hgrid⟩, hE, hth⟩
    rw [hsub, Finset.card_range]
  · intro hK hKB hTn
    have hBt : Bt T (Dp T) = 1 := by unfold Bt; simp
    have hBm : Bm n T ≤ T / n := by
      rcases Bm_sq_le n T with h | h
      · have := Bm_pos n T; nlinarith
      · omega
    have hk : kx n T Kc (Dp T) = Bm n T := by
      unfold kx; rw [hBt, mul_one, min_eq_left hBm, max_eq_right hKB]
    unfold xr; rw [hk]
    have : (0 : ℝ) < Bm n T := by exact_mod_cast Bm_pos n T
    field_simp
