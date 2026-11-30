import Pool.P0065.Threads

/-!
# Restart counts of a thread: `#{t < T : canonT t = j} ≤ T / Bt j + 1`
-/

open Finset Pool.P0065

namespace Pool.P0263

/-- A round whose canonical thread is `j` is a multiple of thread `j`'s epoch (P0065's `BtHyp`: the finest epoch is
`1`). -/
theorem dvd_of_canonT {D : ℕ} {Bt : ℕ → ℕ} (hB : BtHyp D Bt) {t j : ℕ} (h : canonT D Bt t = j) : Bt j ∣ t := by
  have hs := Nat.find_spec (⟨D - 1, Or.inr le_rfl⟩ : ∃ r, Bt r ∣ t ∨ D - 1 ≤ r)
  have hle := Nat.find_min' (⟨D - 1, Or.inr le_rfl⟩ : ∃ r, Bt r ∣ t ∨ D - 1 ≤ r) (Or.inr le_rfl : Bt (D - 1) ∣ t ∨ D - 1 ≤ D - 1)
  change canonT D Bt t = j at h
  unfold canonT at h
  rw [h] at hs hle
  rcases hs with hd | hd
  · exact hd
  · have : j = D - 1 := le_antisymm hle hd
    rw [this, hB.last]
    exact one_dvd t

/-- **Restart count.** `#{t < T : canonT t = j} ≤ T / Bt j + 1`. -/
theorem card_canonT_le {D : ℕ} {Bt : ℕ → ℕ} (hB : BtHyp D Bt) (T j : ℕ) :
    ((range T).filter (fun t => canonT D Bt t = j)).card ≤ T / Bt j + 1 := by
  have hpos := hB.pos j
  calc ((range T).filter (fun t => canonT D Bt t = j)).card
      ≤ ((range T).filter (fun t => Bt j ∣ t)).card :=
        Finset.card_le_card fun t ht => by
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, dvd_of_canonT hB ht.2⟩
    _ ≤ ((range (T / Bt j + 1)).image (fun k => k * Bt j)).card := by
        refine Finset.card_le_card fun t ht => ?_
        rw [Finset.mem_filter, Finset.mem_range] at ht
        obtain ⟨hT, k, rfl⟩ := ht
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_range.2 ?_, by ring⟩
        have : k ≤ T / Bt j := by
          rw [Nat.le_div_iff_mul_le hpos]
          rw [mul_comm]; exact hT.le
        omega
    _ ≤ (range (T / Bt j + 1)).card := Finset.card_image_le
    _ = T / Bt j + 1 := Finset.card_range _

/-- **Halving epochs sum geometrically.** If every epoch of the threads `j, …, N−1` is at most half the previous
one, they sum to at most `2·Bt j`: `Σ_{k ∈ [j+1, N]} Bt(k−1) ≤ 2·Bt j`. -/
theorem sum_Bt_le {Bt : ℕ → ℕ} (j N : ℕ) (hhalf : ∀ k, k + 2 ≤ N → 2 * Bt (k + 1) ≤ Bt k) :
    ∑ k ∈ Finset.Icc (j + 1) N, Bt (k - 1) ≤ 2 * Bt j := by
  -- invariant: Σ_{m ∈ [j, M)} Bt m + 2·Bt M ≤ 2·Bt j for j ≤ M, M + 1 ≤ N
  have key : ∀ M, j ≤ M → M + 1 ≤ N → ∑ m ∈ Finset.Ico j M, Bt m + 2 * Bt M ≤ 2 * Bt j := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => intro _; simp
    | succ M hjM ih =>
      intro hMN
      rw [Finset.sum_Ico_succ_top hjM]
      have h1 := ih (by omega)
      have := hhalf M (by omega)
      omega
  have hshift : ∑ k ∈ Finset.Icc (j + 1) N, Bt (k - 1) = ∑ m ∈ Finset.Ico j N, Bt m := by
    rcases Nat.lt_or_ge N (j + 1) with h | h
    · rw [Finset.Icc_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]; rfl
    · rw [← Finset.Ico_add_one_right_eq_Icc]
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      rw [show N + 1 - (j + 1) = N - j by omega]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; omega
  rw [hshift]
  rcases Nat.lt_or_ge N (j + 1) with h | h
  · rw [Finset.Ico_eq_empty (by omega)]; simp
  · have hk := key (N - 1) (by omega) (by omega)
    rw [show N = (N - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    omega

end Pool.P0263
