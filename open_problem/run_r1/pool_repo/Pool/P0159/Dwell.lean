import Pool.P0065.Threads

/-!
# Dwell times of a migrating copy, and the variance proxy of thread-dependent rates (P0150 §1.1, N2)

In P0065's threaded process a copy `c` sits in thread `curT c u` at unit `u`, which only coarsens. P0150 makes the probe
rate depend on the current thread (`x_j`). Its §1.1 needs, for every interval of the copy's life,
`Σ_u 1/x_{curT c u} ≤ Σ_{uncapped i} B_{i−1}/x_i + |I|/x_max`. That bound rests on one combinatorial fact:
**a copy stays in a thread `i ≥ 1` for fewer than `Bt (i−1)` consecutive units** (the next multiple of `Bt (i−1)`
moves it to a coarser thread), and it never comes back (P0065's `curT_mono`: `curT` is non-increasing after
entry; used here only through `dwell_lt`, which needs no separate statement).

* `dwell_lt`: if `curT c x = curT c y = i ≥ 1` with `E c ≤ x ≤ y`, then `y − x < Bt (i−1)`.
* `card_dwell_le`: the units `u ≥ E c` of any range with `curT c u = i` number at most `Bt (i−1)`.
* **`sum_weight_le`**: for weights `w ≥ 0`, a threshold `i0 ≥ 1` and a bound `W ≥ w i` for `i < i0` (the "capped"
  threads),
  `Σ_{u∈[a,b), u ≥ E c} w (curT c u) ≤ Σ_{i ∈ [i0, thr0 c]} Bt (i−1)·w i + (b − a)·W`.
  With `w i = 1/x_i`, `x_i = n·Bt i/T` on uncapped threads, `Bt (i−1)/x_i = ρT/n`, this becomes P0150 §1.1's bound
  (informal substitution; no declaration here instantiates these rates).
-/

namespace Pool.P0159

open Finset Pool.P0065

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {D : ℕ} {Bt : ℕ → ℕ}

/-- **Dwell time.** Two units at which the copy is in the same thread `i ≥ 1` are less than `Bt (i−1)` apart. -/
theorem dwell_lt (hB : BtHyp D Bt) (c : ι) {x y i : ℕ} (hi : 1 ≤ i) (hEx : E c ≤ x) (hxy : x ≤ y)
    (hx : curT E thr0 D Bt c x = i) (hy : curT E thr0 D Bt c y = i) : y - x < Bt (i - 1) := by
  by_contra hcon
  push Not at hcon
  have hpos := hB.pos (i - 1)
  -- the multiple of `Bt (i-1)` in `(x, x + Bt (i-1)]`
  set m := (x / Bt (i - 1) + 1) * Bt (i - 1) with hm
  have hm1 : x < m := by
    have := Nat.lt_div_mul_add (a := x) hpos
    rw [hm, add_mul, one_mul]; linarith
  have hm2 : m ≤ x + Bt (i - 1) := by
    have := Nat.div_mul_le_self x (Bt (i - 1))
    rw [hm, add_mul, one_mul]; omega
  have hdvd : Bt (i - 1) ∣ m := ⟨x / Bt (i - 1) + 1, by rw [hm, mul_comm]⟩
  have h1 := curT_le_canonT (E := E) (thr0 := thr0) (D := D) (Bt := Bt) c (lt_of_le_of_lt hEx hm1)
    (show m ≤ y by omega)
  have h2 := canonT_le_of_dvd (D := D) hdvd
  omega

/-- **Units spent in thread `i ≥ 1`** (after entry), in any range: at most `Bt (i−1)`. -/
theorem card_dwell_le (hB : BtHyp D Bt) (c : ι) {i : ℕ} (hi : 1 ≤ i) (a b : ℕ) :
    ((Finset.Ico a b).filter (fun u => E c ≤ u ∧ curT E thr0 D Bt c u = i)).card ≤ Bt (i - 1) := by
  classical
  set S := (Finset.Ico a b).filter (fun u => E c ≤ u ∧ curT E thr0 D Bt c u = i) with hS
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · set x0 := S.min' h with hx0
    have hx0S : x0 ∈ S := S.min'_mem h
    have hsub : S ⊆ Finset.Ico x0 (x0 + Bt (i - 1)) := by
      intro u hu
      have hle : x0 ≤ u := S.min'_le u hu
      simp only [hS, Finset.mem_filter] at hu hx0S
      have := dwell_lt hB c hi hx0S.2.1 hle hx0S.2.2 hu.2.2
      simp only [Finset.mem_Ico]; omega
    calc S.card ≤ (Finset.Ico x0 (x0 + Bt (i - 1))).card := Finset.card_le_card hsub
      _ = Bt (i - 1) := by simp

/-- **Variance proxy of a migrating copy.** -/
theorem sum_weight_le (hB : BtHyp D Bt) (c : ι) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {i0 : ℕ} (hi0 : 1 ≤ i0)
    {W : ℝ} (hW : ∀ i, i < i0 → w i ≤ W) (a b : ℕ) :
    ∑ u ∈ (Finset.Ico a b).filter (fun u => E c ≤ u), w (curT E thr0 D Bt c u) ≤
      ∑ i ∈ Finset.Icc i0 (thr0 c), (Bt (i - 1) : ℝ) * w i + ((b - a : ℕ) : ℝ) * W := by
  classical
  set A := (Finset.Ico a b).filter (fun u => E c ≤ u) with hA
  have hW0 : 0 ≤ W := (hw 0).trans (hW 0 (by omega))
  -- split by capped (< i0) and uncapped (≥ i0) current thread
  rw [← Finset.sum_filter_add_sum_filter_not A (fun u => i0 ≤ curT E thr0 D Bt c u)]
  have hcap : ∑ u ∈ A.filter (fun u => ¬ i0 ≤ curT E thr0 D Bt c u), w (curT E thr0 D Bt c u) ≤
      ((b - a : ℕ) : ℝ) * W := by
    calc ∑ u ∈ A.filter (fun u => ¬ i0 ≤ curT E thr0 D Bt c u), w (curT E thr0 D Bt c u)
        ≤ ∑ _u ∈ A.filter (fun u => ¬ i0 ≤ curT E thr0 D Bt c u), W :=
          Finset.sum_le_sum fun u hu => hW _ (by simp only [Finset.mem_filter] at hu; omega)
      _ = (A.filter (fun u => ¬ i0 ≤ curT E thr0 D Bt c u)).card * W := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b - a : ℕ) : ℝ) * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW0
          have : (A.filter (fun u => ¬ i0 ≤ curT E thr0 D Bt c u)).card ≤ (Finset.Ico a b).card :=
            (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
          rw [Nat.card_Ico] at this; exact_mod_cast this
  have hunc : ∑ u ∈ A.filter (fun u => i0 ≤ curT E thr0 D Bt c u), w (curT E thr0 D Bt c u) ≤
      ∑ i ∈ Finset.Icc i0 (thr0 c), (Bt (i - 1) : ℝ) * w i := by
    -- group by the thread value
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => curT E thr0 D Bt c u) (t := Finset.Icc i0 (thr0 c))
      (fun u hu => by
        simp only [hA, Finset.mem_filter] at hu
        simp only [Finset.mem_Icc]
        exact ⟨hu.2, curT_le_thr0 c u⟩)]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_Icc] at hi
    have hfib : ∑ u ∈ (A.filter (fun u => i0 ≤ curT E thr0 D Bt c u)).filter (fun u => curT E thr0 D Bt c u = i),
        w (curT E thr0 D Bt c u) =
        ((A.filter (fun u => i0 ≤ curT E thr0 D Bt c u)).filter (fun u => curT E thr0 D Bt c u = i)).card * w i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun u hu => by simp only [Finset.mem_filter] at hu; rw [hu.2]
    rw [hfib]
    refine mul_le_mul_of_nonneg_right ?_ (hw i)
    have hsub : (A.filter (fun u => i0 ≤ curT E thr0 D Bt c u)).filter (fun u => curT E thr0 D Bt c u = i) ⊆
        (Finset.Ico a b).filter (fun u => E c ≤ u ∧ curT E thr0 D Bt c u = i) := by
      intro u hu
      simp only [hA, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1.1.1, hu.1.1.2, hu.2⟩
    have := (Finset.card_le_card hsub).trans (card_dwell_le hB c (by omega) a b)
    exact_mod_cast this
  linarith

/-- **P0150 §1.1's form.** If every uncapped thread `i ≥ i0` has `Bt (i−1)·w i ≤ K0` (for `w i = 1/x_i` with
`x_i = n·Bt i/T` and ratio `Bt (i−1) = ρ·Bt i`, `K0 = ρT/n`), the variance proxy of a copy on `[a, b)` is at most
`(thr0 c + 1 − i0)·K0 + (b − a)·W`. -/
theorem sum_weight_le' (hB : BtHyp D Bt) (c : ι) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {i0 : ℕ} (hi0 : 1 ≤ i0)
    {W K0 : ℝ} (hW : ∀ i, i < i0 → w i ≤ W) (hK : ∀ i, i0 ≤ i → (Bt (i - 1) : ℝ) * w i ≤ K0) (a b : ℕ) :
    ∑ u ∈ (Finset.Ico a b).filter (fun u => E c ≤ u), w (curT E thr0 D Bt c u) ≤
      ((thr0 c + 1 - i0 : ℕ) : ℝ) * K0 + ((b - a : ℕ) : ℝ) * W := by
  refine (sum_weight_le hB c w hw hi0 hW a b).trans ?_
  have : ∑ i ∈ Finset.Icc i0 (thr0 c), (Bt (i - 1) : ℝ) * w i ≤ ∑ _i ∈ Finset.Icc i0 (thr0 c), K0 :=
    Finset.sum_le_sum fun i hi => hK i (Finset.mem_Icc.1 hi).1
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at this
  linarith

end Pool.P0159
