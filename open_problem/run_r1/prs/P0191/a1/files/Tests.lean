import Pool.P0191.DZConc

namespace Pool.P0191.Tests

open Finset Pool.P0176 Pool.P0191

/-- One thread with two slots of rate `1/4` each and non-slot rounds of weight `1/2`: normalized. -/
theorem norm2 : Norm (fun _ : Fin 1 => 2) (fun _ => (1 / 4 : ℝ)) (1 / 2) := by
  unfold Norm
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp [wRT, Fin.sum_univ_two]; norm_num

theorem blk01 : blockMem 1 (fun _ _ => ({0, 1} : Finset (Fin 2))) ((0 : Fin 1) : ℕ) = {0, 1} := by
  ext x; simp [blockMem]

/-- **Unbiasedness on an instance**: copy `1` of the fitting block `{0, 1}` (2 slots, rate `1/4`), active, gains on
average its unit loss over a unit of 3 rounds. -/
example (ℓr : ℕ → Fin 2 → ℝ) (Bm : ℝ) :
    ∑ zc : Fin 3 → RT 1 (fun _ => 2), wU (fun _ => 2) 3 (fun _ => (1 / 4 : ℝ)) (1 / 2) zc *
        dzIncO 1 3 Bm (fun _ => (1 / 4 : ℝ)) ℓr 0 ∅
          (obsU 1 (fun _ => 2) 3 (sortLay (fun _ => 2)) (fun _ _ => ({0, 1} : Finset (Fin 2))) zc) 1 =
      ∑ t : Fin 3, ℓr (0 * 3 + t) 1 :=
  unit_mean 1 (fun _ => 2) 3 Bm (fun _ => (1 / 4 : ℝ)) ℓr (sortLay (fun _ => 2)) (layOK_sort _) (1 / 2) norm2
    (fun _ _ => {0, 1}) 0 ∅ 1 (Finset.notMem_empty 1) 0 (by rw [blk01]; decide)
    (fun j hj => absurd (Subsingleton.elim j 0) hj) (by rw [blk01]; decide) (by norm_num)

/-- **Negative control: unbiasedness needs the fit.** One thread with ONE slot of rate `1/2` and the block `{0, 1}`:
the sorted layout never shows copy `1`, so its expected contribution per round is `0`, not its loss `1`. -/
example : ∑ r : RT 1 (fun _ => 1), wRT (fun _ => 1) (fun _ => (1 / 2 : ℝ)) (1 / 2) r *
    dzC 1 1 (fun _ => (1 / 2 : ℝ)) (fun _ _ => 1) 0 (1 : Fin 2) 0
      (obsR 1 1 (fun _ => 1) (sortLay (fun _ => 1)) (fun _ _ => ({0, 1} : Finset (Fin 2))) r) = 0 := by
  have hs : (({0, 1} : Finset (Fin 2)).sort (· ≤ ·)) = [0, 1] := by
    have h := Finset.sort_insert (s := ({1} : Finset (Fin 2))) (a := 0) (r := (· ≤ ·)) (by decide) (by decide)
    rw [Finset.sort_singleton] at h; exact h
  have hb : blockMem 1 (fun _ _ => ({0, 1} : Finset (Fin 2))) 0 = {0, 1} := by ext x; simp [blockMem]
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp [obsR, dzC, sortLay, Pool.P0095.occSort, hb, hs]

/-- **Joint positive control for `prob_not_goodDZ`** (every hypothesis discharged): one thread, two slots of rate
`1/4`, `Lv = 2`, merges at level `0`, the sorted layout, losses in `[0, 1]`, any retirement rule and coins. -/
example (ℓr : ℕ → Fin 2 → ℝ) (hℓ0 : ∀ u x, 0 ≤ ℓr u x) (hℓ1 : ∀ u x, ℓr u x ≤ 1) (Bm θ : ℝ) (R K T : ℕ)
    (rh : ℕ → Fin 2 → (ℕ → ℝ) → Bool) (E thr0 : Fin 2 → ℕ) (Bt : ℕ → ℕ) (ωs : Fin 2 → Bool)
    (φ : ℕ → ℕ → ℕ → Fin K → Fin 2 → Bool) (c : Fin 2) :=
  prob_not_goodDZ 2 (fun _ : Fin 1 => 2) 3 Bm (fun _ => (1 / 4 : ℝ)) ℓr rh E thr0 θ R K Bt (fun _ _ => 0)
    (sortLay (fun _ => 2)) ωs φ (by norm_num) (by norm_num) (fun _ _ => by norm_num) (layOK_sort _) (1 / 2)
    (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) norm2 hℓ0 hℓ1 c (L := 1) one_pos T

/-- The copy-last layout is also admissible. -/
example (c : Fin 2) : LayOK (fun _ : Fin 1 => 2) (lastLay (fun _ => 2) c) := layOK_last _ c

end Pool.P0191.Tests
