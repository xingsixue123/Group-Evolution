import Pool.P0104.Basic

/-!
# Tests for the threaded machine

* `prmEx`: a concrete parameter set (copy type `Fin 4`, two threads with epochs `2, 1`, two levels, one
  filter iteration, `L = 2`, capacity `3`).
* `memBits_instance`: the memory bound on that instance.
* `decH_encH_instance`: Hedge codes decode to what was encoded.
* `capF_caps` (control): the capped cast saturates (`capF 3 5 = 3`) and is exact below the cap
  (`capF 3 2 = 2`).
* `pl_mkP_instance`: on the instance, sub-pool `(1, 1)` of the flattened family is the family's `(1, 1)`;
  `pl_out_of_range` (negative control): level `ℓ = 2 ≥ Lv` is never stored.
* Behaviour of the update: `initRaw_samples` / `initRaw_none` (day-0 sampling with all coins true / false),
  `hedge_resets` / `hedge_continues` (a specialist restarts at the end of its dyadic block and continues
  inside it), `table_new` (a new copy starts with zero table entries).
-/

namespace Pool.P0104.Tests

open Pool.P0104

/-- A concrete parameter set. -/
noncomputable def prmEx : Prm 2 (Fin 4) where
  E c := c.val / 2
  thr0 c := c.val % 2
  arm c := ⟨c.val % 2, Nat.mod_lt _ (by norm_num)⟩
  D := 2
  Lv := 2
  Bt r := if r = 0 then 2 else 1
  lev _ _ := 0
  θ := 1
  R := 1
  K := 1
  Lf := 0
  L := 2
  η := 1 / 2
  δ := 1 / 8
  Ns := 3
  TT := 4
  NN := 4
  MM := 20

lemma memBits_instance :
    (mach prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ.memBits ≤
      prmEx.Ns * Real.logb 2 (Fintype.card (Fin 4) * 2 ^ (prmEx.Lt + 1) * prmEx.HB + 1) +
        (prmEx.Ns * prmEx.Ns : ℕ) * Real.logb 2 (prmEx.TT + 1) :=
  memBits_mach_le prmEx _ _

lemma decH_encH_instance (f : Fin (prmEx.L + 1) → Fin (prmEx.NN + 1) × Fin (prmEx.MM + 1)) :
    decH prmEx (encH prmEx f) = f := decH_encH prmEx f

lemma capF_caps : (capF 3 5 : ℕ) = 3 ∧ (capF 3 2 : ℕ) = 2 := by decide

lemma pl_mkP_instance (P : ℕ → ℕ → Finset (Fin 4)) (x : Raw prmEx) (hx : x.1 = mkP prmEx P) :
    pl prmEx x 1 1 = P 1 1 :=
  pl_mkP prmEx x hx (by decide) (by decide)

/-! ### Behaviour of the update (positive and negative controls) -/

open Classical in
/-- Positive control (day-0 sampling): with all coins `true`, copy `0` (entry unit `0`, thread `0`) is in the
pool of the day-0 state. -/
lemma initRaw_samples : (0 : Fin 4) ∈ Pool.P0078.U (initRaw prmEx (fun _ => true)) := by
  rw [Pool.P0078.mem_U]
  refine ⟨⟨0, by decide⟩, ?_⟩
  show (0 : Fin 4) ∈ Pool.P0065.startPools prmEx.E prmEx.thr0 prmEx.D prmEx.Lv prmEx.Bt
    (ωz prmEx (fun _ => true)) 0 (fun _ _ => ∅) (0 / prmEx.Lv) (0 % prmEx.Lv)
  simp only [Pool.P0065.startPools, Pool.P0065.sample]
  rw [if_pos (by simp [prmEx])]
  refine Finset.mem_union_right _ ?_
  simp [Pool.P0065.newAtT, prmEx, ωz]

open Classical in
/-- Negative control (day-0 sampling): with all coins `false`, the day-0 pool is empty. -/
lemma initRaw_none : Pool.P0078.U (initRaw prmEx (fun _ => false)) = ∅ := by
  ext c
  simp only [Finset.notMem_empty, iff_false, Pool.P0078.mem_U, not_exists]
  intro k
  show c ∉ Pool.P0065.startPools prmEx.E prmEx.thr0 prmEx.D prmEx.Lv prmEx.Bt
    (ωz prmEx (fun _ => false)) 0 (fun _ _ => ∅) (k.1 / prmEx.Lv) (k.1 % prmEx.Lv)
  simp only [Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT, ωz]
  split_ifs <;> simp

/-- Hedge reset: at the end of unit `1` (day `2`), the level-`1` block (length `2`) ends, so every present
copy's level-`1` specialist restarts at `(0, 0)`. -/
lemma hedge_resets (x : Raw prmEx) (β : Fin 4 → ℕ) (z : Jd prmEx → Bool) (c : Fin 4)
    (hc : c ∈ Pool.P0078.U (unitEnd prmEx x 1 β z)) :
    decH prmEx ((unitEnd prmEx x 1 β z).2.2 c) ⟨1, by decide⟩ = (0, 0) := by
  rw [decH_unitEnd prmEx x 1 β z c hc]
  rw [if_neg (fun h => h.2 (by decide))]

/-- Hedge continuation (the matching positive control): at the end of unit `0` (day `1`) the level-`2` block
(length `4`) does not end, so a copy present before and after keeps and extends its level-`2` data. -/
lemma hedge_continues (x : Raw prmEx) (β : Fin 4 → ℕ) (z : Jd prmEx → Bool) (c : Fin 4)
    (hc : c ∈ Pool.P0078.U (unitEnd prmEx x 0 β z)) (hc0 : c ∈ Pool.P0078.U x) :
    decH prmEx ((unitEnd prmEx x 0 β z).2.2 c) ⟨2, by decide⟩ =
      (capF prmEx.NN (hN prmEx x c ⟨2, by decide⟩ + β c),
        capF prmEx.MM ((hM prmEx x c ⟨2, by decide⟩ + kM prmEx x β).toNat)) := by
  rw [decH_unitEnd prmEx x 0 β z c hc]
  rw [if_pos ⟨hc0, by decide⟩]

/-- A copy entering the pool starts with zero table entries. -/
lemma table_new (x : Raw prmEx) (a : ℕ) (β : Fin 4 → ℕ) (z : Jd prmEx → Bool) (c d : Fin 4)
    (hc : c ∉ Pool.P0078.U x) : (unitEnd prmEx x a β z).2.1 c d = 0 :=
  unitEnd_table_new prmEx x a β z hc d

/-- Negative control for the range hypotheses of `pl_mkP`/`pl_eq_of`: a level `ℓ ≥ Lv` is never stored. -/
lemma pl_out_of_range (x : Raw prmEx) : pl prmEx x 0 2 = ∅ := by
  unfold pl
  rw [dif_neg (by decide)]

end Pool.P0104.Tests
