import Pool.P0104.Basic

/-!
# Tests for the threaded machine

* `prmEx`: a concrete parameter set (copy type `Fin 4`, two threads with epochs `2, 1`, two levels, one
  filter iteration, `L = 2`, capacity `3`).
* `memBits_instance`: the memory bound on that instance.
* `decH_encH_instance`: Hedge codes decode to what was encoded.
* `capF_caps` (control): the capped cast saturates (`capF 3 5 = 3`) and is exact below the cap
  (`capF 3 2 = 2`).
* `pl_mkP_instance`: on the instance, sub-pool `(1, 1)` of the flattened family is the family's `(1, 1)`.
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

end Pool.P0104.Tests
