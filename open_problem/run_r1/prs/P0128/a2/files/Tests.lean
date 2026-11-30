import Pool.P0128.Corr
import Pool.P0104.Tests

/-! Tests for P0128, on P0104's instance `prmEx` (`Ns = 3`). -/

namespace Pool.P0128.Tests

open Pool.P0104 Pool.P0104.Tests

local instance : NeZero prmEx.Ns := ⟨by decide⟩

/-- The wrapper on `prmEx` is play-blind. -/
example : Pool.P0027.PlayBlind (fom prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ :=
  playBlind_fom prmEx _ _

/-- Its memory: P0104's bound plus `log₂ 3`. -/
example : (fom prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)).toQ.memBits ≤
    prmEx.Ns * Real.logb 2 (Fintype.card (Fin 4) * 2 ^ (prmEx.Lt + 1) * prmEx.HB + 1) +
      (prmEx.Ns * prmEx.Ns : ℕ) * Real.logb 2 (prmEx.TT + 1) + Real.logb 2 prmEx.Ns :=
  memBits_fom_le prmEx _ _

/-- The slot law is uniform and independent of the K-query coin: weight `bernWt / 3`. -/
example (zy : Zw prmEx) : (fomν prmEx (ps := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num) zy).toReal =
    Pool.P0051.bernWt (qd (pv prmEx) (1 / 2) (1 / 4)) zy.1 / 3 := by
  rw [fomν_apply]; rfl

/-- **Negative control: an empty observed slot credits no copy** (no copy's virtual arm equals that slot's virtual
query). -/
example (x : Raw (pv prmEx)) (y : Fin prmEx.Ns) (hy : Pool.P0095.occSort prmEx.Ns (Pool.P0078.U x) y = none)
    (c : Fin 4) : varm c ≠ qry (pv prmEx) x y := fun h => by
  rw [varm_eq_qry_iff] at h; rw [h] at hy; exact Option.some_ne_none _ hy

/-- Distinct copies have distinct virtual arms, none of them `0`. -/
example : varm (0 : Fin 4) ≠ varm 1 ∧ varm (2 : Fin 4) ≠ 0 :=
  ⟨fun h => absurd (varm_inj h) (by decide), varm_ne_zero 2⟩

end Pool.P0128.Tests
