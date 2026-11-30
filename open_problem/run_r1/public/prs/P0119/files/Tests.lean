import Pool.P0119.FOCount
import Pool.P0082.Tests

/-! Tests for P0119. -/

namespace Pool.P0119.Tests

open Pool.P0048

/-- **Positive control for `forced_count_real`.** One fair coin, one opportunity (the coin is `true`), weight
`f = 1[coin]`. Forcing makes the weight `1` on every run, so the left side is `1`; the realized weight is at most
`1` and the opportunity has probability `1/2`, so the bound is `1/(1/2) = 2`. -/
example : (∑ ω : Fin 1 → Bool, wtv (fun _ => (1 : ℝ) / 2) ω *
      ∑ _a : Fin 1, (if (force {0} (fun _ => true) ω) 0 then (1 : ℝ) else 0)) ≤ 1 / (1 / 2) :=
  forced_count_real (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ : Fin 1 => ({0} : Finset (Fin 1))) (fun _ _ => true) (fun _ ω => if ω 0 then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) 1 (1 / 2) (by norm_num)
    (fun _ => by simp [piS, cw])
    (fun ω => by
      rw [Fin.sum_univ_one]
      split_ifs <;> norm_num)

/-- The left side of the previous example is exactly `1`: the forced coin is always `true`. -/
example : (∑ ω : Fin 1 → Bool, wtv (fun _ => (1 : ℝ) / 2) ω *
      ∑ _a : Fin 1, (if (force {0} (fun _ => true) ω) 0 then (1 : ℝ) else 0)) = 1 := by
  have : ∀ ω : Fin 1 → Bool, force {0} (fun _ => true) ω 0 = true := fun ω => by simp [force]
  simp only [this, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
    mul_one]
  exact sum_wtv _

/-- `count_bad_FO`'s probability hypothesis `hpi` is satisfiable with fair coins and `π = (1/2)^N`
(P0082's `piS_half_ge`). -/
example {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) (v : κ → Bool) :
    ((1 : ℝ) / 2) ^ Fintype.card κ ≤ piS (fun _ => (1 : ℝ) / 2) S v :=
  Pool.P0082.Tests.piS_half_ge S v

open Pool.P0065 Pool.P0082 in
/-- **Joint positive control for `count_bad_FO`.** All hypotheses of the main theorem are discharged together on a
concrete instance: two arms (`ι = Fin 2`, entry times `E i = i`, thresholds `thr0 ≡ 0`), one thread (`D = 1`,
`Bt ≡ 1`), `Lv = 2`, `lev ≡ 0`, horizon `NE = 2`, one slot (`s = 1`), comparators `cstar j a = a mod 2`, fair coins,
and `π = (1/2)^N` with `N` the number of coins. So the theorem is not vacuous. -/
example (θ : ℝ) (R K Lt S : ℕ) (L : ℕ → Fin 2 → ℝ) :=
  count_bad_FO (ι := Fin 2) (NE := 2) (Lt := Lt) (fun i => i.val) (fun _ => 0) θ R K 1 2 (fun _ => 1)
    (fun _ _ => 0) 1 L
    ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num) (fun _ _ => by norm_num)
    (fun _ a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩)
    (fun j a _ _ ha => by simp [Nat.mod_eq_of_lt ha])
    (fun j a hj _ _ => show 0 = j by omega)
    (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (((1 : ℝ) / 2) ^ Fintype.card (SlotC 2 1 Lt K × Fin 2)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    (fun j a h => Pool.P0082.Tests.piS_half_ge _ _) S

end Pool.P0119.Tests
