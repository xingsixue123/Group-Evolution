import Pool.P0199.Corr
import Pool.P0190.Tests

/-!
# Tests for the correspondence

On P0190's test instance `mp lam` (one copy, one slot position holding it, constant BASE, `S = 1`, `Lw = mw = 1`):
* `hyp_instance`: the regime `Hyp` holds (so `run_inv`/`act_run` are not vacuous);
* `fit_instance`: every start pool fits (`|ι| = 1 ≤ Ns = 2`);
* `act_run_instance`: for every loss sequence and every coin path, the machine's arm at machine round `u + 1` is P0181's
  play at process round `u`, for all `u ≤ 9` (the caps `TT = TB = Tc = 10`).
-/

open Pool.P0001 Pool.P0190 Pool.P0190.Tests

namespace Pool.P0199.Tests

theorem hyp_instance (lam : ℝ) : Hyp (mp lam) where
  hD := by norm_num
  hLv := by norm_num
  hlev := fun _ _ => by norm_num
  hmw := fun _ _ => by norm_num

theorem fit_instance (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mp lam) × Zc (mp lam)) (v : ℕ) :
    (Pool.P0095.members (mp lam).P.D (mp lam).P.Lv (SPu (mp lam) ℓ ω v)).card ≤ (mp lam).Ns :=
  (Finset.card_le_univ _).trans (by simp)

theorem act_run_instance (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mp lam) × Zc (mp lam)) (u : ℕ) (hu : u ≤ 9) :
    (mach (mp lam)).act (u + 1) ((mach (mp lam)).run ℓ ω (u + 1)) (ω (u + 1)).1 =
      Pool.P0181.play (mp lam).P (sh ℓ) (ωR (mp lam) ω) (ωsM (mp lam) ω) (φM (mp lam) ω) u :=
  act_run (hyp_instance lam) (W := 1) le_rfl (fun _ _ => le_rfl) u (by simp; omega) (by simp; omega)
    (by simp; omega) (fun v _ => fit_instance lam ℓ ω v)

end Pool.P0199.Tests
