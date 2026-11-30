import Pool.P0280.Split
import Pool.P0247.Tests

/-! Tests for the window-budget form of P0256's split remainder. -/

namespace Pool.P0280.Tests

open Finset Pool.P0001 Pool.P0194

/-- **`restDsplit_le_win` instantiates** on P0223's two-thread instance `par2` (every run fits), with thread `1`
fine, budget `v ≡ 1`, `ρ₀ = c = 0`, `ρ₁ = 1`, for every run and horizon. -/
example (ℓ : LossSeq 2) (ω : ℕ → RC Pool.P0223.Tests.par2)
    (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (T : ℕ) :=
  restDsplit_le_win Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) ω T Pool.P0223.Tests.layOK_par2 (fun _ _ => Pool.P0247.Tests.fits_par2' _)
    (fun j => by fin_cases j <;> norm_num [Pool.P0223.Tests.par2]) (fun j => j = 1) 1 (fun _ => 1)
    (fun _ => zero_le_one) 0 0 1 zero_le_one

/-- **`good_restDsplit_win` instantiates** on `par2` with a path-dependent budget (the index of round `u`'s draw
coin) and `G` = every thread fits. -/
example (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin Pool.P0223.Tests.par2.K → Fin 1 → Bool) (rc₀ : RC Pool.P0223.Tests.par2)
    (T : ℕ) (hL : Pool.P0223.Tests.par2.IsLaw) :=
  good_restDsplit_win Pool.P0223.Tests.par2 ℓ (fun _ => true) φ (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) hL rc₀ T Pool.P0223.Tests.layOK_par2
    (fun j => by fin_cases j <;> norm_num [Pool.P0223.Tests.par2]) (fun j => j = 1) 1
    (fun ω u => (((ω u).2.1 : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) 0 0 1 zero_le_one
    (fun ω => ∀ t < T, Pool.P0176.Fits Pool.P0223.Tests.par2.Lv Pool.P0223.Tests.par2.sl
      (sp Pool.P0223.Tests.par2 ℓ (Pool.P0210.extR _ rc₀ ω) (fun _ => true) φ t)) (fun _ h => h)

end Pool.P0280.Tests
