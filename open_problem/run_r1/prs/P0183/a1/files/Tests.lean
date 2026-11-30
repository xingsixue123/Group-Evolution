import Pool.P0183.ZHyp

/-! Tests for `zOut` / `hypB_zOut`. -/

namespace Pool.P0183.Tests

open Pool.P0065 Pool.P0135 Pool.P0183

/-- **Non-vacuity**: the hypotheses of `hypB_zOut` hold on a one-copy, one-thread instance (`ι = Fin 1`, `D = 1`,
`Bt = 1`, `Lv = 2`, `T = 1`), for any retirement rule, slot sequence and coins. -/
example (θ : ℝ) (R K : ℕ) (s : ℕ) (L : ℕ → Fin 1 → ℝ) (rh : ℕ → Fin 1 → (ℕ → ℝ) → Bool) (y : ℕ → Fin s)
    (ωs : Fin 1 → Bool) (φ : ℕ → ℕ → ℕ → Fin K → Fin 1 → Bool) :
    HypB 1 1 (fun _ => 1)
      (zOut (fun _ => 0) (fun _ => 0) θ R K 1 2 (fun _ => 1) (fun _ _ => 0) s L rh y 1 (fun _ _ => 0) ωs φ)
      (fun _ => .bad) :=
  hypB_zOut ⟨by norm_num, fun _ => by norm_num, fun r hr => by omega, rfl⟩ (by norm_num)
    (fun _ _ => by norm_num) (by norm_num)
    (fun j a _ _ ha => by omega) (fun j a hj _ _ => by omega)

/-- **Negative control (why `bev` reports the thread AFTER inheritance).** Two threads (`Bt = 2, 1`), horizon `2`:
an outcome that reports a retirement at `e = 2` of the copy that entered thread `1` at `0` with its ENTRY thread `1`
violates `HypB.bnc`, because the level-0 boundary `2 ∈ (0, 2]` is crossed. `zOut` reports `curT`, which is `0` there. -/
theorem entry_thread_violates :
    ¬ HypB 2 2 (fun r => if r = 0 then 2 else 1) (fun τ r => if τ = 0 ∧ r = 1 then .bev 2 1 else .bad)
      (fun _ => .bad) := by
  intro h
  exact h.bnc 0 1 2 1 (by simp) (by norm_num) (by norm_num) (by simp) 0 2 (by norm_num) (by simp) (by norm_num)
    le_rfl

end Pool.P0183.Tests
