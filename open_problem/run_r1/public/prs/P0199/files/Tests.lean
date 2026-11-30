import Pool.P0199.Corr
import Pool.P0190.Tests

/-!
# Tests for the correspondence
P0190's degenerate instance `mp lam` (one copy, no BASE/exploitation position, no merge within the caps) and a richer
instance `mp2 lam` (below): `Hyp`, fits, and `run_inv`/`act_run` for all loss sequences, coin paths and `u ≤ 9`. -/

open Pool.P0001 Pool.P0050 Pool.P0190 Pool.P0190.Tests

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

/-! ### A richer instance
Two copies (`c` enters at process round `c`, arm `c`), one thread with two levels and merges at the end of EVERY round
(`Bt = 1`, `lev = 0`, so P0052's merge with filter bits runs each round and reads the table rebuilt from both copies),
positions `0` slot (copy `0` if a member, else copy `1`), `1` BASE, `2` exploitation; a two-state BASE; ALG draws copy `1`
when active and stores the last bit; `Lw = 1/3`, `mw = 1`. -/
/-- A two-state BASE: state = last observed bit; pulls arm `1` iff the state is `true`. -/
noncomputable abbrev bit : CoinAlg 2 where
  S := Bool
  Y := Unit
  Z := Unit
  μ := PMF.pure ()
  ν := PMF.pure ()
  s0 := false
  act _ s _ := if s then 1 else 0
  upd _ _ _ b _ := b
noncomputable abbrev par2 (lam : ℝ) : Pool.P0181.Par 2 (Fin 2) where
  E c := c
  thr0 _ := 0
  θ := 0
  R := 1
  K := 1
  D := 1
  Lv := 2
  Bt _ := 1
  lev _ _ := 0
  S := 3
  N := 1
  occ V y := if y = 0 then (if (0 : Fin 2) ∈ V then some 0 else if (1 : Fin 2) ∈ V then some 1 else none) else none
  arm c := c
  Lw _ _ := 1 / 3
  isSlot y := decide (y = 0)
  isBase y := decide (y = 1)
  cB := 1
  Bmin := 1
  Λ _ _ := lam
  AB := bit
  σA := Bool
  sA0 := false
  draw _ V _ := if (1 : Fin 2) ∈ V then some 1 else none
  updA _ _ _ _ b := b
  occ_slot V y x h := by by_cases hy : y = 0 <;> simp_all
  occ_mem V y x h := by
    by_cases hy : y = 0
    · simp only [hy, if_true] at h
      by_cases h0 : (0 : Fin 2) ∈ V
      · simp only [if_pos h0, Option.some.injEq] at h; rw [← h]; exact h0
      · by_cases h1 : (1 : Fin 2) ∈ V
        · simp only [if_neg h0, if_pos h1, Option.some.injEq] at h; rw [← h]; exact h1
        · simp [h0, h1] at h
    · simp [hy] at h
  slot_base y h := by simp only [decide_eq_true_eq] at h; simp [h]
  draw_mem _ V _ x h := by
    by_cases h1 : (1 : Fin 2) ∈ V
    · simp only [if_pos h1, Option.some.injEq] at h; rw [← h]; exact h1
    · simp [h1] at h
noncomputable abbrev mp2 (lam : ℝ) : MPar 2 (Fin 2) where
  P := par2 lam
  mw _ _ := 1
  Lf := 0
  Ns := 2
  TT := 10
  TB := 10
  Tc := 10
  ps := 1 / 2
  q := 1 / 2
  hps := by norm_num
  hq := by norm_num
  fA := inferInstance
  nS := ⟨by norm_num⟩
  nN := ⟨by norm_num⟩
theorem hyp_instance2 (lam : ℝ) : Hyp (mp2 lam) where
  hD := by norm_num
  hLv := by norm_num
  hlev := fun _ _ => by norm_num
  hmw := fun _ _ => by norm_num
/-- Merges run at the end of every round on this instance. -/
theorem merge_every_round (lam : ℝ) (r u : ℕ) : (mp2 lam).P.Bt r ∣ u + 1 := one_dvd _
theorem fit_instance2 (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mp2 lam) × Zc (mp2 lam)) (v : ℕ) :
    (Pool.P0095.members (mp2 lam).P.D (mp2 lam).P.Lv (SPu (mp2 lam) ℓ ω v)).card ≤ (mp2 lam).Ns :=
  (Finset.card_le_univ _).trans (by simp)
/-- The full invariant on the richer instance (start pools of both copies, the table between them, retirement flags,
BASE counts at entry, BASE's two-valued state and count, ALG's state), for every loss sequence, coin path and `u ≤ 9`. -/
theorem run_inv_instance2 (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mp2 lam) × Zc (mp2 lam)) (u : ℕ) (hu : u ≤ 9) :
    Inv ℓ ω u ((mach (mp2 lam)).run ℓ ω (u + 1)) :=
  run_inv (hyp_instance2 lam) (W := 1) le_rfl (fun _ _ => le_rfl) u (by simp; omega) (by simp; omega)
    (by simp; omega) (fun v _ => fit_instance2 lam ℓ ω v)
theorem act_run_instance2 (lam : ℝ) (ℓ : LossSeq 2) (ω : ℕ → Yc (mp2 lam) × Zc (mp2 lam)) (u : ℕ) (hu : u ≤ 9) :
    (mach (mp2 lam)).act (u + 1) ((mach (mp2 lam)).run ℓ ω (u + 1)) (ω (u + 1)).1 =
      Pool.P0181.play (mp2 lam).P (sh ℓ) (ωR (mp2 lam) ω) (ωsM (mp2 lam) ω) (φM (mp2 lam) ω) u :=
  act_run (hyp_instance2 lam) (W := 1) le_rfl (fun _ _ => le_rfl) u (by simp; omega) (by simp; omega)
    (by simp; omega) (fun v _ => fit_instance2 lam ℓ ω v)

end Pool.P0199.Tests
