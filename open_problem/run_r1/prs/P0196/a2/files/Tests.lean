import Pool.P0196.Probing
import Pool.P0181.Tests

/-!
# Tests for the probing-term bound

* `sum_checks_pos` (positive control of the check lemma with two interior checks): increments `1` on `[0,5)`,
  checks every `2` rounds at partial sums `2, 4 ≤ 4`, conclusion `5 ≤ 4 + 2`.
* `checks_needed` (negative control): with `M = 1` the check hypothesis fails at `m = 2`.
* On P0181's occupied-slot instance `parO` (copy 0 sampled at round 0, one slot holding it):
  `active0` (copy 0 is active at round 0), `nSlots0` (it holds exactly one slot position, so `hplace` holds at
  `T = 1`), and `probe_parO` (positive control): `probe_total_le_count` instantiated with an ACTIVE member,
  `T = 1`, `b = 1`, `Λb = W = 0` (copy 0 is active at round 0 by `active0`). This instance
  has no interior check boundary, so `hconc` and `hΛ` hold vacuously there; the check logic is exercised by
  `sum_checks_pos`.
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0181 Pool.P0181.Tests

namespace Pool.P0196.Tests

theorem sum_checks_pos :
    ∑ t ∈ Ico 0 5, (fun _ => (1 : ℝ)) t ≤ 4 + ((2 : ℕ) : ℝ) := by
  apply sum_le_of_checks (fun _ => (1 : ℝ)) (fun _ => le_rfl) 0 5 2 (by norm_num) (by norm_num) 4 (by norm_num)
  intro m hm1 hm2 _
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.sub_zero]
  have : m ≤ 4 := by omega
  exact_mod_cast this

theorem checks_needed :
    ¬ ∀ m, 0 < m → m < 5 → 2 ∣ m → ∑ t ∈ Ico 0 m, (fun _ => (1 : ℝ)) t ≤ 1 := by
  intro h
  have := h 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

variable (ℓ : LossSeq 2) (ω : ℕ → RC parO) (φ : ℕ → ℕ → ℕ → Fin parO.K → Fin 1 → Bool)

theorem active0 : (0 : Fin 1) ∈ active parO ℓ ω (fun _ => true) φ 0 := by
  unfold active
  rw [Finset.mem_sdiff]
  exact ⟨mem0 ℓ ω φ, by simp [pool, Pool.P0156.gRun]⟩

theorem nSlots0 (x : Fin 1) :
    nSlots parO ℓ (fun _ => true) φ ω 0 x =
      if x ∈ active parO ℓ ω (fun _ => true) φ 0 then 1 else 0 := by
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  rw [if_pos (active0 ℓ ω φ)]
  have hm := mem0 ℓ ω φ
  have haux : (pool parO ℓ ω (fun _ => true) φ 0).aux = ∅ := rfl
  unfold nSlots occAt
  simp only [parO] at hm ⊢
  rw [if_pos hm, haux]
  simp

/-- **Positive control with an active member.** -/
theorem probe_parO :
    ∑ t ∈ range 1, ∑ y : Fin parO.S, Pool.P0187.probeVal parO ℓ (fun _ => true) φ ω t y ≤ (0 + 0 + 1) * 1 := by
  have h := probe_total_le_count parO ℓ (fun _ => true) φ ω 1 (fun _ => 1) (by decide) 0 0 (by norm_num)
    (fun t ht x => by
      have : t = 0 := by omega
      subst this; exact nSlots0 ℓ ω φ x)
    (fun _ _ => le_rfl) (fun _ _ => by simp [parO])
    (fun x _ t ht => by
      have : t = 0 := by omega
      subst this
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      simp only [parO]
      exact ⟨fun _ => ⟨le_rfl, by norm_num⟩, fun _ => active0 ℓ ω φ⟩)
    (fun _ _ c _ hc => by omega)
    (fun _ _ m hm1 hm2 _ => by simp [parO] at hm1; omega)
  have hB : ((parO.Bmin : ℕ) : ℝ) = 1 := by simp [parO]
  rw [hB] at h
  have key : ∀ (p : Fin 1 → Prop) [DecidablePred p], (((univ : Finset (Fin 1)).filter p).card : ℝ) ≤ 1 := by
    intro p _
    have h1 := Finset.card_filter_le (univ : Finset (Fin 1)) p
    have h2 : (univ : Finset (Fin 1)).card = 1 := rfl
    exact_mod_cast h1.trans h2.le
  exact le_trans h (mul_le_mul_of_nonneg_left (key _) (by norm_num))

end Pool.P0196.Tests
