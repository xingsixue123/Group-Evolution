import Pool.P0160.RetCert

/-! Tests for the certificate with retiring members. -/

open Finset

namespace Pool.P0160.Tests

open Pool.P0030 Pool.P0061 Pool.P0148 Pool.P0160

/-- **Retired piece (positive control).** A member retired from round `0` on `[0, 2)`: ALG's estimated loss
`A = 1` per round, the meta-arm's IX data and drawn losses `1`, fake data `d = 1`. All hypotheses of
`piece_of_retire` hold (the active part is empty), and the conclusion reads `2 ≤ 2`. -/
theorem retired_piece :
    ∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ _ => (1 : ℝ)) u (0 : Fin 1) + 2 * (0 + 0 + 0) +
      ∑ u ∈ Ico 0 2, (fun _ => (0 : ℝ)) u :=
  piece_of_retire (f := (0 : Fin 1)) 0 0 2 (by norm_num) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) le_rfl le_rfl le_rfl
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ => le_rfl) (fun _ _ => rfl)

/-- **Negative control: the fake data are needed.** Same retired piece (retired from round `0`, so the active part is
empty), but the member's data on the retired part are a stale slot estimate `0`. The retired-part hypotheses of
`piece_of_retire` hold (learner vs the meta-arm `2 ≤ 2`, meta-arm IX `2 ≤ 2`, drawn losses `≤ 1`), the fake-data
hypothesis fails, and so does the conclusion (`2 ≤ 0`). -/
theorem fake_needed :
    (∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u + 0 +
      ∑ u ∈ Ico 0 2, (fun _ => (0 : ℝ)) u) ∧
    (∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u + 0) ∧
    (∀ u : ℕ, (fun _ => (1 : ℝ)) u ≤ 1) ∧
    ¬ (∀ u : ℕ, 0 ≤ u → (fun _ _ => (0 : ℝ)) u (0 : Fin 1) = 1) ∧
    ¬ (∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ _ => (0 : ℝ)) u (0 : Fin 1) + 2 * (0 + 0 + 0) +
      ∑ u ∈ Ico 0 2, (fun _ => (0 : ℝ)) u) := by
  refine ⟨by simp, by simp, fun _ => le_rfl, fun h => by norm_num at h, by simp⟩

/-- Two copies entering at `0`: comparator `0` (loss `1`), member `1` (loss `0`, exact data). -/
def E0 : Fin 2 → ℕ := fun _ => 0
def ℓg : ℕ → Fin 2 → ℝ := fun _ f => if f = 0 then 1 else 0

lemma cov_g : Covered E0 (cumL ℓg) 2 0 {1} 0 1 := by
  refine ⟨[1], le_rfl, by simp, ⟨le_rfl, by simp [E0]⟩, ?_⟩
  simp [pieceSum, Lint, cumL, ℓg, E0]

/-- **`cover_cert_ret` instantiates** (P0148's positive instance through the per-piece form, `β = 0`): the learner
plays the perfect member, so `Σ A = 0 ≤ Σ d`. Conclusion `−2 ≤ 0`. -/
theorem cover_cert_ret_instance :
    ∑ u ∈ Ico (E0 0) 2, ((fun _ => (0 : ℝ)) u - ℓg u 0) ≤
      0 + (1 : ℕ) * 0 + 0 + 0 + ∑ u ∈ Ico (E0 0) 2, (fun _ => (0 : ℝ)) u :=
  cover_cert_ret E0 2 ℓg ℓg (fun _ => 0) (fun _ => 0) (fun _ => 0) le_rfl (Pres := fun f => f = 1)
    (fun f hf s s' _ _ _ _ => by subst hf; simp [ℓg])
    (fun f hf => by simpa using hf) cov_g (by simp) (by simp)

end Pool.P0160.Tests
