import Pool.P0160.RetCert

/-! Tests for the certificate with retiring members. -/

open Finset

namespace Pool.P0160.Tests

open Pool.P0030 Pool.P0061 Pool.P0148 Pool.P0160

/-- **Retired piece (positive control).** A member retired from round `0` on `[0, 2)`: ALG's estimated loss
`A = 1` per round, the meta-arm's IX data and drawn losses `1`, fake data `d = 1`. All hypotheses of
`piece_of_retire` hold (the active part is empty), and the conclusion reads `2 ≤ 2`. -/
theorem retired_piece :
    ∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ _ => (1 : ℝ)) u (0 : Fin 1) + (2 * 0 + 2 * 0 + 0) +
      ∑ u ∈ Ico 0 2, (fun _ => (0 : ℝ)) u :=
  piece_of_retire (f := (0 : Fin 1)) 0 0 2 (by norm_num) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) le_rfl le_rfl le_rfl
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ => le_rfl) (fun _ _ _ => rfl)

/-- **Negative control: the fake data are needed.** Same retired piece (retired from round `0`, so the active part is
empty), but the member's data on the retired part are a stale slot estimate `0`. The retired-part hypotheses of
`piece_of_retire` hold (learner vs the meta-arm `2 ≤ 2`, meta-arm IX `2 ≤ 2`, drawn losses `≤ 1`), the fake-data
hypothesis fails, and so does the conclusion (`2 ≤ 0`). -/
theorem fake_needed :
    (∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u + 0 +
      ∑ u ∈ Ico 0 2, (fun _ => (0 : ℝ)) u) ∧
    (∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u + 0) ∧
    (∀ u : ℕ, (fun _ => (1 : ℝ)) u ≤ 1) ∧
    ¬ (∀ u : ℕ, 0 ≤ u → u < 2 → (fun _ _ => (0 : ℝ)) u (0 : Fin 1) = 1) ∧
    ¬ (∑ u ∈ Ico 0 2, (fun _ => (1 : ℝ)) u ≤ ∑ u ∈ Ico 0 2, (fun _ _ => (0 : ℝ)) u (0 : Fin 1) + (2 * 0 + 2 * 0 + 0) +
      ∑ u ∈ Ico 0 2, (fun _ => (0 : ℝ)) u) := by
  refine ⟨by simp, by simp, fun _ => le_rfl, fun h => by norm_num at h; exact absurd (h 0) (by norm_num), by simp⟩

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

/-! ### Composed test: a cover member that retires strictly inside the record

Comparator `0` (loss `1` every round), cover member `1`, record `[0, 4)`. The member is active on `[0, 2)` with data
`0` (the learner plays it, `A = 0`) and RETIRES at `r = 2`; afterwards its cover data are the fake `1` and the
learner plays the base meta-arm (`A = 1`, IX data and drawn losses `1`). Every piece `[s, s') ⊆ [0, 4)` of member `1`
gets its bound from `piece_of_retire` with `r = 2` (both the active and the retired blocks are used when
`s < 2 < s'`), and these feed `cover_cert_ret`'s `hpiece`. -/

/-- Cover data: member `1` has `0` before its retirement at `2` and the fake `1` afterwards; the comparator has `1`. -/
def dR : ℕ → Fin 2 → ℝ := fun u f => if f = 0 then 1 else if u < 2 then 0 else 1

/-- The learner's estimated loss: `0` while it plays member `1`, `1` (the meta-arm) after the retirement. -/
def AR : ℕ → ℝ := fun u => if u < 2 then 0 else 1

lemma AR_eq (u : ℕ) : AR u = dR u 1 := by simp [AR, dR]

lemma cov_R : Covered E0 (cumL dR) 4 0 {1} 0 1 := by
  refine ⟨[1], le_rfl, by simp, ⟨le_rfl, by simp [E0]⟩, ?_⟩
  simp [pieceSum, Lint, cumL, dR, E0, Finset.sum_range_succ]
  norm_num

/-- `piece_of_retire` at `r = 2` for every piece `[s, s')` of member `1` (both blocks used when `s < 2 < s'`). -/
theorem piece_R (s s' : ℕ) (hss : s ≤ s') :
    ∑ u ∈ Ico s s', AR u ≤ ∑ u ∈ Ico s s', dR u 1 + (2 * 0 + 2 * 0 + 0) + ∑ u ∈ Ico s s', (fun _ => (0 : ℝ)) u :=
  piece_of_retire (f := (1 : Fin 2)) 2 s s' hss dR dR dR AR (fun _ => 0) (fun _ => 1) (fun _ => 1)
    le_rfl le_rfl le_rfl
    (by simp only [Finset.sum_const_zero, add_zero]; exact Finset.sum_le_sum fun u _ => (AR_eq u).le)
    (by simp only [add_zero]; exact le_rfl)
    (by simp only [add_zero]; exact le_rfl)
    (by simp only [Finset.sum_const_zero, add_zero]
        exact Finset.sum_le_sum fun u _ => by unfold AR; split_ifs <;> norm_num)
    (by simp only [add_zero]; exact le_rfl)
    (fun _ => le_rfl) (fun u hu _ => by simp [dR]; omega)

/-- The mixed piece `[1, 3)` (active round `1`, retired round `2`) evaluates to `1 ≤ 1`. -/
theorem piece_R_mixed :
    ∑ u ∈ Ico 1 3, AR u ≤ ∑ u ∈ Ico 1 3, dR u 1 + (2 * 0 + 2 * 0 + 0) + ∑ u ∈ Ico 1 3, (fun _ => (0 : ℝ)) u :=
  piece_R 1 3 (by norm_num)

/-- **Composed instance.** `cover_cert_ret` with `hpiece := piece_R` (member `1` retires at `2`, strictly inside the
record `[0, 4)`): the comparator's record cost `Σ (A − ℓ₀) = 2 − 4` is `≤ 0`. -/
theorem cover_cert_ret_retiring :
    ∑ u ∈ Ico (E0 0) 4, (AR u - dR u 0) ≤
      0 + (1 : ℕ) * (2 * 0 + 2 * 0 + 0) + 0 + 0 + ∑ u ∈ Ico (E0 0) 4, (fun _ => (0 : ℝ)) u :=
  cover_cert_ret E0 4 dR dR AR AR (fun _ => 0) (by norm_num) (Pres := fun f => f = 1)
    (fun f hf s s' _ _ hss _ => by subst hf; exact piece_R s s' hss)
    (fun f hf => by simpa using hf) cov_R (by simp) (by simp)

end Pool.P0160.Tests
