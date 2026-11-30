import Pool.P0184.WalkFin
import Pool.P0153.Tests

/-!
# Tests for `walk_sum_fin`

On P0135's satisfiable instance `hyp_J` (`T = 8`, `B 0 = 4`, `B 1 = 2`; walk `[0,3)` (b″) of thread 0, `[3,4)` free
covered, `[4,6)`, `[6,8)` finest bad; P0153's `walkJ`).
-/

namespace Pool.P0184.Tests

open Pool.P0135 Pool.P0137 Pool.P0153 Pool.P0135.Tests Pool.P0153.Tests Pool.P0184

/-- Per-round costs: `-2` on the (b″)-record, `1` elsewhere. -/
noncomputable def hcJ : ℕ → ℝ := fun u => if u < 3 then -2 else 1

/-- **Positive instance**: every hypothesis holds (counted records cost `len`, the (b″)-record of thread 0 costs
`-6 = -(B 0·a 1 + c)`), so the conclusion is available. -/
theorem instance_J :
    ∑ u ∈ Finset.range 8, hcJ u ≤
      8 * 1 + ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * (nBadB 8 BI tJ (j - 1) : ℝ) * 1 +
        (nBadB 8 BI tJ (2 - 1) : ℝ) * 2 + 0 * ((theWalkB 2 8 BI tJ gI).countP freeBad : ℝ) := by
  refine walk_sum_fin hyp_J hcJ (fun ℓ => ℓ) (fun _ => 1) 2 0 (fun _ => 6)
    (fun _ _ => by norm_num) (by norm_num) (fun _ _ ℓ _ => by simp) (fun ℓ hℓ => ?_) ?_ ?_ ?_ ?_
  · have h2 : BI (2 - 1) = 2 := rfl
    rw [h2] at hℓ
    have h1 : ℓ ≤ 2 := by omega
    exact_mod_cast h1
  · intro x hx _
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hcJ, len, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range] <;> norm_num
  · intro x hx e i hout
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp at hout
    simp [hcJ, Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]; norm_num
  · intro x hx hfb
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [freeBad] at hfb
  · intro i _
    simp only [Finset.Ico_self, Finset.sum_singleton, show Finset.Ico 1 2 = {1} from rfl]
    split_ifs <;> simp [BI] <;> norm_num

/-- **Negative control for `hw`**: with an uncompensated (b″)-record of positive cost (`+1` per round on `[0,3)`,
`w 0 = -3`) and all other hypotheses holding with `f = 0`, `a = 0`, `c = cf = 0`, the conclusion `Σ ≤ 0` fails
(`Σ = 3`). This only shows that `w ≥ 0` is needed (here `hw` reduces to `0 ≤ w i`); `hw_domination_needed`
below shows that `w ≥ 0` is not enough. -/
theorem hw_needed :
    let hc : ℕ → ℝ := fun u => if u < 3 then 1 else 0
    (∀ x ∈ theWalkB 2 8 BI tJ gI, counted x = true →
      ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ (fun _ : ℕ => (0 : ℝ)) (len x)) ∧
    (∀ x ∈ theWalkB 2 8 BI tJ gI, ∀ e i, x.out = .bev e i →
      ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ -(fun _ : ℕ => (-3 : ℝ)) i) ∧
    (8 : ℝ) * 0 + ∑ j ∈ Finset.Ico 1 2, (BI (j - 1) : ℝ) * (nBadB 8 BI tJ (j - 1) : ℝ) * 0 +
        (nBadB 8 BI tJ (2 - 1) : ℝ) * 0 + 0 * ((theWalkB 2 8 BI tJ gI).countP freeBad : ℝ) <
      ∑ u ∈ Finset.range 8, hc u := by
  intro hc
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hct
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [counted] at hct
    all_goals simp only [hc]; norm_num [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
  · intro x hx e i hout
    rw [walkJ] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp at hout
    simp only [hc, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  · simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

/-! ### A second instance: one level, a (b″)-end that shortens a counted record

`R = 1`, `T = 4`, `B ≡ 2`: the copy at 0 is (b″)-ended at round 1 (thread 0), a free copy at 1 is covered at 2, the
copy at 2 is covered at 4. No epoch start is bad, so `nBadB = 0`. -/

def B2 : ℕ → ℕ := fun _ => 2

def tK : ℕ → ℕ → Out := fun τ _ => if τ = 0 then .bev 1 0 else if τ = 2 then .cov 4 else .bad

def gK : ℕ → Out := fun u => if u = 1 then .cov 2 else .bad

theorem hyp_K : HypB 1 4 B2 tK gK where
  pos := by intro r; simp [B2]
  dvd := by intro r hr; omega
  hR := by norm_num
  hT := by decide
  lb := by
    intro τ r e _ hτ _ he
    unfold tK at he; split_ifs at he with h1 h2 <;> cases he; subst h2; simp [B2]
  ub := by
    intro τ r e _ _ _ he
    unfold tK at he; split_ifs at he with h1 h2 <;> cases he; norm_num
  edvd := by
    intro τ r e _ _ _ he
    unfold tK at he; split_ifs at he with h1 h2 <;> cases he; exact ⟨2, rfl⟩
  align := by intro τ r e _ _ hr _ j m hj; omega
  blt := by
    intro τ r e j _ _ _ he
    unfold tK at he; split_ifs at he with h1 h2 <;> cases he; subst h1; omega
  bnc := by
    intro τ r e j _ _ _ he i m hi
    unfold tK at he; split_ifs at he with h1 h2 <;> cases he; omega
  flt := by
    intro u e _ he
    unfold gK at he; split_ifs at he with h1 <;> cases he; subst h1; decide
  falign := by
    intro u e _ he j m hj hm h1 h2
    unfold gK at he; split_ifs at he with h0 <;> cases he; subst h0; omega
  fblt := by
    intro u e j _ he
    unfold gK at he; split_ifs at he <;> cases he
  fbnc := by
    intro u e j _ he
    unfold gK at he; split_ifs at he <;> cases he

lemma canonK2 : Pool.P0057.canon 1 B2 2 = 0 := by
  unfold Pool.P0057.canon; rw [Nat.find_eq_zero]; left; decide

lemma canonK4 : Pool.P0057.canon 1 B2 4 = 0 := by
  unfold Pool.P0057.canon; rw [Nat.find_eq_zero]; left; decide

theorem walkK : theWalkB 1 4 B2 tK gK =
    [⟨0, 1, 0, false, .bev 1 0⟩, ⟨1, 2, 1, true, .cov 2⟩, ⟨2, 4, 0, false, .cov 4⟩] := by
  unfold theWalkB
  simp [potB, walkB, tK, gK, next, B2, canonK2, canonK4]

theorem nBadK : nBadB 4 B2 tK 0 = 0 := by
  unfold nBadB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs ⟨hd, hb⟩
  simp only [Finset.mem_range] at hs
  interval_cases s <;> simp [tK] at hb <;> simp [B2] at hd

/-- **Negative control for the domination in `hw`, with `w = 0` and `c > 0`.** Take a (b″)-record of cost `0`
(`w ≡ 0`, so `w ≥ 0`), `a ≡ 0`, `c = 1`, `f ℓ = [ℓ < 2]`, and per-round cost `1` at round 1 only. Every hypothesis of
`walk_sum_fin` except `hw` holds (`hw` at thread 0 asks `c = 1 ≤ w 0 = 0`). The conclusion reads `1 ≤ 0`, since
`nBadB = 0` and there is no free bad record: the short counted record `[1,2)` exists only because of the (b″)-end
at 1, and with `w = 0` nothing pays for it. So `w` must dominate the count weight, not merely be nonnegative. -/
theorem hw_domination_needed :
    let hc : ℕ → ℝ := fun u => if u = 1 then 1 else 0
    let f : ℕ → ℝ := fun ℓ => if ℓ < 2 then 1 else 0
    (∀ j < 1, ∀ ℓ : ℕ, B2 j ≤ ℓ → f ℓ ≤ ℓ * 0) ∧
    (∀ ℓ : ℕ, ℓ < B2 (1 - 1) → f ℓ ≤ 1) ∧
    (∀ x ∈ theWalkB 1 4 B2 tK gK, counted x = true →
      ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ f (len x)) ∧
    (∀ x ∈ theWalkB 1 4 B2 tK gK, ∀ e i, x.out = .bev e i →
      ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ -(fun _ : ℕ => (0 : ℝ)) i) ∧
    (∀ x ∈ theWalkB 1 4 B2 tK gK, freeBad x = true → ∑ u ∈ Finset.Ico x.start x.stop, hc u ≤ 0) ∧
    ¬ (∑ j ∈ Finset.Ico 1 1, (if 0 ≤ j - 1 then (B2 (j - 1) : ℝ) * 0 else 0) +
        (if 0 ≤ 1 - 1 then (1 : ℝ) else 0) ≤ (fun _ : ℕ => (0 : ℝ)) 0) ∧
    (4 : ℝ) * 0 + ∑ j ∈ Finset.Ico 1 1, (B2 (j - 1) : ℝ) * (nBadB 4 B2 tK (j - 1) : ℝ) * 0 +
        (nBadB 4 B2 tK (1 - 1) : ℝ) * 1 + 0 * ((theWalkB 1 4 B2 tK gK).countP freeBad : ℝ) <
      ∑ u ∈ Finset.range 4, hc u := by
  intro hc f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj ℓ hℓ
    have : ¬ ℓ < 2 := by simp [B2] at hℓ; omega
    simp only [f, if_neg this]; norm_num
  · intro ℓ _; simp only [f]; split_ifs <;> norm_num
  · intro x hx hct
    rw [walkK] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp [counted] at hct
    all_goals simp only [hc, f, len, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_zero]; norm_num
  · intro x hx e i hout
    rw [walkK] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp at hout
    simp only [hc, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  · intro x hx hfb
    rw [walkK] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [freeBad] at hfb
  · simp
  · rw [nBadK]
    simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero, Finset.Ico_self, Finset.sum_empty]
    norm_num

end Pool.P0184.Tests
