import Pool.P0031.MergeCore

/-!
# Sanity checks for `CoveredBy`

Two experts, `0` (entered at epoch 0) and `1` (entered at epoch 1), horizon `t = 3`, filter `{0}`.
* Positive control: if expert 0 has loss 0 and expert 1 has loss 1 per epoch, expert 1 is covered
  (the chain "expert 0 on `[1, 3)`" has loss 0 ≤ 2 + μ).
* Negative control: if expert 0 has loss 1 and expert 1 has loss 0 per epoch, expert 1 is **not**
  covered with margin `μ = 1/2`: every admissible chain uses expert 0 only and has loss 2.
-/

namespace Pool.P0031

/-- Entry epochs for the tests: expert `i` enters at epoch `i`. -/
def testE : ℕ → ℕ := fun i => i

/-- Losses for the positive control. -/
noncomputable def testGood : ℕ → ℕ → ℝ := fun i _ => if i = 0 then 0 else 1

/-- Losses for the negative control. -/
noncomputable def testBad : ℕ → ℕ → ℝ := fun i _ => if i = 0 then 1 else 0

lemma test_covered : CoveredBy testGood testE 3 1 {0} 1 := by
  refine ⟨[(0, 1)], ⟨by simp [testE], ?_, List.isChain_singleton _, by simp⟩, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp [testE]
  · simp [chainLoss, nextStart, L, testGood, testE]
    norm_num

/-- A chain that only uses expert `f`, with nondecreasing starts from `a` and all starts `≤ t`,
has the loss of `f` over `[a, t)`. -/
lemma chainLoss_const (c : ℕ → ℕ → ℝ) (t f : ℕ) :
    ∀ (ch : List (ℕ × ℕ)) (a : ℕ), ch.head?.map Prod.snd = some a → (∀ x ∈ ch, x.1 = f ∧ x.2 ≤ t) →
      List.IsChain (fun x y : ℕ × ℕ => x.2 ≤ y.2) ch → chainLoss c t ch = L c f a t
  | [], a, h, _, _ => by simp at h
  | [(g, b)], a, h, hf, _ => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    have := (hf (g, b) (by simp)).1
    simp only at this
    subst h; subst this
    simp [chainLoss, nextStart]
  | (g, b) :: (g', b') :: rest, a, h, hf, hc => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    subst h
    have hg : g = f := (hf (g, b) (by simp)).1
    subst hg
    rw [List.isChain_cons_cons] at hc
    have ih := chainLoss_const c t g ((g', b') :: rest) b' (by simp)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hc.2
    have hb't : b' ≤ t := (hf (g', b') (by simp)).2
    simp only [chainLoss, nextStart] at ih ⊢
    rw [ih, L_add c hc.1 hb't]

lemma test_not_covered : ¬ CoveredBy testBad testE 3 (1 / 2) {0} 1 := by
  rintro ⟨ch, ⟨hhead, hmem, hchain, _⟩, hle⟩
  have hconst : ∀ x ∈ ch, x.1 = 0 ∧ x.2 ≤ 3 := by
    intro x hx
    obtain ⟨hF, _, ht⟩ := hmem x hx
    exact ⟨by simpa using hF, ht⟩
  rw [chainLoss_const testBad 3 0 ch (testE 1) hhead hconst hchain] at hle
  simp [L, testBad, testE] at hle
  norm_num at hle

end Pool.P0031
