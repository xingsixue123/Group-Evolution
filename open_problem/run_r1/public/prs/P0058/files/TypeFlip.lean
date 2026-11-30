import Pool.P0048.Forced

/-!
# Type-flip coupling: probes versus never-filtered members

Independent coins `ω : ι → Bool` (coin `c` true with probability `p c`, P0048's `wtv`). A run has
two random sets of items: `Mem ω` (surviving *members*: exploited, filter-eligible) and `Prb ω`
(surviving *probes*: never exploited, never filters). The type of an item is a coin; a member is
sampled into a filter only when one of its filter coins fires.

`typeFlip`: suppose that, on an event `G`, turning any set `S` of surviving probes into members
whose filter coins are all `false` (`force (D S) (vM S)`) keeps every item of `S` alive as a member,
and that the likelihood ratio of the two coin configurations is at most `κ^|S|`. Then
`E[1_G · C(|Prb|, k)] ≤ κ^k · E[C(|Mem|, k)]`.

* `typeFlip_tail`: `P(G ∧ |Prb| ≥ N) · C(N, k) ≤ κ^k · E[C(|Mem|, k)]`.
* `expect_choose_le`: with `|Mem| ≤ Pm` always, `E[C(|Mem|, k)] ≤ C(Pm, k)`.
* Item form: `coinsOf τ φ S` (type coins `τ x` and filter coins `φ x` of the items of `S`), member
  values `vT τ`, and `ratio_le_two_pow`: with fair type coins and `∏_{c ∈ φ x} (1 − p c) ≥ 1/2`,
  the ratio is at most `2^|S|` (so `κ = 2`).
* `typeFlip_trivial`: a non-vacuous instance (every item survives; probes = type coin false).
-/

open Finset

namespace Pool.P0058

open Pool.P0048

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The number of `k`-subsets of `X`, as a sum of indicators over all `k`-subsets. -/
theorem choose_card_eq_sum (X : Finset α) (k : ℕ) :
    ((X.card.choose k : ℕ) : ℝ) = ∑ S ∈ (univ : Finset α).powersetCard k, if S ⊆ X then (1 : ℝ) else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.card_powersetCard]
  congr 2
  ext S
  simp [Finset.mem_powersetCard, Finset.mem_filter, and_comm]

theorem force_force_of_subset {A D : Finset ι} (h : A ⊆ D) (u v ω : ι → Bool) :
    force D v (force A u ω) = force D v ω := by
  funext x
  unfold force
  by_cases hx : x ∈ D
  · simp [hx]
  · have : x ∉ A := fun hA => hx (h hA)
    simp [hx, this]

/-- **Type-flip coupling.** If on `G` every set `S` of surviving probes survives as members after its
coins `D S` are forced to the member values `vM S` (type coins true, filter coins false), and the
probe configuration of `S` (coins `A S` false) is at most `κ^|S|` times as likely as the forced
member configuration, then `E[1_G · C(|Prb|, k)] ≤ κ^k · E[C(|Mem|, k)]`. -/
theorem typeFlip (p : ι → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (Mem Prb : (ι → Bool) → Finset α) (G : (ι → Bool) → Prop) [DecidablePred G]
    (A D : Finset α → Finset ι) (vM : Finset α → ι → Bool) (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hAD : ∀ S, A S ⊆ D S)
    (h_probe : ∀ ω S, S ⊆ Prb ω → EvS (A S) (fun _ => false) ω)
    (h_flip : ∀ ω S, S ⊆ Prb ω → G ω → S ⊆ Mem (force (D S) (vM S) ω))
    (h_ratio : ∀ S : Finset α, S.card = k →
      piS p (A S) (fun _ => false) ≤ κ ^ k * piS p (D S) (vM S)) :
    ∑ ω, wtv p ω * ((if G ω then (1 : ℝ) else 0) * ((Prb ω).card.choose k : ℝ)) ≤
      κ ^ k * ∑ ω, wtv p ω * ((Mem ω).card.choose k : ℝ) := by
  have hw : ∀ ω, 0 ≤ wtv p ω := wtv_nonneg hp0 hp1
  simp_rw [choose_card_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (ι → Bool)))]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [← Finset.mul_sum]
  have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
  set g : (ι → Bool) → ℝ := fun ω' => if S ⊆ Mem ω' then 1 else 0 with hg
  have hg0 : ∀ ω', 0 ≤ g ω' := fun ω' => by simp only [hg]; split_ifs <;> norm_num
  -- step 1: pointwise domination
  have h1 : ∑ ω, wtv p ω * ((if G ω then (1 : ℝ) else 0) * (if S ⊆ Prb ω then (1 : ℝ) else 0)) ≤
      ∑ ω, wtv p ω * ((if EvS (A S) (fun _ => false) ω then (1 : ℝ) else 0) *
        (g ∘ force (D S) (vM S)) (force (A S) (fun _ => false) ω)) := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
    simp only [Function.comp_apply, force_force_of_subset (hAD S)]
    by_cases hG : G ω
    · by_cases hP : S ⊆ Prb ω
      · rw [if_pos hG, if_pos hP, if_pos (h_probe ω S hP)]
        simp [hg, h_flip ω S hP hG]
      · simp only [hG, hP, ite_true, ite_false, mul_zero]
        exact mul_nonneg (by split_ifs <;> norm_num) (hg0 _)
    · simp only [hG, ite_false, zero_mul]
      exact mul_nonneg (by split_ifs <;> norm_num) (hg0 _)
  -- step 2: factor out the probe event
  rw [sum_event_force p (A S) (fun _ => false) (g ∘ force (D S) (vM S))] at h1
  simp only [Function.comp_apply, force_force_of_subset (hAD S)] at h1
  set X := ∑ ω, wtv p ω * g (force (D S) (vM S) ω) with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hg0 _)
  -- step 3: the member event
  have h3 : piS p (D S) (vM S) * X ≤ ∑ ω, wtv p ω * g ω := by
    rw [hX, ← sum_event_force p (D S) (vM S) g]
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
    by_cases hE : EvS (D S) (vM S) ω
    · rw [if_pos hE, one_mul, force_eq_self hE]
    · simp only [hE, ite_false, zero_mul]
      exact hg0 ω
  calc _ ≤ piS p (A S) (fun _ => false) * X := h1
    _ ≤ κ ^ k * piS p (D S) (vM S) * X := mul_le_mul_of_nonneg_right (h_ratio S hSk) hX0
    _ ≤ κ ^ k * ∑ ω, wtv p ω * g ω := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hκ k)

/-- Tail form: `P(G ∧ |Prb| ≥ N) · C(N, k) ≤ κ^k · E[C(|Mem|, k)]`. -/
theorem typeFlip_tail (p : ι → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (Mem Prb : (ι → Bool) → Finset α) (G : (ι → Bool) → Prop) [DecidablePred G]
    (A D : Finset α → Finset ι) (vM : Finset α → ι → Bool) (k : ℕ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hAD : ∀ S, A S ⊆ D S)
    (h_probe : ∀ ω S, S ⊆ Prb ω → EvS (A S) (fun _ => false) ω)
    (h_flip : ∀ ω S, S ⊆ Prb ω → G ω → S ⊆ Mem (force (D S) (vM S) ω))
    (h_ratio : ∀ S : Finset α, S.card = k →
      piS p (A S) (fun _ => false) ≤ κ ^ k * piS p (D S) (vM S)) (N : ℕ) :
    (∑ ω, wtv p ω * (if G ω ∧ N ≤ (Prb ω).card then (1 : ℝ) else 0)) * (N.choose k : ℝ) ≤
      κ ^ k * ∑ ω, wtv p ω * ((Mem ω).card.choose k : ℝ) := by
  refine le_trans ?_ (typeFlip p hp0 hp1 Mem Prb G A D vM k κ hκ hAD h_probe h_flip h_ratio)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (wtv_nonneg hp0 hp1 ω)
  by_cases h : G ω ∧ N ≤ (Prb ω).card
  · rw [if_pos h, if_pos h.1, one_mul, one_mul]
    exact_mod_cast Nat.choose_le_choose k h.2
  · rw [if_neg h, zero_mul]
    exact mul_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- With a deterministic member bound `|Mem| ≤ Pm`, `E[C(|Mem|, k)] ≤ C(Pm, k)`. -/
theorem expect_choose_le (p : ι → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (Mem : (ι → Bool) → Finset α) (Pm k : ℕ) (h : ∀ ω, (Mem ω).card ≤ Pm) :
    ∑ ω, wtv p ω * ((Mem ω).card.choose k : ℝ) ≤ (Pm.choose k : ℝ) := by
  calc _ ≤ ∑ ω, wtv p ω * (Pm.choose k : ℝ) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.choose_le_choose k (h ω)) (wtv_nonneg hp0 hp1 ω)
    _ = _ := by rw [← Finset.sum_mul, sum_wtv, one_mul]

/-! ## Item form: one type coin and a set of filter coins per item -/

section Items

variable (τ : α → ι) (φ : α → Finset ι)

/-- Member values: type coins `true`, all other coins (filter coins) `false`. -/
def vT (c : ι) : Bool := decide (c ∈ (univ : Finset α).image τ)

/-- The coins of the items of `S`: their type coins and their filter coins. -/
def coinsOf (S : Finset α) : Finset ι := S.image τ ∪ S.biUnion φ

theorem piS_image_false (hτ : Function.Injective τ) (p : ι → ℝ) (S : Finset α) :
    piS p (S.image τ) (fun _ => false) = ∏ x ∈ S, (1 - p (τ x)) := by
  unfold piS
  rw [Finset.prod_image fun x _ y _ h => hτ h]
  rfl

theorem piS_coinsOf (hτ : Function.Injective τ) (hτφ : ∀ x y, τ x ∉ φ y)
    (hφ : ∀ x y, x ≠ y → Disjoint (φ x) (φ y)) (p : ι → ℝ) (S : Finset α) :
    piS p (coinsOf τ φ S) (vT τ) = ∏ x ∈ S, (p (τ x) * ∏ c ∈ φ x, (1 - p c)) := by
  unfold piS coinsOf
  have hdisj : Disjoint (S.image τ) (S.biUnion φ) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.mp hc'
    exact hτφ x y hy
  rw [Finset.prod_union hdisj, Finset.prod_image fun x _ y _ h => hτ h,
    Finset.prod_biUnion fun x _ y _ hxy => hφ x y hxy, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  congr 1
  · simp [cw, vT]
  · refine Finset.prod_congr rfl fun c hc => ?_
    have : c ∉ (univ : Finset α).image τ := by
      intro h
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
      exact hτφ y x hc
    simp [cw, vT, this]

/-- The likelihood ratio between "all of `S` are probes" and "all of `S` are members that are never
sampled into a filter": with fair type coins and `∏_{c ∈ φ x} (1 − p c) ≥ 1/2`, it is at most `2^|S|`. -/
theorem ratio_le_two_pow (hτ : Function.Injective τ) (hτφ : ∀ x y, τ x ∉ φ y)
    (hφ : ∀ x y, x ≠ y → Disjoint (φ x) (φ y)) (p : ι → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) (hfair : ∀ x, p (τ x) = 1 / 2)
    (hfilt : ∀ x, 1 / 2 ≤ ∏ c ∈ φ x, (1 - p c)) (S : Finset α) :
    piS p (S.image τ) (fun _ => false) ≤ 2 ^ S.card * piS p (coinsOf τ φ S) (vT τ) := by
  rw [piS_image_false τ hτ, piS_coinsOf τ φ hτ hτφ hφ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun x _ => by rw [hfair]; norm_num) fun x _ => ?_
  rw [hfair]
  nlinarith [hfilt x]

end Items

/-! ## Non-vacuity: members and probes are the items with type coin true / false -/

/-- In the trivial process where every item survives, the probes are the items with type coin
`false` and the members those with type coin `true`; flipping a probe makes it a member. The theorem
then compares the factorial moments of two binomial counts. -/
theorem typeFlip_trivial (τ : α → ι) (hτ : Function.Injective τ) (p : ι → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hfair : ∀ x, p (τ x) = 1 / 2) (k : ℕ) :
    ∑ ω, wtv p ω * ((1 : ℝ) * ((univ.filter fun x => ω (τ x) = false).card.choose k : ℝ)) ≤
      2 ^ k * ∑ ω, wtv p ω * (((univ.filter fun x => ω (τ x) = true).card.choose k : ℝ)) := by
  have h := typeFlip p hp0 hp1 (fun ω => univ.filter fun x => ω (τ x) = true)
    (fun ω => univ.filter fun x => ω (τ x) = false) (fun _ => True)
    (fun S => S.image τ) (coinsOf τ (fun _ => ∅)) (fun _ => vT τ) k 2 (by norm_num)
    (fun S => Finset.subset_union_left)
    (fun ω S hS c hc => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact (Finset.mem_filter.mp (hS hx)).2)
    (fun ω S _ _ x hx => by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      have hm : τ x ∈ coinsOf τ (fun _ => (∅ : Finset ι)) S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem τ hx)
      unfold force
      rw [if_pos hm]
      simp [vT])
    (fun S hS => by
      have := ratio_le_two_pow τ (fun _ => ∅) hτ (fun _ _ => Finset.notMem_empty _)
        (fun _ _ _ => Finset.disjoint_empty_left _) p hp0 hp1 hfair (fun _ => by norm_num) S
      rwa [hS] at this)
  simpa using h

end Pool.P0058
