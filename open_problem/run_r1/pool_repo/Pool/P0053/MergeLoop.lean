import Pool.P0040.FilterShrink

/-!
# Fixed-length merge loop and the sub-pool schedule with a hard cap (component C3 of P0045)

**Merge loop.** Starting from a pool `W`, a merge performs a fixed number `k` of filter iterations. Each iteration
draws a fresh filter `F` (every current member independently with probability `p`, law `Pool.P0040.wt`) and replaces
`W` by `Pool.P0040.filterSet Cov W F`. Here `Cov` is any cover test implied by P0040's `Covered` (the Peng–Rubinstein
benchmark cover, margin `1`). There is no size estimation and no early stop.
* `loopPr p Cov k W P`: the probability that the final pool satisfies `P` (a real-valued recursion over the fresh
  filters).
* `loopPr_card_gt_le`: union bound over the iterations, from any per-iteration shrink bound.
* `step_card_le_whp`, `loop_card_le_whp`, `loop12_card_le_whp`: the per-iteration bound from P0040's
  `filterSet_card_le_whp`. With `12 K` iterations the final pool has at most `max thr (|W| / 4)` members, except with
  probability `≤ 12 K (2 K |W|^(K+1) (1 - p)^m + exp (-x))`.

**Schedule.** Levels `ℕ → Finset α`. At each epoch the entrants join level `0`, and a cascade merges level `k` into
level `k + 1` for `k < v τ`. Every assignment goes through the hard cap `capTo M` (keep the `M` smallest members in the order of `α`).
* `levels_card_le`: every level has at most `M` members on every execution path, whatever the merge realizations.
* `no_truncation`: if every merge actually performed satisfies `|output| ≤ max thr (|input| / 4)`, with `thr ≤ M`,
  at most `E ≤ M` entrants per epoch and at least one merge per epoch, then no cap ever removes an expert.
* `pool_card_le`: levels `0, …, L` hold at most `(L + 1) M` experts in total; `levels_eq_empty_of_gt`: if every epoch
  performs at most `L` merges, the levels above `L` are empty, so this bounds the whole pool.

The probability that every merge of a whole run satisfies the factor bound (a union bound over the calls of a process
whose filters are fresh at each call) is not here. It belongs to the pool process (component C4 of P0045).
-/

namespace Pool.P0053

open Finset Pool.P0040

open scoped Classical

variable {α : Type*} [LinearOrder α]

/-- Law of the fixed-length merge loop: `loopPr p Cov k W P` is the probability that the pool obtained from `W`
by `k` filter iterations satisfies `P`. Each iteration draws a fresh filter `F` (every current member
independently with probability `p`) and replaces the pool `W` by `filterSet Cov W F`. -/
noncomputable def loopPr (p : ℝ) (Cov : Finset α → α → Prop) : ℕ → Finset α → (Finset α → Prop) → ℝ
  | 0, W, P => if P W then 1 else 0
  | k + 1, W, P => ∑ F ∈ W.powerset, wt p W F * loopPr p Cov k (filterSet Cov W F) P

variable {p : ℝ} {Cov : Finset α → α → Prop}

lemma filterSet_subset (W F : Finset α) : filterSet Cov W F ⊆ W := by
  intro x hx
  unfold filterSet at hx
  rw [mem_union, mem_inter, mem_filter] at hx
  rcases hx with ⟨-, h⟩ | ⟨h, -⟩ <;> exact h

lemma loopPr_zero (W : Finset α) (P : Finset α → Prop) : loopPr p Cov 0 W P = if P W then 1 else 0 := rfl

lemma loopPr_succ (k : ℕ) (W : Finset α) (P : Finset α → Prop) :
    loopPr p Cov (k + 1) W P = ∑ F ∈ W.powerset, wt p W F * loopPr p Cov k (filterSet Cov W F) P := rfl

lemma loopPr_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (W : Finset α) (P : Finset α → Prop), 0 ≤ loopPr p Cov k W P
  | 0, W, P => by rw [loopPr_zero]; split_ifs <;> norm_num
  | k + 1, W, P => by
    rw [loopPr_succ]
    exact sum_nonneg fun F _ => mul_nonneg (wt_nonneg hp0 hp1 W F) (loopPr_nonneg hp0 hp1 k _ P)

lemma loopPr_le_one (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (W : Finset α) (P : Finset α → Prop), loopPr p Cov k W P ≤ 1
  | 0, W, P => by rw [loopPr_zero]; split_ifs <;> norm_num
  | k + 1, W, P => by
    rw [loopPr_succ]
    calc ∑ F ∈ W.powerset, wt p W F * loopPr p Cov k (filterSet Cov W F) P
        ≤ ∑ F ∈ W.powerset, wt p W F * 1 :=
          sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (loopPr_le_one hp0 hp1 k _ P)
            (wt_nonneg hp0 hp1 W F)
      _ = 1 := by rw [← sum_mul, sum_wt, one_mul]

/-- Monotonicity in the event; only the pools reachable from `W` (subsets of `W`) matter. -/
lemma loopPr_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (W : Finset α) {P P' : Finset α → Prop}, (∀ V ⊆ W, P V → P' V) →
      loopPr p Cov k W P ≤ loopPr p Cov k W P'
  | 0, W, P, P', h => by
    rw [loopPr_zero, loopPr_zero]
    by_cases hP : P W
    · simp only [hP, h W subset_rfl hP, ite_true, le_refl]
    · simp only [hP, ite_false]; split_ifs <;> norm_num
  | k + 1, W, P, P', h => by
    rw [loopPr_succ, loopPr_succ]
    apply sum_le_sum
    intro F _
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp0 hp1 W F)
    exact loopPr_mono hp0 hp1 k _ fun V hV hPV => h V (hV.trans (filterSet_subset W F)) hPV

lemma loopPr_false : ∀ (k : ℕ) (W : Finset α), loopPr p Cov k W (fun _ => False) = 0
  | 0, W => by simp [loopPr_zero]
  | k + 1, W => by rw [loopPr_succ]; exact sum_eq_zero fun F _ => by rw [loopPr_false k]; ring

/-- An event that fails on every subset of `W` has probability `0`. -/
lemma loopPr_eq_zero (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (W : Finset α) {P : Finset α → Prop}
    (h : ∀ V ⊆ W, ¬ P V) : loopPr p Cov k W P = 0 := by
  apply le_antisymm _ (loopPr_nonneg hp0 hp1 k W P)
  calc loopPr p Cov k W P ≤ loopPr p Cov k W (fun _ => False) :=
        loopPr_mono hp0 hp1 k W fun V hV hPV => h V hV hPV
    _ = 0 := loopPr_false k W

/-- **Union bound over the iterations of the loop.** Suppose that, for every pool `W ⊆ W₀` with at least
`thr` members, one filter iteration fails to shrink `W` to at most `ρ |W|` members with probability at most `δ`.
Then after `k` iterations from any `W ⊆ W₀`, the pool has at most `max thr (ρ ^ k |W|)` members, except with
probability at most `k δ`. -/
theorem loopPr_card_gt_le (thr ρ δ : ℝ) (hρ0 : 0 ≤ ρ) (hδ : 0 ≤ δ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₀ : Finset α)
    (hstep : ∀ W ⊆ W₀, thr ≤ W.card → pr p W (fun F => ρ * W.card < (filterSet Cov W F).card) ≤ δ) :
    ∀ (k : ℕ) (W : Finset α), W ⊆ W₀ →
      loopPr p Cov k W (fun V => max thr (ρ ^ k * W.card) < V.card) ≤ k * δ
  | 0, W, _ => by
    have hn : ¬ max thr (ρ ^ 0 * W.card) < (W.card : ℝ) := by
      simp only [pow_zero, one_mul, not_lt]; exact le_max_right _ _
    simp [loopPr_zero, hn]
  | k + 1, W, hW => by
    by_cases hthr : thr ≤ W.card
    · rw [loopPr_succ]
      -- split each term according to whether the filter step shrinks the pool
      have hterm : ∀ F ∈ W.powerset,
          wt p W F * loopPr p Cov k (filterSet Cov W F)
            (fun V => max thr (ρ ^ (k + 1) * W.card) < V.card) ≤
          wt p W F * (k * δ + if ρ * W.card < (filterSet Cov W F).card then 1 else 0) := by
        intro F _
        apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp0 hp1 W F)
        by_cases hbad : ρ * W.card < (filterSet Cov W F).card
        · simp only [hbad, ite_true]
          have := loopPr_le_one (Cov := Cov) hp0 hp1 k (filterSet Cov W F)
            (fun V => max thr (ρ ^ (k + 1) * W.card) < V.card)
          have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ
          linarith
        · simp only [hbad, ite_false, add_zero]
          push Not at hbad
          have hsub : filterSet Cov W F ⊆ W₀ := (filterSet_subset W F).trans hW
          refine le_trans (loopPr_mono hp0 hp1 k _ ?_) (loopPr_card_gt_le thr ρ δ hρ0 hδ hp0 hp1 W₀
            hstep k _ hsub)
          intro V _ hV
          refine lt_of_le_of_lt ?_ hV
          apply max_le_max le_rfl
          calc ρ ^ k * ((filterSet Cov W F).card : ℝ) ≤ ρ ^ k * (ρ * W.card) :=
                mul_le_mul_of_nonneg_left hbad (pow_nonneg hρ0 k)
            _ = ρ ^ (k + 1) * W.card := by ring
      refine (sum_le_sum hterm).trans ?_
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, sum_wt, one_mul]
      have : ∑ F ∈ W.powerset, wt p W F * (if ρ * W.card < (filterSet Cov W F).card then (1 : ℝ) else 0) =
          pr p W (fun F => ρ * W.card < (filterSet Cov W F).card) := rfl
      rw [this]
      have := hstep W hW hthr
      push_cast; linarith
    · push Not at hthr
      rw [loopPr_eq_zero hp0 hp1 (k + 1) W]
      · exact mul_nonneg (Nat.cast_nonneg _) hδ
      · intro V hV hlt
        have hle : (V.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hV
        have : thr < V.card := lt_of_le_of_lt (le_max_left _ _) hlt
        linarith

section Instance

variable {e : α → ℕ} {c : α → ℕ → ℝ} {t₁ : ℕ} {Bc : ℝ} {m : ℕ}

lemma exp_neg_three_halves_le : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 4 := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp _
  have h3 : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h4 : (4 : ℝ) ≤ Real.exp (3 / 2) := by rw [h3]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h4

/-- One filter iteration of the loop, in the form needed by `loopPr_card_gt_le`: for a pool `W ⊆ W₀` with at least
`thr` members, the filtered pool has more than `(1 - 1/(8K)) |W|` members with probability at most
`2 K |W₀|^(K+1) (1-p)^m + exp(-x)`. -/
theorem step_card_le_whp (Cov : Finset α → α → Prop)
    (hCov : ∀ F j, Covered e c t₁ F j → Cov F j)
    (hmono : Monotone e) (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc)
    (hBc : 0 ≤ Bc) (hm : 1 ≤ m) (W₀ : Finset α) (K m₃ : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ i ∈ W₀, e i < t₁) (hΛ : Bc * t₁ ≤ 2 ^ (K - 1))
    (hties : ∀ y ∈ W₀, (W₀.filter (fun x => e x = e y)).card ≤ m₃)
    (thr x : ℝ) (hthr1 : (4 * K * (2 * m + m₃ + 1) : ℝ) ≤ thr) (hthr2 : 16 * K * x ≤ thr)
    (hp0 : 0 ≤ p) (hp32 : 32 * K * p ≤ 1) (W : Finset α) (hW : W ⊆ W₀) (hWthr : thr ≤ W.card) :
    pr p W (fun F => (1 - 1 / (8 * (K : ℝ))) * (W.card : ℝ) < ((filterSet Cov W F).card : ℝ)) ≤
      2 * K * (W₀.card : ℝ) ^ (K + 1) * (1 - p) ^ m + Real.exp (-x) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hp1 : p ≤ 1 := by
    have : (1 : ℝ) ≤ 32 * K := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    nlinarith
  have hties' : ∀ y ∈ W, (W.filter (fun x => e x = e y)).card ≤ m₃ := fun y hy =>
    (card_le_card (filter_subset_filter _ hW)).trans (hties y (hW hy))
  have hM : 4 * K * (2 * m + m₃ + 1) ≤ W.card := by
    have : (4 * K * (2 * m + m₃ + 1) : ℝ) ≤ W.card := hthr1.trans hWthr
    exact_mod_cast this
  set a : ℝ := 2 * p * W.card + x with ha
  have hmain := filterSet_card_le_whp (e := e) (c := c) (t₁ := t₁) (Bc := Bc) (m := m) (p := p) Cov hCov hmono hc0
    hcB hBc hm W K m₃ hK (fun i hi => hQ i (hW hi)) hΛ hties' hM hp0 hp1 a
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  -- the event is contained in the event of `filterSet_card_le_whp`
  have hsub : pr p W (fun F => (1 - 1 / (8 * (K : ℝ))) * (W.card : ℝ) < ((filterSet Cov W F).card : ℝ)) ≤
      pr p W (fun F => (W.card : ℝ) - W.card / (4 * K) + a < (filterSet Cov W F).card) := by
    apply pr_mono hp0 hp1 W
    intro F _ hF
    refine lt_of_le_of_lt ?_ hF
    have h1 : 2 * p * W.card ≤ W.card / (16 * K) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : x ≤ W.card / (16 * K) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : (W.card : ℝ) / (4 * K) = 4 * (W.card / (16 * K)) := by field_simp; ring
    have h4 : (1 - 1 / (8 * K)) * (W.card : ℝ) = W.card - 2 * (W.card / (16 * K)) := by field_simp; ring
    rw [h3, h4, ha]; linarith
  refine hsub.trans (hmain.trans ?_)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ hW0 (by exact_mod_cast card_le_card hW) _
  · have hb : (1 + (Real.exp 1 - 1) * p) ≤ Real.exp ((Real.exp 1 - 1) * p) := by
      have := Real.add_one_le_exp ((Real.exp 1 - 1) * p); linarith
    have hb0 : 0 ≤ 1 + (Real.exp 1 - 1) * p := by
      have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      positivity
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp (-a) * (1 + (Real.exp 1 - 1) * p) ^ W.card
        ≤ Real.exp (-a) * Real.exp ((Real.exp 1 - 1) * p) ^ W.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb _) (Real.exp_pos _).le
      _ = Real.exp (-x + (Real.exp 1 - 3) * p * W.card) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ha]; ring_nf
      _ ≤ Real.exp (-x) := by
          apply Real.exp_le_exp.mpr
          have : (Real.exp 1 - 3) * p * W.card ≤ 0 := by
            apply mul_nonpos_of_nonpos_of_nonneg _ hW0
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp0
          linarith

/-- **Merge loop of fixed length (C3 of P0045).** Run the loop for `k` iterations from a pool `W₀`. The final pool
has more than `max thr ((1 - 1/(8K))^k |W₀|)` members with probability at most
`k (2 K |W₀|^(K+1) (1-p)^m + exp(-x))`. -/
theorem loop_card_le_whp (Cov : Finset α → α → Prop)
    (hCov : ∀ F j, Covered e c t₁ F j → Cov F j)
    (hmono : Monotone e) (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc)
    (hBc : 0 ≤ Bc) (hm : 1 ≤ m) (W₀ : Finset α) (K m₃ : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ i ∈ W₀, e i < t₁) (hΛ : Bc * t₁ ≤ 2 ^ (K - 1))
    (hties : ∀ y ∈ W₀, (W₀.filter (fun x => e x = e y)).card ≤ m₃)
    (thr x : ℝ) (hthr1 : (4 * K * (2 * m + m₃ + 1) : ℝ) ≤ thr) (hthr2 : 16 * K * x ≤ thr)
    (hp0 : 0 ≤ p) (hp32 : 32 * K * p ≤ 1) (k : ℕ) :
    loopPr p Cov k W₀ (fun V => max thr ((1 - 1 / (8 * (K : ℝ))) ^ k * (W₀.card : ℝ)) < (V.card : ℝ)) ≤
      k * (2 * K * (W₀.card : ℝ) ^ (K + 1) * (1 - p) ^ m + Real.exp (-x)) := by
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp1 : p ≤ 1 := by nlinarith
  have hρ0 : 0 ≤ 1 - 1 / (8 * (K : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  exact loopPr_card_gt_le thr _ _ hρ0 (by positivity) hp0 hp1 W₀
    (fun W hW hWt => step_card_le_whp Cov hCov hmono hc0 hcB hBc hm W₀ K m₃ hK hQ hΛ hties thr x hthr1 hthr2
      hp0 hp32 W hW hWt) k W₀ subset_rfl

/-- With `12 K` iterations the pool shrinks to `max thr (|W₀| / 4)`.

Regime: the failure bound `12K(2K|W₀|^(K+1)(1-p)^m + e^{-x})` is below `1` only if `p m ≳ (K+1) ln |W₀|`. With
`32 K p ≤ 1` and `thr ≥ 4K(2m + m₃ + 1)` this forces `thr ≳ 256 K³ ln |W₀|`, and the conclusion is informative only for
pools with `|W₀|` larger than `thr` (constants inherited from P0040). -/
theorem loop12_card_le_whp (Cov : Finset α → α → Prop)
    (hCov : ∀ F j, Covered e c t₁ F j → Cov F j)
    (hmono : Monotone e) (hc0 : ∀ i u, 0 ≤ c i u) (hcB : ∀ i u, c i u ≤ Bc)
    (hBc : 0 ≤ Bc) (hm : 1 ≤ m) (W₀ : Finset α) (K m₃ : ℕ) (hK : 1 ≤ K)
    (hQ : ∀ i ∈ W₀, e i < t₁) (hΛ : Bc * t₁ ≤ 2 ^ (K - 1))
    (hties : ∀ y ∈ W₀, (W₀.filter (fun x => e x = e y)).card ≤ m₃)
    (thr x : ℝ) (hthr1 : (4 * K * (2 * m + m₃ + 1) : ℝ) ≤ thr) (hthr2 : 16 * K * x ≤ thr)
    (hp0 : 0 ≤ p) (hp32 : 32 * K * p ≤ 1) :
    loopPr p Cov (12 * K) W₀ (fun V => max thr ((W₀.card : ℝ) / 4) < (V.card : ℝ)) ≤
      12 * K * (2 * K * (W₀.card : ℝ) ^ (K + 1) * (1 - p) ^ m + Real.exp (-x)) := by
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp1 : p ≤ 1 := by nlinarith
  have hρ : (1 - 1 / (8 * (K : ℝ))) ^ (12 * K) ≤ 1 / 4 := by
    have h0 : 0 ≤ 1 - 1 / (8 * (K : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    calc (1 - 1 / (8 * (K : ℝ))) ^ (12 * K) ≤ Real.exp (-(1 / (8 * K))) ^ (12 * K) :=
          pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(3 / 2 : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
      _ ≤ 1 / 4 := exp_neg_three_halves_le
  refine le_trans (loopPr_mono hp0 hp1 _ W₀ ?_) (by
    have := loop_card_le_whp Cov hCov hmono hc0 hcB hBc hm W₀ K m₃ hK hQ hΛ hties thr x hthr1 hthr2 hp0 hp32
      (12 * K)
    push_cast at this ⊢; exact this)
  intro V _ hV
  refine lt_of_le_of_lt (max_le_max le_rfl ?_) hV
  have : (0 : ℝ) ≤ W₀.card := Nat.cast_nonneg _
  calc (1 - 1 / (8 * (K : ℝ))) ^ (12 * K) * W₀.card ≤ 1 / 4 * W₀.card :=
        mul_le_mul_of_nonneg_right hρ this
    _ = W₀.card / 4 := by ring

end Instance

section Schedule

/-- Hard cap: keep the `M` smallest members of `X` in the linear order of `α`. They are the earliest-entered members
only when the user orders `α` by entry time (as `Monotone e` does in the merge part); the schedule has no entry-time
function of its own. -/
noncomputable def capTo (M : ℕ) (X : Finset α) : Finset α := X.filter (fun x => (X.filter (· < x)).card < M)

lemma capTo_subset (M : ℕ) (X : Finset α) : capTo M X ⊆ X := filter_subset _ _

lemma card_capTo_le (M : ℕ) (X : Finset α) : (capTo M X).card ≤ M := by
  have hinj : Set.InjOn (fun x => (X.filter (· < x)).card) (capTo M X : Set α) := by
    intro x hx y hy hxy
    simp only at hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hsub : X.filter (· < x) ⊂ X.filter (· < y) := by
        refine ⟨fun z hz => ?_, fun hsub => ?_⟩
        · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
        · have hxX : x ∈ X := capTo_subset M X hx
          have := hsub (mem_filter.2 ⟨hxX, h⟩)
          exact lt_irrefl x (mem_filter.1 this).2
      exact absurd hxy (ne_of_lt (card_lt_card hsub))
    · have hsub : X.filter (· < y) ⊂ X.filter (· < x) := by
        refine ⟨fun z hz => ?_, fun hsub => ?_⟩
        · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
        · have hyX : y ∈ X := capTo_subset M X hy
          have := hsub (mem_filter.2 ⟨hyX, h⟩)
          exact lt_irrefl y (mem_filter.1 this).2
      exact absurd hxy.symm (ne_of_lt (card_lt_card hsub))
  have hmaps : Set.MapsTo (fun x => (X.filter (· < x)).card) (capTo M X : Set α) (range M : Set ℕ) := by
    intro x hx
    simp only [coe_range, Set.mem_Iio]
    exact (mem_filter.1 hx).2
  simpa using card_le_card_of_injOn _ hmaps hinj

lemma capTo_of_card_le {M : ℕ} {X : Finset α} (h : X.card ≤ M) : capTo M X = X := by
  apply filter_true_of_mem
  intro x hx
  have : (X.filter (· < x)).card < X.card :=
    card_lt_card ⟨filter_subset _ _, fun hs => lt_irrefl x (mem_filter.1 (hs hx)).2⟩
  omega

/-- Stage `s` of an epoch's cascade: merges `k = 0, …, s-1` have been performed, the `k`-th one replacing level `k+1`
by `capTo M (mg k (level (k+1) ∪ level k))` and emptying level `k`. -/
noncomputable def cascade (M : ℕ) (mg : ℕ → Finset α → Finset α) (P : ℕ → Finset α) : ℕ → (ℕ → Finset α)
  | 0 => P
  | s + 1 =>
    Function.update
      (Function.update (cascade M mg P s) (s + 1)
        (capTo M (mg s (cascade M mg P s (s + 1) ∪ cascade M mg P s s)))) s ∅

/-- The input of the `k`-th merge of a cascade. -/
noncomputable def mergeInput (M : ℕ) (mg : ℕ → Finset α → Finset α) (P : ℕ → Finset α) (k : ℕ) : Finset α :=
  cascade M mg P k (k + 1) ∪ cascade M mg P k k

/-- Sub-pool levels after `τ` epochs. At epoch `τ` the entrants `ent τ` join level `0` (capped), then the cascade
performs `v τ` merges with the merge realizations `mg τ`. -/
noncomputable def levels (M : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α) :
    ℕ → (ℕ → Finset α)
  | 0 => fun _ => ∅
  | τ + 1 =>
    cascade M (mg τ) (Function.update (levels M ent v mg τ) 0 (capTo M (levels M ent v mg τ 0 ∪ ent τ))) (v τ)

/-- The start of epoch `τ`'s cascade (after the entrants joined level `0`). -/
noncomputable def epochStart (M : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α)
    (τ : ℕ) : ℕ → Finset α :=
  Function.update (levels M ent v mg τ) 0 (capTo M (levels M ent v mg τ 0 ∪ ent τ))

lemma cascade_card_le {M : ℕ} (mg : ℕ → Finset α → Finset α) {P : ℕ → Finset α} (hP : ∀ j, (P j).card ≤ M) :
    ∀ s j, (cascade M mg P s j).card ≤ M
  | 0, j => hP j
  | s + 1, j => by
    simp only [cascade]
    by_cases hj : j = s
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      by_cases hj' : j = s + 1
      · subst hj'; simp [card_capTo_le]
      · rw [Function.update_of_ne hj']; exact cascade_card_le mg hP s j

/-- **Deterministic cap.** Every level has at most `M` members at all times, on every execution path. -/
theorem levels_card_le (M : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α) :
    ∀ τ j, (levels M ent v mg τ j).card ≤ M
  | 0, j => by simp [levels]
  | τ + 1, j => by
    simp only [levels]
    apply cascade_card_le
    intro i
    by_cases hi : i = 0
    · subst hi; simp [card_capTo_le]
    · rw [Function.update_of_ne hi]; exact levels_card_le M ent v mg τ i

lemma epochStart_card_le (M : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α)
    (τ j : ℕ) : (epochStart M ent v mg τ j).card ≤ M := by
  unfold epochStart
  by_cases hj : j = 0
  · subst hj; simp [card_capTo_le]
  · rw [Function.update_of_ne hj]; exact levels_card_le M ent v mg τ j

/-- The cascade has `s` merges done, so level `k < s` ... level `0` is empty after the first merge. -/
lemma cascade_zero_empty {M : ℕ} (mg : ℕ → Finset α → Finset α) (P : ℕ → Finset α) :
    ∀ s, 1 ≤ s → cascade M mg P s 0 = ∅
  | 0, h => absurd h (by norm_num)
  | s + 1, _ => by
    simp only [cascade]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [Function.update_of_ne (Ne.symm hs), Function.update_of_ne (by omega)]
      exact cascade_zero_empty mg P s (by omega)

/-- **No truncation on good runs.** Suppose every epoch performs at least one merge (`1 ≤ v τ`), at most `E ≤ M`
experts enter per epoch, `thr ≤ M`, and every merge actually performed satisfies the factor bound
`|output| ≤ max thr (|input| / 4)` on its actual input. Then no cap ever removes an expert: the entrants' cap acts as
the identity, and every merge output already has at most `M` members. -/
theorem no_truncation (M : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α)
    (E : ℕ) (thr : ℝ) (hEM : E ≤ M) (hthr : thr ≤ M) (hent : ∀ τ, (ent τ).card ≤ E) (hv : ∀ τ, 1 ≤ v τ)
    (hgood : ∀ τ k, k < v τ →
      ((mg τ k (mergeInput M (mg τ) (epochStart M ent v mg τ) k)).card : ℝ) ≤
        max thr ((mergeInput M (mg τ) (epochStart M ent v mg τ) k).card / 4)) :
    (∀ τ, capTo M (levels M ent v mg τ 0 ∪ ent τ) = ent τ) ∧
    (∀ τ k, k < v τ → capTo M (mg τ k (mergeInput M (mg τ) (epochStart M ent v mg τ) k)) =
      mg τ k (mergeInput M (mg τ) (epochStart M ent v mg τ) k)) := by
  refine ⟨fun τ => ?_, fun τ k hk => capTo_of_card_le ?_⟩
  · have h0 : levels M ent v mg τ 0 ∪ ent τ = ent τ := by
      cases τ with
      | zero => simp [levels]
      | succ τ =>
        have : levels M ent v mg (τ + 1) 0 = ∅ := by
          simp only [levels]; exact cascade_zero_empty _ _ _ (hv τ)
        rw [this, empty_union]
    rw [h0]; exact capTo_of_card_le ((hent τ).trans hEM)
  · have hin : ((mergeInput M (mg τ) (epochStart M ent v mg τ) k).card : ℝ) ≤ 2 * M := by
      unfold mergeInput
      have h1 := cascade_card_le (mg τ) (epochStart_card_le M ent v mg τ) k (k + 1)
      have h2 := cascade_card_le (mg τ) (epochStart_card_le M ent v mg τ) k k
      have := card_union_le (cascade M (mg τ) (epochStart M ent v mg τ) k (k + 1))
        (cascade M (mg τ) (epochStart M ent v mg τ) k k)
      have : (mergeInput M (mg τ) (epochStart M ent v mg τ) k).card ≤ 2 * M := by
        unfold mergeInput; omega
      unfold mergeInput at this
      exact_mod_cast this
    have := hgood τ k hk
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have : ((mg τ k (mergeInput M (mg τ) (epochStart M ent v mg τ) k)).card : ℝ) ≤ M := by
      refine this.trans (max_le hthr ?_)
      linarith
    exact_mod_cast this

/-- A cascade with `s` merges leaves the levels above `s` unchanged. -/
lemma cascade_of_gt {M : ℕ} (mg : ℕ → Finset α → Finset α) (P : ℕ → Finset α) :
    ∀ s j, s < j → cascade M mg P s j = P j
  | 0, _, _ => rfl
  | s + 1, j, h => by
    simp only [cascade]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact cascade_of_gt mg P s j (by omega)

/-- **Depth bound.** If every epoch performs at most `L` merges (`v τ ≤ L`), every level above `L` is empty at all
times. Together with `pool_card_le`, the whole pool then has at most `(L + 1) M` members. -/
theorem levels_eq_empty_of_gt (M L : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α)
    (hv : ∀ τ, v τ ≤ L) : ∀ τ j, L < j → levels M ent v mg τ j = ∅
  | 0, _, _ => by simp [levels]
  | τ + 1, j, hj => by
    simp only [levels]
    rw [cascade_of_gt _ _ (v τ) j (by have := hv τ; omega), Function.update_of_ne (by omega)]
    exact levels_eq_empty_of_gt M L ent v mg hv τ j hj

/-- Total pool size: at most `(L + 1) M` members on levels `0, …, L`. This is the whole pool when every epoch performs
at most `L` merges (`levels_eq_empty_of_gt`); without that hypothesis, levels above `L` are not counted. -/
theorem pool_card_le (M L : ℕ) (ent : ℕ → Finset α) (v : ℕ → ℕ) (mg : ℕ → ℕ → Finset α → Finset α) (τ : ℕ) :
    ((range (L + 1)).biUnion (levels M ent v mg τ)).card ≤ (L + 1) * M := by
  refine (card_biUnion_le).trans ?_
  calc ∑ j ∈ range (L + 1), (levels M ent v mg τ j).card ≤ ∑ _j ∈ range (L + 1), M :=
        sum_le_sum fun j _ => levels_card_le M ent v mg τ j
    _ = (L + 1) * M := by simp

end Schedule

end Pool.P0053
