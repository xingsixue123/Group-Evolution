import Pool.P0124.Main
import Pool.P0110.Exp3IX

/-!
# EXP3-IX (P0110) satisfies `WhpRegret`, and subsampled EXP3-IX

* `exp3ix_whpRegret`: P0110's machine satisfies `WhpRegret … H i B (2δ)` with the horizon-`H` threshold
  `B = log n/η + (γ+η/2)(nH + log(1/δ)/(2γ)) + H(1+γ)ε + log(1/δ)/(2γ)` (its internal loss counter and the
  `withLoss` counter agree on reachable states).
* `sub_exp3ix_whp`: with `whp_Sub_tuned`, `Sub (EXP3-IX) γ'` satisfies `WhpRegret` up to `T` with
  `B/γ' + 4√(T log(1/δ)/γ')` and failure `2δ + 3δ`.
-/

open Pool.P0001 Pool.P0012 Pool.P0023 Pool.P0055 Finset Real Pool.P0114
open scoped ENNReal

namespace Pool.P0124

variable {n : ℕ}

lemma probGe_congr_support (M : Machine n) (ℓ : LossSeq n) (t : ℕ) {f g : M.State → ℝ} (c : ℝ)
    (h : ∀ s, M.stateDist ℓ t s ≠ 0 → f s = g s) : probGe M ℓ t f c = probGe M ℓ t g c := by
  unfold probGe
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : M.stateDist ℓ t s = 0
  · simp [hs]
  · rw [h s hs]

lemma cumLoss_le_horizon (ℓ : LossSeq n) (m : ℕ) (i : Fin n) : cumLoss ℓ m i ≤ m := by
  unfold cumLoss
  calc ∑ t ∈ range m, ((ℓ t i).toNat : ℝ) ≤ ∑ _t ∈ range m, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => by cases ℓ t i <;> simp
    _ = m := by simp

/-- The first component of `withLoss M R` is `M`'s state. -/
lemma withLoss_stateDist_fst (M : Machine n) (R : ℕ) (ℓ : LossSeq n) (t : ℕ) :
    ((withLoss M R).stateDist ℓ t).map Prod.fst = M.stateDist ℓ t := by
  refine stateDist_map_lump (withLoss M R) M Prod.fst ?_ (fun _ _ => rfl) ?_ ℓ t
  · change (M.init.map fun s => (s, (0 : Fin (R + 1)))).map Prod.fst = M.init
    rw [PMF.map_comp]; exact PMF.map_id _
  · intro t' p a b
    change ((M.next t' p.1 a b).map fun s' => (s', bump R p.2 b)).map Prod.fst = M.next t' p.1 a b
    rw [PMF.map_comp]; exact PMF.map_id _

section Bridge

variable [NeZero n] {η γ ε : ℝ} {K R0 R' : ℕ}

/-- The two loss counters agree on reachable states (no saturation before `min R0 R'`). -/
lemma counters_agree (ℓ : LossSeq n) :
    ∀ t (p : (withLoss (Pool.P0110.machine n η γ ε K R0) R').State),
      (withLoss (Pool.P0110.machine n η γ ε K R0) R').stateDist ℓ t p ≠ 0 →
      t ≤ R0 → t ≤ R' → p.2.val = p.1.2.val ∧ p.2.val ≤ t := by
  refine Pool.P0018.stateDist_support_of_invariant _ ℓ
    (fun t (p : (withLoss (Pool.P0110.machine n η γ ε K R0) R').State) =>
      t ≤ R0 → t ≤ R' → p.2.val = p.1.2.val ∧ p.2.val ≤ t) ?_ ?_
  · intro p hp _ _
    change ((PMF.pure ((fun _ => 0, 0) : Pool.P0110.St n K R0)).map fun s => (s, (0 : Fin (R' + 1)))) p ≠ 0 at hp
    rw [PMF.pure_map, ← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    simp
  · intro t p hI a _ p' hp' h0 h1
    obtain ⟨he, hle⟩ := hI (by omega) (by omega)
    change ((PMF.pure (Pool.P0110.step η γ ε p.1 a (ℓ t a))).map fun s' => (s', bump R' p.2 (ℓ t a))) p' ≠ 0 at hp'
    rw [PMF.pure_map, ← PMF.mem_support_iff, PMF.support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    simp only [Pool.P0110.step, Pool.P0110.capAdd, bump]
    cases ℓ t a
    · simp [he, hle]; omega
    · simp only [ite_true, Bool.toNat_true]
      refine ⟨by rw [he] at hle ⊢; omega, by omega⟩

/-- **EXP3-IX satisfies `WhpRegret`.** -/
theorem exp3ix_whpRegret (hη : 0 < η) (hγ : 0 < γ) (hε : 0 < ε) {H : ℕ} (hK : H * Pool.P0110.Mb γ ε ≤ K)
    (hR0 : H ≤ R0) (hR' : H ≤ R') (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    WhpRegret (Pool.P0110.machine n η γ ε K R0) R' H i
      (log n / η + (γ + η / 2) * (n * H + log (1 / δ) / (2 * γ)) + H * ((1 + γ) * ε) + log (1 / δ) / (2 * γ))
      (2 * δ) := by
  refine ⟨hR', fun ℓ m hm => ?_⟩
  set M := Pool.P0110.machine n η γ ε K R0
  have hfst := withLoss_stateDist_fst M R' ℓ m
  rw [probGe_congr_support (withLoss M R') ℓ m (g := fun p => ((p.1.2 : ℕ) : ℝ) - cumLoss ℓ m i) _
    (fun p hp => by rw [(counters_agree ℓ m p hp (by omega) (by omega)).1]),
    ← probGe_lump (withLoss M R') M Prod.fst ℓ m hfst (fun s => ((s.2 : ℕ) : ℝ) - cumLoss ℓ m i)]
  have hKm : m * Pool.P0110.Mb γ ε ≤ K := le_trans (Nat.mul_le_mul_right _ hm) hK
  refine le_trans (probGe_anti' ℓ M m _ ?_) (Pool.P0110.regret_whp hη hγ hε hKm (by omega) ℓ i hδ)
  have hsum : ∑ j, cumLoss ℓ m j ≤ n * H := by
    calc ∑ j, cumLoss ℓ m j ≤ ∑ _j : Fin n, (H : ℝ) :=
          Finset.sum_le_sum fun j _ => (cumLoss_le_horizon ℓ m j).trans (by exact_mod_cast hm)
      _ = n * H := by simp
  have hm' : (m : ℝ) ≤ H := by exact_mod_cast hm
  have hc : 0 ≤ γ + η / 2 := by positivity
  have h2 : (m : ℝ) * ((1 + γ) * ε) ≤ H * ((1 + γ) * ε) := mul_le_mul_of_nonneg_right hm' (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_right hsum (log (1 / δ) / (2 * γ))) hc
  linarith

lemma machine_isHomogeneous : (Pool.P0110.machine n η γ ε K R0).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **Subsampled EXP3-IX, with high probability.** -/
theorem sub_exp3ix_whp (hη : 0 < η) (hγ : 0 < γ) (hε : 0 < ε) {γ' : ℝ} (hγ' : 0 < γ') (hγ'1 : γ' ≤ 1)
    {T H : ℕ} (hK : H * Pool.P0110.Mb γ ε ≤ K) (hR0 : H ≤ R0) (hR' : H ≤ R') (hTR : T ≤ R') (i : Fin n)
    {δ : ℝ} (hδ : 0 < δ) (hL0 : 0 < log (1 / δ)) (hLT : log (1 / δ) ≤ γ' * T)
    (hH : 2 * γ' * T + log (1 / δ) ≤ H) :
    WhpRegret (Sub (Pool.P0110.machine n η γ ε K R0) γ' hγ'.le hγ'1) R' T i
      ((log n / η + (γ + η / 2) * (n * H + log (1 / δ) / (2 * γ)) + H * ((1 + γ) * ε) +
          log (1 / δ) / (2 * γ)) / γ' + 4 * √(T * log (1 / δ) / γ'))
      (2 * δ + 3 * δ) :=
  whp_Sub_tuned _ hγ'.le hγ'1 i machine_isHomogeneous hγ' hTR
    (exp3ix_whpRegret hη hγ hε hK hR0 hR' i hδ) hδ hL0 hLT hH

end Bridge

end Pool.P0124
