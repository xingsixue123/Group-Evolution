import Pool.P0001.Targets

/-!
# Two reductions for lower bounds in the model of P0001

* **Averaging (Yao).** `exists_regret_ge_of_average`: if the regret of a machine, averaged over a
  finitely supported law of loss sequences, is at least `R`, then some loss sequence of positive
  weight gives regret at least `R`.
* **More arms are harder.** A machine `M` on `n ≥ n₀` arms is simulated by a machine
  `restrictMachine h0 M` on `n₀` arms with the *same state type*: it pulls `restrictArm a`
  (arm `a` if `a < n₀`, arm `0` otherwise) and, to update its state, resamples the arm `a` of `M`
  from its conditional law given `restrictArm a` (`cond`) and feeds `M` the bit `1` whenever `a`
  is a padding arm. Against the loss sequence `padLoss ℓ₀` (arms `≥ n₀` always have loss `1`) the
  state law of `M` equals that of the simulation (`restrictMachine_stateDist`), the simulation
  pays at most what `M` pays in every round (`restrictMachine_expLoss_le`), and the best arm has
  the same loss (`bestLoss_padLoss`). Hence `regret_restrictMachine_le`, and
  `lowerBound_mono_arms`: a lower bound for all machines on `n₀` arms within a memory budget
  holds for all machines on `n ≥ n₀` arms within the same budget.
  `polylogPenaltyAt_of_fewer_arms` applies this to the target `PolylogPenaltyAt` of P0001: it
  suffices to prove the penalty for machines on some `n₀ ≤ ⌊T^α⌋` arms, with the regret threshold
  and memory budget still written in terms of `n = ⌊T^α⌋`. The hypothesis cannot hold with `n₀`
  polylogarithmic in `T`: then finite-precision EXP3 on `n₀` arms fits in `O(n₀ log T)` bits,
  inside the budget for a large enough `k`, and has regret about `√(n₀ T log n₀)`, far below
  `T^δ √(⌊T^α⌋ T)`. So `n₀` must be superpolylogarithmic; this argument gives no polynomial lower
  bound on `n₀`. With `n₀ = ⌊T^α⌋` the hypothesis is just `PolylogPenaltyAt α` itself.
-/

open scoped ENNReal

namespace Pool.P0010

open Pool.P0001
open scoped Pool.P0001

variable {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]

open Classical in
/-- Conditional law of `a ~ p` given `r a = b` (junk value `p` if `b` has probability zero). -/
noncomputable def cond (p : PMF α) (r : α → β) (b : β) : PMF α :=
  if h : ∃ a ∈ {a | r a = b}, a ∈ p.support then p.filter {a | r a = b} h else p

lemma map_apply_fin (p : PMF α) (r : α → β) (b : β) :
    p.map r b = ∑ a, if r a = b then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : r a = b
  · simp [h]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma mass_mul_cond (p : PMF α) (r : α → β) (b : β) (a : α) :
    p.map r b * cond p r b a = if r a = b then p a else 0 := by
  by_cases h : ∃ a ∈ {a | r a = b}, a ∈ p.support
  · have hsum : ∑' a', ({a | r a = b} : Set α).indicator p a' = p.map r b := by
      rw [map_apply_fin, tsum_fintype]
      exact Finset.sum_congr rfl fun a' _ => by simp [Set.indicator_apply]
    have hpos : p.map r b ≠ 0 := by
      obtain ⟨a0, ha0, ha0s⟩ := h
      rw [map_apply_fin]
      intro h0
      rw [Finset.sum_eq_zero_iff] at h0
      have := h0 a0 (Finset.mem_univ _)
      simp only [Set.mem_setOf_eq] at ha0
      rw [if_pos ha0] at this
      exact (PMF.mem_support_iff _ _).1 ha0s this
    have hfin : p.map r b ≠ ∞ := PMF.apply_ne_top _ _
    rw [cond, dif_pos h, PMF.filter_apply, hsum]
    by_cases hra : r a = b
    · rw [if_pos hra, Set.indicator_of_mem (by simpa using hra)]
      rw [mul_comm (p a), ← mul_assoc, ENNReal.mul_inv_cancel hpos hfin, one_mul]
    · rw [if_neg hra, Set.indicator_of_notMem (by simpa using hra)]; simp
  · push_neg at h
    have h0 : p.map r b = 0 := by
      rw [map_apply_fin, Finset.sum_eq_zero_iff]
      intro a' _
      by_cases hra : r a' = b
      · rw [if_pos hra]; exact (PMF.apply_eq_zero_iff _ _).2 (h a' hra)
      · rw [if_neg hra]
    rw [h0, zero_mul]
    by_cases hra : r a = b
    · rw [if_pos hra]; exact ((PMF.apply_eq_zero_iff _ _).2 (h a hra)).symm
    · rw [if_neg hra]

/-- Disintegration: drawing `b = r a` and then `a` from its conditional law is drawing `a`. -/
lemma bind_map_cond (p : PMF α) (r : α → β) (f : β → α → PMF γ) (g : α → PMF γ)
    (hf : ∀ a, f (r a) a = g a) :
    (p.map r).bind (fun b => (cond p r b).bind (f b)) = p.bind g := by
  ext c
  simp only [PMF.bind_apply, tsum_fintype]
  calc ∑ b, p.map r b * ∑ a, cond p r b a * f b a c
      = ∑ b, ∑ a, (p.map r b * cond p r b a) * f b a c := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b, ∑ a, (if r a = b then p a * g a c else 0) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [mass_mul_cond]
        by_cases hra : r a = b
        · rw [if_pos hra, if_pos hra, ← hra, hf]
        · rw [if_neg hra, if_neg hra, zero_mul]
    _ = ∑ a, p a * g a c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by simp
    _ = _ := rfl


variable {n n₀ : ℕ}

/-- Arms `≥ n₀` are sent to arm `0`. -/
def restrictArm (h0 : 0 < n₀) (i : Fin n) : Fin n₀ :=
  if hi : i.val < n₀ then ⟨i, hi⟩ else ⟨0, h0⟩

/-- Pad a loss sequence on `n₀` arms with arms of constant loss `1`. -/
def padLoss (ℓ₀ : LossSeq n₀) : LossSeq n :=
  fun t i => if hi : i.val < n₀ then ℓ₀ t ⟨i, hi⟩ else true

/-- The `n₀`-arm machine simulating `M` against padded losses. -/
noncomputable def restrictMachine (h0 : 0 < n₀) (M : Machine n) : Machine n₀ where
  State := M.State
  init := M.init
  act t s := (M.act t s).map (restrictArm h0)
  next t s a' b := (cond (M.act t s) (restrictArm h0) a').bind
    fun a => M.next t s a (if a.val < n₀ then b else true)

lemma restrictMachine_stateDist (h0 : 0 < n₀) (M : Machine n) (ℓ₀ : LossSeq n₀) (t : ℕ) :
    (restrictMachine h0 M).stateDist ℓ₀ t = M.stateDist (padLoss ℓ₀) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Machine.stateDist]
    rw [ih]
    congr 1
    funext s
    refine bind_map_cond (M.act t s) (restrictArm h0)
      (fun a' a => M.next t s a (if a.val < n₀ then ℓ₀ t a' else true))
      (fun a => M.next t s a (padLoss ℓ₀ t a)) ?_
    intro a
    by_cases ha : a.val < n₀
    · simp [restrictArm, padLoss, ha]
    · simp [padLoss, ha]



lemma restrictMachine_armDist (h0 : 0 < n₀) (M : Machine n) (ℓ₀ : LossSeq n₀) (t : ℕ) :
    (restrictMachine h0 M).armDist ℓ₀ t = (M.armDist (padLoss ℓ₀) t).map (restrictArm h0) := by
  rw [Machine.armDist, restrictMachine_stateDist, Machine.armDist, PMF.map_bind]
  rfl

lemma restrictMachine_expLoss_le (h0 : 0 < n₀) (M : Machine n) (ℓ₀ : LossSeq n₀) (t : ℕ) :
    (restrictMachine h0 M).expLoss ℓ₀ t ≤ M.expLoss (padLoss ℓ₀) t := by
  set q := M.armDist (padLoss ℓ₀) t
  have hmap : ∀ a', ((restrictMachine h0 M).armDist ℓ₀ t a').toReal =
      ∑ a, if restrictArm h0 a = a' then (q a).toReal else 0 := by
    intro a'
    rw [restrictMachine_armDist, map_apply_fin, ENNReal.toReal_sum (fun a _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : restrictArm h0 a = a'
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, ENNReal.toReal_zero]
  calc (restrictMachine h0 M).expLoss ℓ₀ t
      = ∑ a', (∑ a, if restrictArm h0 a = a' then (q a).toReal else 0) * ((ℓ₀ t a').toNat : ℝ) := by
        simp only [Machine.expLoss, hmap]
    _ = ∑ a, (q a).toReal * ((ℓ₀ t (restrictArm h0 a)).toNat : ℝ) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (restrictArm h0 a)]
        · simp
        · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ ≤ ∑ a, (q a).toReal * ((padLoss ℓ₀ t a).toNat : ℝ) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases ha : a.val < n₀
        · simp [restrictArm, padLoss, ha]
        · simp only [padLoss, ha, dif_neg, not_false_eq_true]
          cases ℓ₀ t (restrictArm h0 a) <;> simp
    _ = M.expLoss (padLoss ℓ₀) t := rfl

lemma bestLoss_padLoss (h0 : 0 < n₀) (hle : n₀ ≤ n) (ℓ₀ : LossSeq n₀) (T : ℕ) :
    bestLoss (padLoss (n := n) ℓ₀) T = bestLoss ℓ₀ T := by
  haveI : Nonempty (Fin n₀) := ⟨⟨0, h0⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcum : ∀ i : Fin n₀, cumLoss (padLoss (n := n) ℓ₀) T ⟨i, by omega⟩ = cumLoss ℓ₀ T i := by
    intro i
    simp only [cumLoss, padLoss, i.isLt, dif_pos]
  apply le_antisymm
  · refine le_ciInf fun i => ?_
    rw [← hcum i]; exact bestLoss_le_cumLoss _ T _
  · refine le_ciInf fun i => ?_
    by_cases hi : i.val < n₀
    · have := hcum ⟨i, hi⟩
      simp only at this
      rw [this]; exact bestLoss_le_cumLoss _ T _
    · have hT : cumLoss (padLoss (n := n) ℓ₀) T i = T := by
        simp [cumLoss, padLoss, hi]
      rw [hT]
      refine (bestLoss_le_cumLoss ℓ₀ T ⟨0, h0⟩).trans ?_
      calc cumLoss ℓ₀ T ⟨0, h0⟩ ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => by cases ℓ₀ t ⟨0, h0⟩ <;> simp
        _ = T := by simp

theorem regret_restrictMachine_le (h0 : 0 < n₀) (hle : n₀ ≤ n) (M : Machine n)
    (ℓ₀ : LossSeq n₀) (T : ℕ) :
    regret (restrictMachine h0 M) ℓ₀ T ≤ regret M (padLoss ℓ₀) T := by
  rw [regret, regret, bestLoss_padLoss h0 hle]
  have := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => restrictMachine_expLoss_le h0 M ℓ₀ t
  linarith

lemma memBits_restrictMachine (h0 : 0 < n₀) (M : Machine n) :
    (restrictMachine h0 M).memBits = M.memBits := rfl

lemma restrictMachine_isHomogeneous (h0 : 0 < n₀) (M : Machine n) (hM : M.IsHomogeneous) :
    (restrictMachine h0 M).IsHomogeneous := by
  refine ⟨fun t s => ?_, fun t s a b => ?_⟩
  · show (M.act t s).map _ = (M.act 0 s).map _
    rw [hM.1 t s]
  · show (cond (M.act t s) _ a).bind _ = (cond (M.act 0 s) _ a).bind _
    simp only [hM.1 t s, hM.2 t s]

/-- Lower bounds transfer to more arms. -/
theorem lowerBound_mono_arms (h0 : 0 < n₀) (hle : n₀ ≤ n) (B R : ℝ) (T : ℕ)
    (H : ∀ M : Machine n₀, M.memBits ≤ B → ∃ ℓ : LossSeq n₀, R ≤ regret M ℓ T) :
    ∀ M : Machine n, M.memBits ≤ B → ∃ ℓ : LossSeq n, R ≤ regret M ℓ T := by
  intro M hM
  obtain ⟨ℓ₀, hℓ₀⟩ := H (restrictMachine h0 M) (by rw [memBits_restrictMachine]; exact hM)
  exact ⟨padLoss ℓ₀, hℓ₀.trans (regret_restrictMachine_le h0 hle M ℓ₀ T)⟩


/-- Averaging (Yao): if the regret averaged over a finitely supported law of loss sequences is
at least `R`, some loss sequence in the support has regret at least `R`. -/
theorem exists_regret_ge_of_average {n : ℕ} {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ℓ : ι → LossSeq n) (M : Machine n) (T : ℕ)
    (R : ℝ) (h : R ≤ ∑ i, w i * regret M (ℓ i) T) :
    ∃ i, 0 < w i ∧ R ≤ regret M (ℓ i) T := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ i, w i * regret M (ℓ i) T < ∑ i, w i * R := by
    have hle : ∀ i ∈ Finset.univ, w i * regret M (ℓ i) T ≤ w i * R := by
      intro i _
      rcases (hw0 i).lt_or_eq with hpos | hzero
      · exact mul_le_mul_of_nonneg_left (hcon i hpos).le (hw0 i)
      · rw [← hzero]; simp
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra hno; push_neg at hno
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => hno i
      linarith
    exact Finset.sum_lt_sum hle ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon j hj) hj⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hlt
  linarith

/-- To prove `PolylogPenaltyAt α` it suffices to prove the penalty against machines on some
`n₀ ≤ ⌊T^α⌋` arms (the memory budget and the regret threshold are still those of `n = ⌊T^α⌋`). -/
theorem polylogPenaltyAt_of_fewer_arms {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (H : ∀ (C : ℝ) (k : ℕ), ∃ δ : ℝ, 0 < δ ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∃ n₀ : ℕ, 0 < n₀ ∧ n₀ ≤ ⌊(T : ℝ) ^ α⌋₊ ∧
        ∀ M : Machine n₀, M.memBits ≤ C * Real.log (⌊(T : ℝ) ^ α⌋₊ * T) ^ k →
          ∃ ℓ : LossSeq n₀, (T : ℝ) ^ δ * Real.sqrt (⌊(T : ℝ) ^ α⌋₊ * T) ≤ regret M ℓ T) :
    PolylogPenaltyAt α := by
  refine ⟨hα0, hα1, fun C k => ?_⟩
  obtain ⟨δ, hδ, T₀, hT₀⟩ := H C k
  refine ⟨δ, hδ, T₀, fun T hT => ?_⟩
  obtain ⟨n₀, h0, hle, hM⟩ := hT₀ T hT
  exact lowerBound_mono_arms h0 hle _ _ T hM

end Pool.P0010
