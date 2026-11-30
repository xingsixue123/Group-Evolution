import Pool.P0015.Reduction

/-!
# Averaging over random oblivious virtual vectors (generic version of P0015's `mix_*`)

For any family `V : ℕ → Fin B → (Fin n → Bool)` of virtual loss vectors (day `b`, uniform offset `u`),
`avgV` is the law of a `K`-query machine `A` whose day-`b` losses are `V b u` with a fresh uniform `u`.
For every fixed offset sequence `w`, `ℓV V w` is an oblivious loss sequence for `A`.
* `mixV_state`, `mixV_loss`, `mixV_cum`: `avgV` is the average over `w` of `A`'s laws on `ℓV V w`.
* `avg_regret_le`: if `A` has regret at most `R` on every loss sequence, then its averaged loss minus the mean
  loss of any fixed arm is at most `R`.
-/

open scoped ENNReal

namespace Pool.P0027

open Pool.P0001 Pool.P0015

variable {n K B : ℕ} (hB0 : 0 < B) (A : QMachine n K)

/-! ### Generic averaging over random virtual vectors -/

section Generic

variable (V : ℕ → Fin B → Fin n → Bool)

/-- The law of `A`'s state when day `b`'s loss vector is `V b u` with a fresh uniform `u`. -/
noncomputable def avgV : ℕ → PMF A.State
  | 0 => A.init
  | b + 1 => (avgV b).bind fun s => (A.act b s).bind fun a =>
      (unif B hB0).bind fun u => A.next b s a (qobs a (V b u))

/-- The oblivious loss sequence of `A` for the offsets `w`. -/
def ℓV {T' : ℕ} (w : Fin T' → Fin B) : LossSeq n :=
  fun t i => if h : t < T' then V t (w ⟨t, h⟩) i else false

lemma ℓV_of_lt {T' : ℕ} (w : Fin T' → Fin B) (t : ℕ) (h : t < T') :
    ℓV V w t = V t (w ⟨t, h⟩) := by
  funext i; simp [ℓV, h]

lemma ℓV_update {T' : ℕ} (w : Fin T' → Fin B) (b : ℕ) (hb : b < T') (x : Fin B) :
    ∀ t < b, ℓV V (Function.update w ⟨b, hb⟩ x) t = ℓV V w t := by
  intro t ht
  funext i
  have htT : t < T' := by omega
  have hne : (⟨t, htT⟩ : Fin T') ≠ ⟨b, hb⟩ := by intro h; simp at h; omega
  simp [ℓV, htT, Function.update_of_ne hne]

lemma avgV_step (T' b : ℕ) (hb : b < T') (h : A.State → QAct n K → Fin B → ℝ) :
    avgW B T' (fun w => E (A.stateDist (ℓV V w) b) (fun s => E (A.act b s) (fun a =>
      E (unif B hB0) (fun u => h s a u)))) =
    avgW B T' (fun w => E (A.stateDist (ℓV V w) b) (fun s => E (A.act b s) (fun a =>
      h s a (w ⟨b, hb⟩)))) := by
  let Φ : (Fin T' → Fin B) → Fin B → ℝ := fun w u =>
    E (A.stateDist (ℓV V w) b) (fun s => E (A.act b s) (fun a => h s a u))
  have hΦ : ∀ w x y, Φ (Function.update w ⟨b, hb⟩ x) y = Φ w y := by
    intro w x y
    simp only [Φ]
    rw [QMachine.stateDist_congr A b (ℓV_update V w b hb x)]
  have h1 := avgW_indep hB0 ⟨b, hb⟩ Φ hΦ
  simp only [Φ] at h1
  rw [h1]
  congr 1; funext w
  rw [← E_comm]
  refine congrArg _ (funext fun s => ?_)
  rw [← E_comm]

lemma mixV_state (T' : ℕ) :
    ∀ b ≤ T', ∀ g : A.State → ℝ,
      E (avgV hB0 A V b) g = avgW B T' (fun w => E (A.stateDist (ℓV V w) b) g) := by
  intro b
  induction b with
  | zero =>
    intro _ g
    simp only [avgV, QMachine.stateDist]
    exact (avgW_const hB0 _).symm
  | succ b ih =>
    intro hb g
    have hbT : b < T' := by omega
    simp only [avgV, E_bind]
    rw [ih (by omega), avgV_step hB0 A V T' b hbT]
    congr 1; funext w
    simp only [QMachine.stateDist, E_bind, ℓV_of_lt V w b hbT]

lemma mixV_loss (T' b : ℕ) (hb : b < T') :
    E (avgV hB0 A V b) (fun s => E (A.act b s) (fun a =>
      E (unif B hB0) (fun u => φ (V b u a.1)))) =
      avgW B T' (fun w => A.expLoss (ℓV V w) b) := by
  rw [mixV_state hB0 A V T' b hb.le, avgV_step hB0 A V T' b hb]
  congr 1; funext w
  simp only [QMachine.expLoss_eq, ℓV_of_lt V w b hb]

lemma mixV_cum (T' b : ℕ) (hb : b < T') (j : Fin n) :
    E (unif B hB0) (fun u => φ (V b u j)) = avgW B T' (fun w => φ (ℓV V w b j)) := by
  have := avgW_indep hB0 (⟨b, hb⟩ : Fin T') (fun _ u => φ (V b u j)) (fun _ _ _ => rfl)
  rw [avgW_const hB0] at this
  rw [← this]
  congr 1; funext w
  simp [ℓV_of_lt V w b hb]

/-- **Generic averaging bound.** If `A` has regret at most `R` over `T'` days on every loss
sequence, then its loss under the random virtual vectors `V b u` (fresh uniform `u` every day),
minus the mean comparator loss of any arm `j`, is at most `R`. -/
theorem avg_regret_le [NeZero n] (T' : ℕ) (R : ℝ) (hR : ∀ ℓ', A.regret ℓ' T' ≤ R) (j : Fin n) :
    ∑ b ∈ Finset.range T', E (avgV hB0 A V b) (fun s => E (A.act b s) (fun a =>
      E (unif B hB0) (fun u => φ (V b u a.1)))) ≤
      R + ∑ b ∈ Finset.range T', E (unif B hB0) (fun u => φ (V b u j)) := by
  have hw : ∀ w : Fin T' → Fin B, ∑ q ∈ Finset.range T', A.expLoss (ℓV V w) q ≤
      R + cumLoss (ℓV V w) T' j := by
    intro w
    have h1 := hR (ℓV V w)
    have h2 := bestLoss_le_cumLoss (ℓV V w) T' j
    rw [QMachine.regret] at h1
    linarith
  calc ∑ b ∈ Finset.range T', E (avgV hB0 A V b) (fun s => E (A.act b s) (fun a =>
        E (unif B hB0) (fun u => φ (V b u a.1))))
      = avgW B T' (fun w => ∑ q ∈ Finset.range T', A.expLoss (ℓV V w) q) := by
        rw [avgW_sum]
        exact Finset.sum_congr rfl fun b hb => mixV_loss hB0 A V T' b (Finset.mem_range.1 hb)
    _ ≤ avgW B T' (fun w => R + cumLoss (ℓV V w) T' j) := avgW_mono hw
    _ = R + ∑ b ∈ Finset.range T', E (unif B hB0) (fun u => φ (V b u j)) := by
        rw [avgW_add, avgW_const hB0]
        congr 1
        simp only [cumLoss]
        rw [avgW_sum]
        exact Finset.sum_congr rfl fun b hb => (mixV_cum hB0 V T' b (Finset.mem_range.1 hb) j).symm

end Generic

end Pool.P0027
