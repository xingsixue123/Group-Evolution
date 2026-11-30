import Pool.P0067.SubFixed
import Pool.P0121.Proof

/-!
# A subsampled base learner for P0136's Design Z (its step S3), without an anytime wrapper

* `zext`, `regret_zext`: zero-extending a loss sequence after round `m` does not change the regret over
  the first `m` rounds: `regret M (zext ℓ m) H = regret M ℓ m` for `m ≤ H`.
* `regret_prefix_le`: hence a machine with regret `≤ ρ` at horizon `H` on every sequence has regret
  `≤ ρ` at every prefix `m ≤ H` on every sequence (fixed-horizon machines need no anytime wrapper for
  P0067's hypothesis).
* `regret_Sub_family`: for a homogeneous family with `RegretBound F R`, the subsampled machine
  `Sub (F n H) γ` (P0055: plays `F n H`'s policy at every round, updates it on a `γ`-fraction of rounds)
  has regret over `T` rounds at most `(1/γ)(R n H + T e^{-x})` when `2(γT + x) ≤ H + 1`.
* `subBase_of_singleQueryRate`: with P0121's checked family (`SingleQueryRate`), there are homogeneous
  machines with polylogarithmic memory (in `n H`) whose subsampled versions have regret over `T`
  rounds at most `(1/γ)(C'(n^{1/3}H^{2/3} + n√H) log(nH)^{k'} + T e^{-x})`.
-/

open Finset

namespace Pool.P0142

open Pool.P0001 Pool.P0055 Pool.P0067

variable {n : ℕ}

/-- Zero extension of `ℓ` after round `m`. -/
def zext (ℓ : LossSeq n) (m : ℕ) : LossSeq n := fun t i => if t < m then ℓ t i else false

lemma expLoss_zext_lt (M : Machine n) (ℓ : LossSeq n) {m t : ℕ} (ht : t < m) :
    M.expLoss (zext ℓ m) t = M.expLoss ℓ t := by
  have hs : M.stateDist (zext ℓ m) t = M.stateDist ℓ t :=
    stateDist_congr M t (fun k hk => by funext i; simp [zext, show k < m by omega])
  simp only [Machine.expLoss, Machine.armDist, hs, zext, if_pos ht]

lemma expLoss_zext_ge (M : Machine n) (ℓ : LossSeq n) {m t : ℕ} (ht : m ≤ t) :
    M.expLoss (zext ℓ m) t = 0 := by
  simp [Machine.expLoss, zext, show ¬ t < m by omega]

lemma cumLoss_zext (ℓ : LossSeq n) {m H : ℕ} (hm : m ≤ H) (i : Fin n) :
    cumLoss (zext ℓ m) H i = cumLoss ℓ m i := by
  unfold cumLoss
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  have h2 : ∑ t ∈ Finset.Ico m H, (((zext ℓ m) t i).toNat : ℝ) = 0 :=
    Finset.sum_eq_zero fun t ht => by
      rw [Finset.mem_Ico] at ht; simp [zext, show ¬ t < m by omega]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun t ht => by
    rw [Finset.mem_range] at ht; simp [zext, ht]

/-- **Zero extension**: the regret over the first `m` rounds equals the regret of the zero-extended
sequence over `H ≥ m` rounds. -/
theorem regret_zext (M : Machine n) (ℓ : LossSeq n) {m H : ℕ} (hm : m ≤ H) :
    regret M (zext ℓ m) H = regret M ℓ m := by
  unfold regret
  have hb : bestLoss (zext ℓ m) H = bestLoss ℓ m := by
    unfold bestLoss; simp_rw [cumLoss_zext ℓ hm]
  rw [hb, ← Finset.sum_range_add_sum_Ico _ hm]
  have h2 : ∑ t ∈ Finset.Ico m H, M.expLoss (zext ℓ m) t = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [Finset.mem_Ico] at ht; exact expLoss_zext_ge M ℓ ht.1
  rw [h2, add_zero, Finset.sum_congr rfl fun t ht => expLoss_zext_lt M ℓ (Finset.mem_range.1 ht)]

/-- **Prefix regret of a fixed-horizon machine.** -/
theorem regret_prefix_le (M : Machine n) {H : ℕ} {ρ : ℝ} (hR : ∀ ℓ' : LossSeq n, regret M ℓ' H ≤ ρ)
    (ℓ : LossSeq n) {m : ℕ} (hm : m ≤ H) : regret M ℓ m ≤ ρ := by
  rw [← regret_zext M ℓ hm]; exact hR _

/-- **Subsampled member of a homogeneous family.** -/
theorem regret_Sub_family (F : Family) (hF : ∀ n T hn, (F n T hn).IsHomogeneous) {R : ℕ → ℕ → ℝ}
    (hR : RegretBound F R) {n H : ℕ} (hn : 1 ≤ n) (hnH : n ≤ H) (hR0 : 0 ≤ R n H)
    {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1) (ℓ : LossSeq n) (T : ℕ) {x : ℝ}
    (hx : 2 * (γ * T + x) ≤ H + 1) :
    regret (Sub (F n H hn) γ hγ.le h1) ℓ T ≤ (1 / γ) * (R n H + T * Real.exp (-x)) := by
  haveI : NeZero n := ⟨by omega⟩
  have h := regret_Sub_le_fixed (F n H hn) (hF n H hn) hγ h1 ℓ T H (R n H) hR0
    (fun ℓ' m _ hmH => regret_prefix_le (F n H hn) (fun ℓ'' => hR n H hn hnH ℓ'') ℓ' hmH)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ht := tail_le_exp hγ.le T H hx
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  nlinarith

/-- **Design Z's base learner from P0121's checked rate.** There are homogeneous single-query machines
`F n H` with `memBits ≤ C log(nH)^k`, and constants `C', k'`, such that for all `1 ≤ n ≤ H`,
`γ ∈ (0,1]`, `T`, `x` with `2(γT + x) ≤ H + 1` and every loss sequence, the subsampled machine
`Sub (F n H) γ` is homogeneous (its kernels ignore the round, as P0055's `Sub_isHomogeneous`), has the same
states (so the same memory), and has regret over `T` rounds at most
`(1/γ)(C'(n^{1/3}H^{2/3} + n√H) log(nH)^{k'} + T e^{-x})`. -/
theorem subBase_of_singleQueryRate :
    ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧ (∃ (C : ℝ) (k : ℕ), MemoryBound F C k) ∧
      ∃ (C' : ℝ) (k' : ℕ), ∀ (n H : ℕ) (hn : 1 ≤ n), n ≤ H → ∀ {γ : ℝ} (hγ : 0 < γ) (h1 : γ ≤ 1)
        (T : ℕ) {x : ℝ}, 2 * (γ * T + x) ≤ H + 1 → ∀ ℓ : LossSeq n,
          (Sub (F n H hn) γ hγ.le h1).IsHomogeneous ∧
          (Sub (F n H hn) γ hγ.le h1).memBits = (F n H hn).memBits ∧
          regret (Sub (F n H hn) γ hγ.le h1) ℓ T ≤
            (1 / γ) * (C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (H : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt H) *
              Real.log (n * H) ^ k' + T * Real.exp (-x)) := by
  obtain ⟨F, hF, hM, C', k', hR⟩ := Pool.P0121.TClaim.singleQueryRate
  refine ⟨F, hF, hM, C', k', fun n H hn hnH γ hγ h1 T x hx ℓ =>
    ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, ?_⟩⟩
  have hR0 : 0 ≤ C' * ((n : ℝ) ^ ((1 : ℝ) / 3) * (H : ℝ) ^ ((2 : ℝ) / 3) + n * Real.sqrt H) *
      Real.log (n * H) ^ k' := by
    -- the bound is at least a regret, which is at least `- bestLoss + 0`; use the zero sequence
    have h0 := hR n H hn hnH (fun _ _ => false)
    have hreg : regret (F n H hn) (fun _ _ => false) H = 0 := by
      unfold regret
      have hb : bestLoss (fun _ _ => false : LossSeq n) H = 0 := by
        haveI : NeZero n := ⟨by omega⟩
        obtain ⟨i, hi⟩ := exists_bestLoss_eq (fun _ _ => false : LossSeq n) H
        rw [hi]; simp [cumLoss]
      rw [hb]; simp [Machine.expLoss]
    linarith
  exact regret_Sub_family F hF hR hn hnH hR0 hγ h1 ℓ T hx

end Pool.P0142
