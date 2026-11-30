import Pool.P0294.Statement

/-!
# audit3: finite precision is free for P0001's model (generic rounding theorem)

P0001's `Machine` has real-valued (`PMF`) transition laws. The expert's model requires finite precision and fresh
fair coins. This file proves, for P0001's model and independently of the pool's construction:

* `Dyadic M b`: every law of `M` (initial law, every action law, every next-state law) is EXACTLY the image of
  `b` fresh fair coins (`coins b`, uniform on `Fin b → Bool`) under a deterministic map; so every transition
  probability is a multiple of `2^{-b}`.
* `StrictMinimax`: P0001's `MinimaxPolylogAchievable` with, in addition, a polylog bound `b ≤ Cb·log(nT)^kb` on the
  number of fair coins drawn per law.
* `strict_of_minimax : MinimaxPolylogAchievable → StrictMinimax`: any family meeting P0001's target can be rounded
  to dyadic laws with `O(log(nT) + memBits)` coins per draw, the SAME state set (so the same memory), the same
  homogeneity, and regret larger by at most `1`.

The rounding: the law `p` on a finite set `X` is replaced by `cnt x / 2^b` with `cnt x = ⌊2^b p x⌋` off one point
`x0` and the remainder at `x0`; it is the image of `b` fair coins (`exists_sampler`), at `ℓ¹` distance
`≤ 2|X|/2^b` from `p` (`d1_rnd_le`). The `ℓ¹` error of the state law grows by at most the per-round kernel error
per round (`d1_bind_le`), so the regret grows by at most `T²·(2n + 2|S|)/2^b < 1`.
-/

open scoped ENNReal
open Finset Pool.P0001

namespace Audit3

/-! ### Fair coins, coin-realisable laws, the strict target -/

/-- `b` fresh fair coins. -/
noncomputable def coins (b : ℕ) : PMF (Fin b → Bool) :=
  PMF.ofFintype (fun _ => ((Fintype.card (Fin b → Bool) : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _))

theorem coins_apply (b : ℕ) (ω : Fin b → Bool) : coins b ω = ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [coins, PMF.ofFintype_apply]

/-- The law `p` is exactly the image of `b` fresh fair coins under a deterministic map. -/
def CoinReal {X : Type} (b : ℕ) (p : PMF X) : Prop := ∃ f : (Fin b → Bool) → X, p = (coins b).map f

/-- Every law of `M` (initial law, every action law, every next-state law) is realised by `b` fresh fair coins. -/
def Dyadic {n : ℕ} (M : Machine n) (b : ℕ) : Prop :=
  CoinReal b M.init ∧ (∀ t s, CoinReal b (M.act t s)) ∧ ∀ t s a l, CoinReal b (M.next t s a l)

/-- **Strict finite-precision target**: P0001's `MinimaxPolylogAchievable` plus: every law of `F n T` is realised
by `b ≤ Cb·log(nT)^kb` fresh fair coins. -/
def StrictMinimax : Prop :=
  ∃ F : Family, (∀ n T hn, (F n T hn).IsHomogeneous) ∧
    (∃ (C : ℝ) (k : ℕ), MemoryBound F C k) ∧
    (∃ (Cb : ℝ) (kb : ℕ), ∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T →
        ∃ b : ℕ, (b : ℝ) ≤ Cb * Real.log (n * T) ^ kb ∧ Dyadic (F n T hn) b) ∧
    ∃ (C' : ℝ) (k' : ℕ), RegretBound F fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k'

theorem minimax_of_strict : StrictMinimax → MinimaxPolylogAchievable := by
  rintro ⟨F, h1, h2, -, h4⟩
  exact ⟨F, h1, h2, h4⟩

/-! ### Real-valued facts about laws on finite types -/

theorem sum_toReal {X : Type} [Fintype X] (p : PMF X) : ∑ x, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a),
    ← tsum_fintype (L := .unconditional _) (fun a => p a), PMF.tsum_coe, ENNReal.toReal_one]

theorem bind_toReal' {α β : Type} [Fintype α] (p : PMF α) (q : α → PMF β) (b : β) :
    ((p.bind q) b).toReal = ∑ a, (p a).toReal * (q a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp [ENNReal.toReal_mul]
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- `ℓ¹` distance of two laws on a finite type. -/
noncomputable def d1 {X : Type} [Fintype X] (p q : PMF X) : ℝ := ∑ x, |(p x).toReal - (q x).toReal|

/-- Composition with kernels: the `ℓ¹` error adds the worst kernel error. -/
theorem d1_bind_le {α β : Type} [Fintype α] [Fintype β] (p p' : PMF α) (K K' : α → PMF β) (ε : ℝ)
    (hK : ∀ a, d1 (K a) (K' a) ≤ ε) : d1 (p.bind K) (p'.bind K') ≤ d1 p p' + ε := by
  unfold d1
  simp only [bind_toReal']
  have key : ∀ x, |∑ a, (p a).toReal * (K a x).toReal - ∑ a, (p' a).toReal * (K' a x).toReal| ≤
      ∑ a, |(p a).toReal - (p' a).toReal| * (K a x).toReal +
        ∑ a, (p' a).toReal * |(K a x).toReal - (K' a x).toReal| := by
    intro x
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have e : (p a).toReal * (K a x).toReal - (p' a).toReal * (K' a x).toReal =
        ((p a).toReal - (p' a).toReal) * (K a x).toReal +
          (p' a).toReal * ((K a x).toReal - (K' a x).toReal) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := K a x)),
      abs_of_nonneg (ENNReal.toReal_nonneg (a := p' a))]
  calc ∑ x, |∑ a, (p a).toReal * (K a x).toReal - ∑ a, (p' a).toReal * (K' a x).toReal|
      ≤ ∑ x, (∑ a, |(p a).toReal - (p' a).toReal| * (K a x).toReal +
          ∑ a, (p' a).toReal * |(K a x).toReal - (K' a x).toReal|) := Finset.sum_le_sum fun x _ => key x
    _ = ∑ a, |(p a).toReal - (p' a).toReal| * ∑ x, (K a x).toReal +
          ∑ a, (p' a).toReal * ∑ x, |(K a x).toReal - (K' a x).toReal| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun x a => (p' a).toReal * _)]
        simp only [Finset.mul_sum]
    _ = ∑ a, |(p a).toReal - (p' a).toReal| + ∑ a, (p' a).toReal * d1 (K a) (K' a) := by
        simp only [sum_toReal, mul_one, d1]
    _ ≤ ∑ a, |(p a).toReal - (p' a).toReal| + ∑ a, (p' a).toReal * ε := by
        gcongr with a
        exact hK a
    _ = ∑ a, |(p a).toReal - (p' a).toReal| + ε := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-! ### Rounding a law to multiples of `2^{-b}` -/

section Round

variable {X : Type} [Fintype X]

open Classical in
/-- Integer counts: `⌊2^b p x⌋` off `x0`, the remainder at `x0`. -/
noncomputable def cnt (b : ℕ) (p : PMF X) (x0 x : X) : ℕ :=
  if x = x0 then 2 ^ b - ∑ y ∈ univ.erase x0, ⌊(2 : ℝ) ^ b * (p y).toReal⌋₊
  else ⌊(2 : ℝ) ^ b * (p x).toReal⌋₊

open Classical in
theorem sum_floor_le (b : ℕ) (p : PMF X) (x0 : X) :
    ∑ y ∈ univ.erase x0, ⌊(2 : ℝ) ^ b * (p y).toReal⌋₊ ≤ 2 ^ b := by
  have h : ((∑ y ∈ univ.erase x0, ⌊(2 : ℝ) ^ b * (p y).toReal⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
    push_cast
    calc ∑ y ∈ univ.erase x0, (⌊(2 : ℝ) ^ b * (p y).toReal⌋₊ : ℝ)
        ≤ ∑ y ∈ univ.erase x0, (2 : ℝ) ^ b * (p y).toReal :=
          Finset.sum_le_sum fun y _ => Nat.floor_le (by positivity)
      _ ≤ ∑ y, (2 : ℝ) ^ b * (p y).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun y _ _ => by positivity)
      _ = (2 : ℝ) ^ b := by rw [← Finset.mul_sum, sum_toReal, mul_one]
  exact_mod_cast h

open Classical in
theorem sum_cnt (b : ℕ) (p : PMF X) (x0 : X) : ∑ x, cnt b p x0 x = 2 ^ b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
  have h2 : ∑ x ∈ univ.erase x0, cnt b p x0 x = ∑ y ∈ univ.erase x0, ⌊(2 : ℝ) ^ b * (p y).toReal⌋₊ :=
    Finset.sum_congr rfl fun x hx => by simp [cnt, Finset.ne_of_mem_erase hx]
  rw [h2]
  simp only [cnt, if_true]
  have := sum_floor_le b p x0
  omega

open Classical in
/-- The rounded law is within `2|X|/2^b` of `p` in `ℓ¹`. -/
theorem cnt_err (b : ℕ) (p : PMF X) (x0 : X) :
    ∑ x, |(cnt b p x0 x : ℝ) / 2 ^ b - (p x).toReal| ≤ 2 * Fintype.card X / 2 ^ b := by
  set N : ℝ := (2 : ℝ) ^ b with hN
  have hN0 : 0 < N := by positivity
  set e : X → ℝ := fun x => (cnt b p x0 x : ℝ) / N - (p x).toReal with he
  have hsum0 : ∑ x, e x = 0 := by
    have h1 : ∑ x, (cnt b p x0 x : ℝ) = N := by
      rw [hN]; exact_mod_cast sum_cnt b p x0
    simp only [he, Finset.sum_sub_distrib, ← Finset.sum_div, h1, div_self hN0.ne', sum_toReal, sub_self]
  have hoff : ∀ y ∈ univ.erase x0, |e y| ≤ 1 / N := by
    intro y hy
    have hy' : y ≠ x0 := Finset.ne_of_mem_erase hy
    have hc : (cnt b p x0 y : ℝ) = ⌊N * (p y).toReal⌋₊ := by simp [cnt, hy', hN]
    have h1 : (⌊N * (p y).toReal⌋₊ : ℝ) ≤ N * (p y).toReal := Nat.floor_le (by positivity)
    have h2 : N * (p y).toReal < ⌊N * (p y).toReal⌋₊ + 1 := Nat.lt_floor_add_one _
    have key : |(⌊N * (p y).toReal⌋₊ : ℝ) - N * (p y).toReal| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have ee : e y = ((⌊N * (p y).toReal⌋₊ : ℝ) - N * (p y).toReal) / N := by
      simp only [he, hc]; field_simp
    rw [ee, abs_div, abs_of_pos hN0]
    exact div_le_div_of_nonneg_right key hN0.le
  have hx0 : e x0 = -∑ y ∈ univ.erase x0, e y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)] at hsum0
    linarith
  have hoffsum : ∑ y ∈ univ.erase x0, |e y| ≤ Fintype.card X * (1 / N) := by
    calc ∑ y ∈ univ.erase x0, |e y| ≤ ∑ _y ∈ univ.erase x0, 1 / N := Finset.sum_le_sum hoff
      _ = ((univ.erase x0).card : ℝ) * (1 / N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card X * (1 / N) := by
          gcongr
          exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
  show ∑ x, |e x| ≤ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0), hx0, abs_neg]
  have := Finset.abs_sum_le_sum_abs e (univ.erase x0)
  calc |∑ y ∈ univ.erase x0, e y| + ∑ y ∈ univ.erase x0, |e y|
      ≤ Fintype.card X * (1 / N) + Fintype.card X * (1 / N) := by linarith
    _ = 2 * Fintype.card X / N := by ring

/-- Any integer counts summing to `2^b` are realised exactly by `b` fair coins. -/
theorem exists_sampler (b : ℕ) (c : X → ℕ) (hc : ∑ x, c x = 2 ^ b) :
    ∃ f : (Fin b → Bool) → X, ∀ x, (((coins b).map f) x).toReal = (c x : ℝ) / 2 ^ b := by
  classical
  have hcard : Fintype.card (Fin b → Bool) = Fintype.card (Σ x, Fin (c x)) := by
    simp [Fintype.card_sigma, hc]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun ω => (e ω).1, fun x => ?_⟩
  have hfib : (univ.filter fun ω : Fin b → Bool => x = (e ω).1).card = c x := by
    have h1 : (univ.filter fun ω : Fin b → Bool => x = (e ω).1).card =
        Fintype.card {ω : Fin b → Bool // (e ω).1 = x} := by
      rw [Fintype.card_subtype]; congr 1; ext ω; simp [eq_comm]
    rw [h1, Fintype.card_congr (e.subtypeEquiv (p := fun ω => (e ω).1 = x)
      (q := fun σ : (Σ x, Fin (c x)) => σ.1 = x) (fun ω => Iff.rfl)),
      Fintype.card_congr (Equiv.sigmaSubtype x), Fintype.card_fin]
  rw [PMF.map_apply, tsum_fintype]
  simp only [coins_apply]
  rw [← Finset.sum_filter, Finset.sum_const, hfib, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

/-- The rounded law: the image of `b` fair coins with counts `cnt b p x0`, `x0` a point of the support. -/
noncomputable def rnd (b : ℕ) (p : PMF X) : PMF X :=
  (coins b).map (Classical.choose (exists_sampler b (cnt b p p.support_nonempty.some)
    (sum_cnt b p p.support_nonempty.some)))

theorem rnd_coinReal (b : ℕ) (p : PMF X) : CoinReal b (rnd b p) := ⟨_, rfl⟩

theorem d1_rnd_le (b : ℕ) (p : PMF X) : d1 (rnd b p) p ≤ 2 * Fintype.card X / 2 ^ b := by
  have h := Classical.choose_spec (exists_sampler b (cnt b p p.support_nonempty.some)
    (sum_cnt b p p.support_nonempty.some))
  unfold d1 rnd
  simp only [h]
  exact cnt_err b p _

end Round

/-! ### Rounding a machine -/

section Machine

variable {n : ℕ}

/-- `M` with every law replaced by its `b`-coin rounding; same state set. -/
noncomputable def roundM (M : Machine n) (b : ℕ) : Machine n where
  State := M.State
  fintypeState := M.fintypeState
  init := rnd b M.init
  act t s := rnd b (M.act t s)
  next t s a l := rnd b (M.next t s a l)

theorem roundM_dyadic (M : Machine n) (b : ℕ) : Dyadic (roundM M b) b :=
  ⟨rnd_coinReal b _, fun _ _ => rnd_coinReal b _, fun _ _ _ _ => rnd_coinReal b _⟩

theorem roundM_hom (M : Machine n) (b : ℕ) (h : M.IsHomogeneous) : (roundM M b).IsHomogeneous := by
  refine ⟨fun t s => ?_, fun t s a l => ?_⟩
  · show rnd b (M.act t s) = rnd b (M.act 0 s)
    rw [h.1 t s]
  · show rnd b (M.next t s a l) = rnd b (M.next 0 s a l)
    rw [h.2 t s a l]

theorem roundM_memBits (M : Machine n) (b : ℕ) : (roundM M b).memBits = M.memBits := rfl

/-- The state law of the rounded machine drifts by at most `(t+1)·(εA + εS) - εA` after `t` rounds. -/
theorem d1_stateDist (M : Machine n) (b : ℕ) (ℓ : LossSeq n) :
    ∀ t : ℕ, d1 (X := M.State) ((roundM M b).stateDist ℓ t) (M.stateDist ℓ t) ≤
      2 * Fintype.card M.State / 2 ^ b + t * (2 * n / 2 ^ b + 2 * Fintype.card M.State / 2 ^ b) := by
  intro t
  induction t with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, add_zero]
    exact d1_rnd_le b M.init
  | succ t ih =>
    have hstep : ∀ s : M.State,
        d1 ((rnd b (M.act t s)).bind fun a => rnd b (M.next t s a (ℓ t a)))
          ((M.act t s).bind fun a => M.next t s a (ℓ t a)) ≤
          2 * n / 2 ^ b + 2 * Fintype.card M.State / 2 ^ b := by
      intro s
      refine (d1_bind_le _ _ _ _ _ fun a => d1_rnd_le b (M.next t s a (ℓ t a))).trans ?_
      have := d1_rnd_le b (M.act t s)
      simp only [Fintype.card_fin] at this
      linarith
    have := d1_bind_le (α := M.State) (β := M.State) ((roundM M b).stateDist ℓ t) (M.stateDist ℓ t) _ _ _ hstep
    refine this.trans ?_
    have h' := ih
    push_cast
    linarith

/-- Per-round expected losses differ by at most the `ℓ¹` error of the arm law. -/
theorem expLoss_round_le (M : Machine n) (b : ℕ) (ℓ : LossSeq n) (t : ℕ) :
    (roundM M b).expLoss ℓ t - M.expLoss ℓ t ≤ (t + 1) * (2 * n / 2 ^ b + 2 * Fintype.card M.State / 2 ^ b) := by
  have harm : d1 ((roundM M b).armDist ℓ t) (M.armDist ℓ t) ≤
      2 * Fintype.card M.State / 2 ^ b + t * (2 * n / 2 ^ b + 2 * Fintype.card M.State / 2 ^ b) +
        2 * n / 2 ^ b := by
    have h1 : ∀ s : M.State, d1 (rnd b (M.act t s)) (M.act t s) ≤ 2 * n / 2 ^ b := by
      intro s
      have := d1_rnd_le b (M.act t s)
      simpa only [Fintype.card_fin] using this
    have h2 := d1_bind_le (α := M.State) ((roundM M b).stateDist ℓ t) (M.stateDist ℓ t)
      (fun s => rnd b (M.act t s)) (fun s => M.act t s) _ h1
    have h3 := d1_stateDist M b ℓ t
    exact h2.trans (by linarith)
  have hdiff : (roundM M b).expLoss ℓ t - M.expLoss ℓ t ≤ d1 ((roundM M b).armDist ℓ t) (M.armDist ℓ t) := by
    unfold Machine.expLoss d1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← sub_mul]
    have h01 : ((ℓ t a).toNat : ℝ) ≤ 1 := by cases ℓ t a <;> simp
    have h00 : (0 : ℝ) ≤ ((ℓ t a).toNat : ℝ) := by positivity
    calc (((roundM M b).armDist ℓ t a).toReal - (M.armDist ℓ t a).toReal) * ((ℓ t a).toNat : ℝ)
        ≤ |((roundM M b).armDist ℓ t a).toReal - (M.armDist ℓ t a).toReal| * ((ℓ t a).toNat : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h00
      _ ≤ |((roundM M b).armDist ℓ t a).toReal - (M.armDist ℓ t a).toReal| * 1 :=
          mul_le_mul_of_nonneg_left h01 (abs_nonneg _)
      _ = _ := mul_one _
  refine hdiff.trans (harm.trans (le_of_eq ?_))
  ring

/-- **Regret of the rounded machine**: at most the original regret plus `T²(2n + 2|S|)/2^b`. -/
theorem regret_round_le (M : Machine n) (b : ℕ) (ℓ : LossSeq n) (T : ℕ) :
    regret (roundM M b) ℓ T ≤ regret M ℓ T + (T : ℝ) ^ 2 * ((2 * n + 2 * Fintype.card M.State) / 2 ^ b) := by
  unfold regret
  have hsum : ∑ t ∈ Finset.range T, (roundM M b).expLoss ℓ t - ∑ t ∈ Finset.range T, M.expLoss ℓ t ≤
      (T : ℝ) ^ 2 * ((2 * n + 2 * Fintype.card M.State) / 2 ^ b) := by
    rw [← Finset.sum_sub_distrib]
    set E : ℝ := 2 * n / 2 ^ b + 2 * Fintype.card M.State / 2 ^ b with hE
    have hE0 : 0 ≤ E := by positivity
    calc ∑ t ∈ Finset.range T, ((roundM M b).expLoss ℓ t - M.expLoss ℓ t)
        ≤ ∑ _t ∈ Finset.range T, (T : ℝ) * E := by
          refine Finset.sum_le_sum fun t ht => (expLoss_round_le M b ℓ t).trans ?_
          have : (t : ℝ) + 1 ≤ T := by
            have := Finset.mem_range.1 ht
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right this hE0
      _ = (T : ℝ) ^ 2 * ((2 * n + 2 * Fintype.card M.State) / 2 ^ b) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hE]; ring
  linarith

end Machine

/-! ### The transfer theorem -/

/-- The one-state machine pulling arm `0`, with `0` coins. -/
noncomputable def trivM (n : ℕ) (hn : 1 ≤ n) : Machine n where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure ⟨0, hn⟩
  next _ _ _ _ := PMF.pure ()

theorem pure_coinReal {X : Type} (x : X) : CoinReal 0 (PMF.pure x) :=
  ⟨fun _ => x, (PMF.map_const (coins 0) x).symm⟩

theorem trivM_dyadic (n : ℕ) (hn : 1 ≤ n) : Dyadic (trivM n hn) 0 :=
  ⟨pure_coinReal _, fun _ _ => pure_coinReal _, fun _ _ _ _ => pure_coinReal _⟩

theorem trivM_hom (n : ℕ) (hn : 1 ≤ n) : (trivM n hn).IsHomogeneous := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem trivM_memBits (n : ℕ) (hn : 1 ≤ n) : (trivM n hn).memBits = 0 := by
  show Real.logb 2 (Fintype.card Unit) = 0
  simp

/-- With one arm every machine has regret `0` (as in P0161's `regret_one`). -/
theorem regret_one' (M : Machine 1) (ℓ : LossSeq 1) (T : ℕ) : regret M ℓ T = 0 := by
  have hE : ∀ t, M.expLoss ℓ t = ((ℓ t 0).toNat : ℝ) := by
    intro t
    rw [Machine.expLoss, Fin.sum_univ_one]
    have h1 : (M.armDist ℓ t 0) = 1 := by
      have := (M.armDist ℓ t).tsum_coe
      rwa [tsum_fintype, Fin.sum_univ_one] at this
    rw [h1]; simp
  have hB : bestLoss ℓ T = cumLoss ℓ T 0 := by
    rw [bestLoss]
    exact le_antisymm (ciInf_le (Set.finite_range _).bddBelow 0)
      (le_ciInf fun i => by rw [Fin.fin_one_eq_zero i])
  rw [regret, hB, cumLoss]
  simp only [hE]
  ring

/-- The number of coins used for `(n, T)` and a machine with state set `S`. -/
noncomputable def bitsOf (n T cS : ℕ) : ℕ := Nat.log 2 (T ^ 2 * (2 * n + 2 * cS)) + 1

theorem lt_two_pow_bitsOf (n T cS : ℕ) : T ^ 2 * (2 * n + 2 * cS) < 2 ^ bitsOf n T cS :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- `log(nT) ≥ 1` once `2 ≤ n ≤ T`. -/
theorem one_le_log {n T : ℕ} (h2 : 2 ≤ n) (hnT : n ≤ T) : 1 ≤ Real.log ((n : ℝ) * T) := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) * T := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have : (n : ℝ) ≤ T := by exact_mod_cast hnT
    nlinarith
  have he : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n : ℝ) * T) := Real.log_le_log (Real.exp_pos 1) (he.trans h4)

/-- The coin count is `≤ 3 + 4·log(nT) + memBits`. -/
theorem bitsOf_le {n T cS : ℕ} (h2 : 2 ≤ n) (hnT : n ≤ T) (hS : 1 ≤ cS) :
    (bitsOf n T cS : ℝ) ≤ 3 + 4 * Real.log ((n : ℝ) * T) + Real.logb 2 cS := by
  have hT : 1 ≤ T := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hS0 : (0 : ℝ) < cS := by exact_mod_cast hS
  set m : ℕ := T ^ 2 * (2 * n + 2 * cS) with hm
  have hm0 : (0 : ℝ) < m := by rw [hm]; push_cast; positivity
  have hlog : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by exact_mod_cast Real.natLog_le_logb m 2
  -- m ≤ 4·(nT)²·|S|
  have hmle : (m : ℝ) ≤ 4 * ((n : ℝ) * T) ^ 2 * cS := by
    rw [hm]; push_cast
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hS1 : (1 : ℝ) ≤ cS := by exact_mod_cast hS
    have h1 : 2 * (n : ℝ) + 2 * cS ≤ 4 * n * cS := by nlinarith
    have h2 : (T : ℝ) ^ 2 * (2 * n + 2 * cS) ≤ T ^ 2 * (4 * n * cS) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (T : ℝ) ^ 2 * (4 * n * cS) ≤ 4 * ((n : ℝ) * T) ^ 2 * cS := by
      have : (T : ℝ) ^ 2 * n ≤ ((n : ℝ) * T) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hlb : Real.logb 2 m ≤ 2 + 2 * Real.logb 2 ((n : ℝ) * T) + Real.logb 2 cS := by
    calc Real.logb 2 m ≤ Real.logb 2 (4 * ((n : ℝ) * T) ^ 2 * cS) :=
          Real.logb_le_logb_of_le (by norm_num) hm0 hmle
      _ = Real.logb 2 4 + 2 * Real.logb 2 ((n : ℝ) * T) + Real.logb 2 cS := by
          rw [Real.logb_mul (by positivity) hS0.ne', Real.logb_mul (by norm_num) (by positivity),
            Real.logb_pow]
          push_cast; ring
      _ = 2 + 2 * Real.logb 2 ((n : ℝ) * T) + Real.logb 2 cS := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
          simp
  have hl2 : Real.logb 2 ((n : ℝ) * T) ≤ 2 * Real.log ((n : ℝ) * T) := by
    have hl0 : 0 ≤ Real.log ((n : ℝ) * T) := (zero_le_one.trans (one_le_log h2 hnT))
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith
  unfold bitsOf
  push_cast
  rw [← hm]
  linarith

/-- The rounded family: for `2 ≤ n ≤ T`, `F n T` with every law rounded to `bitsOf n T |S|` fair coins; the
one-state machine otherwise. -/
noncomputable def roundFam (F : Family) : Family := fun n T hn =>
  if 2 ≤ n ∧ n ≤ T then roundM (F n T hn) (bitsOf n T (Fintype.card (F n T hn).State)) else trivM n hn

/-- **Rounding a family.** Homogeneity is kept, memory is kept (`max C 0`), every law becomes a `b`-coin law with
`b ≤ (7 + max C 0)·log(nT)^(k+1)`, and the regret constant grows from `C'` to `max C' 0 + 1`. -/
theorem roundFam_spec (F : Family) (hhom : ∀ n T hn, (F n T hn).IsHomogeneous) {C : ℝ} {k : ℕ}
    (hmem : MemoryBound F C k) {C' : ℝ} {k' : ℕ}
    (hreg : RegretBound F fun n T => C' * Real.sqrt (n * T) * Real.log (n * T) ^ k') :
    (∀ n T hn, (roundFam F n T hn).IsHomogeneous) ∧ MemoryBound (roundFam F) (max C 0) k ∧
      (∀ (n T : ℕ) (hn : 1 ≤ n), n ≤ T →
        ∃ b : ℕ, (b : ℝ) ≤ (7 + max C 0) * Real.log (n * T) ^ (k + 1) ∧ Dyadic (roundFam F n T hn) b) ∧
      RegretBound (roundFam F) fun n T => (max C' 0 + 1) * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by
  classical
  set G := roundFam F
  have hG1 : ∀ n T hn (h : 2 ≤ n ∧ n ≤ T),
      G n T hn = roundM (F n T hn) (bitsOf n T (Fintype.card (F n T hn).State)) := by
    intro n T hn h; simp only [G, roundFam, if_pos h]
  have hG2 : ∀ n T hn (h : ¬ (2 ≤ n ∧ n ≤ T)), G n T hn = trivM n hn := by
    intro n T hn h; simp only [G, roundFam, if_neg h]
  have hlog0 : ∀ n T : ℕ, 1 ≤ n → n ≤ T → 0 ≤ Real.log ((n : ℝ) * T) := by
    intro n T hn hnT
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith
  have hcard : ∀ {m : ℕ} (M : Machine m), 1 ≤ Fintype.card M.State := by
    intro m M
    obtain ⟨s, -⟩ := M.init.support_nonempty
    exact Fintype.card_pos_iff.2 ⟨s⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- homogeneity
    intro n T hn
    by_cases h : 2 ≤ n ∧ n ≤ T
    · rw [hG1 n T hn h]; exact roundM_hom _ _ (hhom n T hn)
    · rw [hG2 n T hn h]; exact trivM_hom n hn
  · -- memory: unchanged
    intro n T hn hnT
    have hL := pow_nonneg (hlog0 n T hn hnT) k
    by_cases h : 2 ≤ n ∧ n ≤ T
    · rw [hG1 n T hn h, roundM_memBits]
      exact (hmem n T hn hnT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
    · rw [hG2 n T hn h, trivM_memBits]; exact mul_nonneg (le_max_right _ _) hL
  · -- coins per law
    intro n T hn hnT
    by_cases h : 2 ≤ n ∧ n ≤ T
    · refine ⟨bitsOf n T (Fintype.card (F n T hn).State), ?_, ?_⟩
      · have hb := bitsOf_le h.1 hnT (hcard (F n T hn))
        have hm := hmem n T hn hnT
        have hL1 := one_le_log h.1 hnT
        set L := Real.log ((n : ℝ) * T)
        have hLk : L ^ k ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ k)
        have hL1k : 1 ≤ L ^ (k + 1) := one_le_pow₀ hL1
        have hLL : L ≤ L ^ (k + 1) := by
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (by omega)
        have hmb : Real.logb 2 (Fintype.card (F n T hn).State) ≤ max C 0 * L ^ (k + 1) := by
          have : (F n T hn).memBits = Real.logb 2 (Fintype.card (F n T hn).State) := rfl
          rw [← this]
          refine hm.trans ?_
          calc C * L ^ k ≤ max C 0 * L ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _)
                (pow_nonneg (by linarith) k)
            _ ≤ max C 0 * L ^ (k + 1) := mul_le_mul_of_nonneg_left hLk (le_max_right _ _)
        nlinarith
      · rw [hG1 n T hn h]; exact roundM_dyadic _ _
    · refine ⟨0, ?_, ?_⟩
      · have := pow_nonneg (hlog0 n T hn hnT) (k + 1)
        simp only [CharP.cast_eq_zero]
        exact mul_nonneg (by positivity) this
      · rw [hG2 n T hn h]; exact trivM_dyadic n hn
  · -- regret: + 1
    intro n T hn hnT ℓ
    by_cases h : 2 ≤ n ∧ n ≤ T
    · rw [hG1 n T hn h]
      have hr := regret_round_le (F n T hn) (bitsOf n T (Fintype.card (F n T hn).State)) ℓ T
      have hlt := lt_two_pow_bitsOf n T (Fintype.card (F n T hn).State)
      have hsmall : (T : ℝ) ^ 2 * ((2 * n + 2 * Fintype.card (F n T hn).State) /
          2 ^ bitsOf n T (Fintype.card (F n T hn).State)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by positivity)]
        exact_mod_cast hlt.le
      have hR := hreg n T hn hnT ℓ
      have hL1 := one_le_log h.1 hnT
      have hsq : 1 ≤ Real.sqrt ((n : ℝ) * T) := by
        rw [Real.one_le_sqrt]
        have : (2 : ℝ) ≤ n := by exact_mod_cast h.1
        have : (n : ℝ) ≤ T := by exact_mod_cast hnT
        nlinarith
      have hX : 1 ≤ Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k' :=
        one_le_mul_of_one_le_of_one_le hsq (one_le_pow₀ hL1)
      have hC : C' * Real.sqrt (n * T) * Real.log (n * T) ^ k' ≤
          max C' 0 * (Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k') := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      calc regret (roundM (F n T hn) _) ℓ T ≤ regret (F n T hn) ℓ T + 1 := by linarith
        _ ≤ max C' 0 * (Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k') +
              1 * (Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k') := by linarith
        _ = (max C' 0 + 1) * Real.sqrt (n * T) * Real.log (n * T) ^ k' := by ring
    · rw [hG2 n T hn h]
      have hn1 : n = 1 := by omega
      subst hn1
      rw [regret_one']
      have h0 := hlog0 1 T le_rfl hnT
      exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (pow_nonneg h0 k')

end Audit3

namespace Audit3

/-- **Transfer theorem.** P0001's target (real-valued laws) implies the strict finite-precision target. -/
theorem strict_of_minimax : MinimaxPolylogAchievable → StrictMinimax := by
  rintro ⟨F, hhom, ⟨C, k, hmem⟩, C', k', hreg⟩
  obtain ⟨h1, h2, h3, h4⟩ := roundFam_spec F hhom hmem hreg
  exact ⟨roundFam F, h1, ⟨_, _, h2⟩, ⟨_, _, h3⟩, ⟨_, _, h4⟩⟩

/-- **The pool's final theorem, upgraded**: the strict finite-precision target holds. -/
theorem pool_strict : StrictMinimax := strict_of_minimax Pool.P0294.main

end Audit3

#print axioms Audit3.strict_of_minimax
#print axioms Audit3.pool_strict
