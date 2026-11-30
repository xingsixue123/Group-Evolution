import Pool.P0015.Reduction

/-!
# One-probe block reduction (no condition `B ≥ n`)

P0015 blocks a `K`-query machine that also observes its played arm; distinct probe positions for all
arms need blocks of length `B ≥ n`. A `1`-query machine that **ignores the loss bit of its played arm**
(`IgnoresPlayed`) only needs one probe per block:

* `probeMachine hB0 A` (any `B ≥ 1`): one day of `A` per block. At the start of a block it draws `A`'s
  action `(i, Q)` and a uniform probe position `u`; it pulls `Q 0` at position `u` and `i` at every other
  position; at the end of the block it feeds `A` the probe bit (in both slots of the observation; the
  played slot is irrelevant by `IgnoresPlayed`).
* The virtual vector `virt1 ℓ b u i = ℓ (b·B + u) i` reads every arm at the SAME round, so it depends
  only on `ℓ` and `u`; each coordinate averages over `u` to the block average.
* `stateDist_probeMachine`: exact law of the state; `regret_probeMachine_le`: regret over `T'·B` rounds
  is at most `B·R + T'` when `A` has regret at most `R` over `T'` days on every loss sequence;
  `regret_probeMachine_withClock_le`: same for the homogeneous version; `memBits_probeMachine`.
* Controls: `constQ_ignoresPlayed` (a machine satisfying the hypothesis), `not_memoQ_ignoresPlayed`
  (a machine violating it).
-/

open scoped ENNReal

namespace Pool.P0028

open Pool.P0001 Pool.P0015

/-- A `1`-query machine ignores the loss bit of its played arm: its transition depends on the
observation only through the queried arm's bit. -/
def IgnoresPlayed {n : ℕ} (A : QMachine n 1) : Prop :=
  ∀ t s a (b b' : Bool) (c : Fin 1 → Bool), A.next t s a (b, c) = A.next t s a (b', c)

variable {n B : ℕ} (hB0 : 0 < B) (A : QMachine n 1)

/-- The virtual loss vector of block `b` with probe position `u`: all arms read at the same round. -/
def virt1 (ℓ : LossSeq n) (b : ℕ) (u : Fin B) : Fin n → Bool := fun i => ℓ (b * B + u.val) i

/-- The arm pulled at position `p`: the queried arm at the probe position, the played arm elsewhere. -/
def pulled1 (a : QAct n 1) (u p : Fin B) : Fin n := if p = u then a.2 0 else a.1

/-- The probe bit collected before position `p`. -/
def collect1 (ℓ : LossSeq n) (b : ℕ) (a : QAct n 1) (u : Fin B) (p : ℕ) : Bool :=
  if u.val < p then ℓ (b * B + u.val) (a.2 0) else false

abbrev OState (A : QMachine n 1) (B : ℕ) := A.State × QAct n 1 × Fin B × Bool

noncomputable def fresh1 (b : ℕ) (s : A.State) : PMF (OState A B) :=
  (A.act b s).bind fun a => (unif B hB0).map fun u => (s, a, u, false)

/-- The single-query machine simulating `A`, one day per block of `B` rounds, one probe per block. -/
noncomputable abbrev probeMachine : Machine n where
  State := OState A B
  init := A.init.bind (fresh1 hB0 A 0)
  act t st := PMF.pure (pulled1 st.2.1 st.2.2.1 ⟨t % B, Nat.mod_lt _ hB0⟩)
  next t st _ y :=
    let c' := if t % B = st.2.2.1.val then y else st.2.2.2
    if t % B + 1 < B then PMF.pure (st.1, st.2.1, st.2.2.1, c')
    else (A.next (t / B) st.1 st.2.1 (c', fun _ => c')).bind (fresh1 hB0 A (t / B + 1))

/-- Law of `A`'s state at the start of block `b`, driven by the virtual vectors with fresh probes. -/
noncomputable def avgA1 (ℓ : LossSeq n) : ℕ → PMF A.State
  | 0 => A.init
  | b + 1 => (avgA1 ℓ b).bind fun s => (A.act b s).bind fun a =>
      (unif B hB0).bind fun u => A.next b s a (qobs a (virt1 ℓ b u))

noncomputable def rep1 (ℓ : LossSeq n) (b p : ℕ) : PMF (OState A B) :=
  (avgA1 hB0 A ℓ b).bind fun s => (A.act b s).bind fun a =>
    (unif B hB0).map fun u => (s, a, u, collect1 ℓ b a u p)

lemma collect1_succ (ℓ : LossSeq n) (b r : ℕ) (hr : r < B) (a : QAct n 1) (u : Fin B) :
    (if r = u.val then ℓ (b * B + r) (pulled1 a u ⟨r, hr⟩) else collect1 ℓ b a u r)
      = collect1 ℓ b a u (r + 1) := by
  unfold collect1
  by_cases h : r = u.val
  · subst h
    have hu : (⟨u.val, hr⟩ : Fin B) = u := rfl
    simp [pulled1, hu]
  · rw [if_neg h]
    by_cases h2 : u.val < r
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem stateDist_probeMachine (hA : IgnoresPlayed A) (ℓ : LossSeq n) :
    ∀ t, (probeMachine hB0 A).stateDist ℓ t = rep1 hB0 A ℓ (t / B) (t % B) := by
  intro t
  induction t with
  | zero =>
    simp only [Nat.zero_div, Nat.zero_mod]
    simp only [Machine.stateDist, rep1, avgA1]
    rfl
  | succ t ih =>
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < B ∧ t = q * B + r :=
      ⟨t / B, t % B, Nat.mod_lt _ hB0, by rw [mul_comm]; exact (Nat.div_add_mod t B).symm⟩
    obtain ⟨hq, hr'⟩ := divmod_aux q r hr
    rw [Machine.stateDist, ih, hq, hr']
    simp only [rep1, PMF.bind_bind, PMF.bind_map]
    have hpr : (⟨(q * B + r) % B, Nat.mod_lt _ hB0⟩ : Fin B) = ⟨r, hr⟩ := by
      ext; simp [hr']
    by_cases hlt : r + 1 < B
    · obtain ⟨hq1, hr1⟩ := divmod_aux q (r + 1) hlt
      rw [show q * B + r + 1 = q * B + (r + 1) by ring, hq1, hr1]
      refine congrArg (fun f => PMF.bind _ f) (funext fun s => ?_)
      refine congrArg (fun f => PMF.bind _ f) (funext fun a => ?_)
      rw [← PMF.bind_pure_comp]
      refine congrArg (fun f => PMF.bind _ f) (funext fun u => ?_)
      simp only [Function.comp_apply, probeMachine, PMF.pure_bind, hr', hq, if_pos hlt, hpr]
      rw [collect1_succ ℓ q r hr a u]
    · have hrB : r + 1 = B := by omega
      obtain ⟨hq1, hr1⟩ := divmod_aux (B := B) (q + 1) 0 hB0
      rw [show q * B + r + 1 = (q + 1) * B + 0 by rw [← hrB]; ring, hq1, hr1]
      simp only [avgA1, PMF.bind_bind]
      refine congrArg (fun f => PMF.bind _ f) (funext fun s => ?_)
      refine congrArg (fun f => PMF.bind _ f) (funext fun a => ?_)
      refine congrArg (fun f => PMF.bind _ f) (funext fun u => ?_)
      simp only [Function.comp_apply, probeMachine, PMF.pure_bind, hr', hq, if_neg hlt, hpr]
      rw [collect1_succ ℓ q r hr a u, hrB]
      have hc : collect1 ℓ q a u B = virt1 ℓ q u (a.2 0) := by
        simp [collect1, virt1, u.is_lt]
      rw [hc]
      have hobs : A.next q s a (virt1 ℓ q u (a.2 0), fun _ => virt1 ℓ q u (a.2 0)) =
          A.next q s a (qobs a (virt1 ℓ q u)) := by
        simp only [qobs]
        rw [hA q s a (virt1 ℓ q u (a.2 0)) (virt1 ℓ q u a.1)]
        congr 2
        funext k; rw [Subsingleton.elim k 0]
      rw [hobs]
      refine congrArg (fun f => PMF.bind _ f) (funext fun s' => ?_)
      simp only [fresh1, PMF.bind_map]
      rfl

lemma expLoss_probeMachine (hA : IgnoresPlayed A) (ℓ : LossSeq n) (q : ℕ) (r : Fin B) :
    (probeMachine hB0 A).expLoss ℓ (q * B + r) =
      E (avgA1 hB0 A ℓ q) (fun s => E (A.act q s) (fun a => E (unif B hB0) (fun u =>
        φ (ℓ (q * B + r) (pulled1 a u r))))) := by
  classical
  obtain ⟨hq, hr⟩ := divmod_aux (B := B) q r r.is_lt
  change E ((probeMachine hB0 A).armDist ℓ (q * B + r)) _ = _
  rw [Machine.armDist, E_bind, stateDist_probeMachine hB0 A hA, hq, hr, rep1, E_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [E_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [E_map]
  refine congrArg _ (funext fun u => ?_)
  have hpr : (⟨(q * B + r) % B, Nat.mod_lt _ hB0⟩ : Fin B) = r := by ext; simp [hr]
  simp only [E_pure, hpr]

lemma sum_block_eq1 (ℓ : LossSeq n) (q : ℕ) (i : Fin n) :
    ∑ r : Fin B, φ (ℓ (q * B + r) i) = B * E (unif B hB0) (fun u => φ (virt1 ℓ q u i)) := by
  rw [E_unif]
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB0.ne'
  rw [← mul_assoc, mul_one_div_cancel hB', one_mul]
  rfl

lemma sum_block_pulled1_le (ℓ : LossSeq n) (q : ℕ) (a : QAct n 1) (u : Fin B) :
    ∑ r : Fin B, φ (ℓ (q * B + r) (pulled1 a u r)) ≤ ∑ r : Fin B, φ (ℓ (q * B + r) a.1) + 1 := by
  classical
  have key : ∀ r : Fin B, φ (ℓ (q * B + r) (pulled1 a u r)) ≤
      φ (ℓ (q * B + r) a.1) + (if r = u then 1 else 0) := by
    intro r
    by_cases h : r = u
    · rw [if_pos h]; linarith [φ_le_one (ℓ (q * B + r) (pulled1 a u r)), φ_nonneg (ℓ (q * B + r) a.1)]
    · simp [pulled1, h]
  calc ∑ r : Fin B, φ (ℓ (q * B + r) (pulled1 a u r))
      ≤ ∑ r : Fin B, (φ (ℓ (q * B + r) a.1) + (if r = u then 1 else 0)) :=
        Finset.sum_le_sum fun r _ => key r
    _ = ∑ r : Fin B, φ (ℓ (q * B + r) a.1) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

lemma sum_expLoss_probeMachine_le (hA : IgnoresPlayed A) (ℓ : LossSeq n) (T' : ℕ) :
    ∑ t ∈ Finset.range (T' * B), (probeMachine hB0 A).expLoss ℓ t ≤
      ∑ q ∈ Finset.range T', (B * E (avgA1 hB0 A ℓ q) (fun s => E (A.act q s) (fun a =>
        E (unif B hB0) (fun u => φ (virt1 ℓ q u a.1)))) + 1) := by
  rw [sum_range_mul_eq]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [expLoss_probeMachine hB0 A hA]
  rw [← E_sum, ← E_smul, ← E_const (avgA1 hB0 A ℓ q) (1 : ℝ), ← E_add]
  refine E_mono _ fun s => ?_
  rw [← E_sum, ← E_smul, ← E_const (A.act q s) (1 : ℝ), ← E_add]
  refine E_mono _ fun a => ?_
  rw [← E_sum]
  have h2 : B * E (unif B hB0) (fun u => φ (virt1 ℓ q u a.1)) =
      ∑ r : Fin B, φ (ℓ (q * B + r) a.1) := (sum_block_eq1 hB0 ℓ q a.1).symm
  rw [h2]
  calc E (unif B hB0) (fun u => ∑ r : Fin B, φ (ℓ (q * B + r) (pulled1 a u r)))
      ≤ E (unif B hB0) (fun _ => ∑ r : Fin B, φ (ℓ (q * B + r) a.1) + 1) :=
        E_mono _ fun u => sum_block_pulled1_le ℓ q a u
    _ = _ := E_const _ _

/-! ### Averaging over the probe positions -/

/-- The virtual loss sequence of `A` for the probe positions `w`. -/
def ℓw1 (ℓ : LossSeq n) {T' : ℕ} (w : Fin T' → Fin B) : LossSeq n :=
  fun t i => if h : t < T' then virt1 ℓ t (w ⟨t, h⟩) i else false

lemma ℓw1_of_lt (ℓ : LossSeq n) {T' : ℕ} (w : Fin T' → Fin B) (t : ℕ) (h : t < T') :
    ℓw1 ℓ w t = virt1 ℓ t (w ⟨t, h⟩) := by
  funext i; simp [ℓw1, h]

lemma ℓw1_update (ℓ : LossSeq n) {T' : ℕ} (w : Fin T' → Fin B) (b : ℕ) (hb : b < T') (x : Fin B) :
    ∀ t < b, ℓw1 ℓ (Function.update w ⟨b, hb⟩ x) t = ℓw1 ℓ w t := by
  intro t ht
  funext i
  have htT : t < T' := by omega
  have hne : (⟨t, htT⟩ : Fin T') ≠ ⟨b, hb⟩ := by intro h; simp at h; omega
  simp [ℓw1, htT, Function.update_of_ne hne]

lemma avg_step1 (ℓ : LossSeq n) (T' b : ℕ) (hb : b < T') (h : A.State → QAct n 1 → Fin B → ℝ) :
    avgW B T' (fun w => E (A.stateDist (ℓw1 ℓ w) b) (fun s => E (A.act b s) (fun a =>
      E (unif B hB0) (fun u => h s a u)))) =
    avgW B T' (fun w => E (A.stateDist (ℓw1 ℓ w) b) (fun s => E (A.act b s) (fun a =>
      h s a (w ⟨b, hb⟩)))) := by
  let Φ : (Fin T' → Fin B) → Fin B → ℝ := fun w u =>
    E (A.stateDist (ℓw1 ℓ w) b) (fun s => E (A.act b s) (fun a => h s a u))
  have hΦ : ∀ w x y, Φ (Function.update w ⟨b, hb⟩ x) y = Φ w y := by
    intro w x y
    simp only [Φ]
    rw [QMachine.stateDist_congr A b (ℓw1_update ℓ w b hb x)]
  have h1 := avgW_indep hB0 ⟨b, hb⟩ Φ hΦ
  simp only [Φ] at h1
  rw [h1]
  congr 1; funext w
  rw [← E_comm]
  refine congrArg _ (funext fun s => ?_)
  rw [← E_comm]

lemma mix_state1 (ℓ : LossSeq n) (T' : ℕ) :
    ∀ b ≤ T', ∀ g : A.State → ℝ,
      E (avgA1 hB0 A ℓ b) g = avgW B T' (fun w => E (A.stateDist (ℓw1 ℓ w) b) g) := by
  intro b
  induction b with
  | zero =>
    intro _ g
    simp only [avgA1, QMachine.stateDist]
    exact (avgW_const hB0 _).symm
  | succ b ih =>
    intro hb g
    have hbT : b < T' := by omega
    simp only [avgA1, E_bind]
    rw [ih (by omega), avg_step1 hB0 A ℓ T' b hbT]
    congr 1; funext w
    simp only [QMachine.stateDist, E_bind, ℓw1_of_lt ℓ w b hbT]

lemma mix_loss1 (ℓ : LossSeq n) (T' b : ℕ) (hb : b < T') :
    E (avgA1 hB0 A ℓ b) (fun s => E (A.act b s) (fun a =>
      E (unif B hB0) (fun u => φ (virt1 ℓ b u a.1)))) =
      avgW B T' (fun w => A.expLoss (ℓw1 ℓ w) b) := by
  rw [mix_state1 hB0 A ℓ T' b hb.le, avg_step1 hB0 A ℓ T' b hb]
  congr 1; funext w
  simp only [QMachine.expLoss_eq, ℓw1_of_lt ℓ w b hb]

lemma mix_cum1 (ℓ : LossSeq n) (T' b : ℕ) (hb : b < T') (j : Fin n) :
    E (unif B hB0) (fun u => φ (virt1 ℓ b u j)) = avgW B T' (fun w => φ (ℓw1 ℓ w b j)) := by
  set i : Fin T' := ⟨b, hb⟩
  have := avgW_indep hB0 i (fun _ u => φ (virt1 ℓ b u j)) (fun _ _ _ => rfl)
  rw [avgW_const hB0] at this
  rw [← this]
  congr 1; funext w
  simp [ℓw1_of_lt ℓ w b hb]
  rfl

/-- **One-probe block reduction.** If the `1`-query machine `A` ignores its played arm's bit and has
regret at most `R` over `T'` days on every loss sequence, the probe machine has regret at most
`B * R + T'` over `T' * B` rounds, for every block length `B ≥ 1` (no condition `B ≥ n`). -/
theorem regret_probeMachine_le [NeZero n] (hA : IgnoresPlayed A) (T' : ℕ) (R : ℝ)
    (hR : ∀ ℓ', A.regret ℓ' T' ≤ R) (ℓ : LossSeq n) :
    regret (probeMachine hB0 A) ℓ (T' * B) ≤ B * R + T' := by
  obtain ⟨j, hj⟩ := exists_bestLoss_eq ℓ (T' * B)
  have hsum := sum_expLoss_probeMachine_le hB0 A hA ℓ T'
  have hw : ∀ w : Fin T' → Fin B, ∑ q ∈ Finset.range T', A.expLoss (ℓw1 ℓ w) q ≤
      R + cumLoss (ℓw1 ℓ w) T' j := by
    intro w
    have h1 := hR (ℓw1 ℓ w)
    have h2 := bestLoss_le_cumLoss (ℓw1 ℓ w) T' j
    rw [QMachine.regret] at h1
    linarith
  have hcum : cumLoss ℓ (T' * B) j =
      B * ∑ q ∈ Finset.range T', E (unif B hB0) (fun u => φ (virt1 ℓ q u j)) := by
    rw [cumLoss, sum_range_mul_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => sum_block_eq1 hB0 ℓ q j
  have hcumw : avgW B T' (fun w => cumLoss (ℓw1 ℓ w) T' j) =
      ∑ q ∈ Finset.range T', E (unif B hB0) (fun u => φ (virt1 ℓ q u j)) := by
    simp only [cumLoss]
    rw [avgW_sum]
    exact Finset.sum_congr rfl fun q hq => (mix_cum1 hB0 ℓ T' q (Finset.mem_range.1 hq) j).symm
  have key : ∑ t ∈ Finset.range (T' * B), (probeMachine hB0 A).expLoss ℓ t ≤
      B * R + cumLoss ℓ (T' * B) j + T' := by
    calc ∑ t ∈ Finset.range (T' * B), (probeMachine hB0 A).expLoss ℓ t
        ≤ _ := hsum
      _ = ∑ q ∈ Finset.range T', (B * avgW B T' (fun w => A.expLoss (ℓw1 ℓ w) q) + 1) :=
          Finset.sum_congr rfl fun q hq => by
            rw [mix_loss1 hB0 A ℓ T' q (Finset.mem_range.1 hq)]
      _ = B * avgW B T' (fun w => ∑ q ∈ Finset.range T', A.expLoss (ℓw1 ℓ w) q) + T' := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, avgW_sum]
          simp
      _ ≤ B * avgW B T' (fun w => R + cumLoss (ℓw1 ℓ w) T' j) + T' := by
          gcongr
          exact avgW_mono hw
      _ = B * R + cumLoss ℓ (T' * B) j + T' := by
          rw [avgW_add, avgW_const hB0, hcumw, hcum]
          ring
  rw [regret, hj]
  linarith

lemma card_probeMachine :
    Fintype.card (probeMachine hB0 A).State = Fintype.card A.State * (n * n) * B * 2 := by
  simp only [probeMachine, OState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, QAct, pow_one]
  ring

lemma memBits_probeMachine (hn : 0 < n) :
    (probeMachine hB0 A).memBits = A.memBits + 2 * Real.logb 2 n + Real.logb 2 B + 1 := by
  have h1 : (0 : ℝ) < Fintype.card A.State := by exact_mod_cast A.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
  rw [Machine.memBits, card_probeMachine, QMachine.memBits]
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_self_eq_one (by norm_num)]
  ring

theorem regret_probeMachine_withClock_le [NeZero n] (hA : IgnoresPlayed A) (T' : ℕ) (R : ℝ)
    (hR : ∀ ℓ', A.regret ℓ' T' ≤ R) (ℓ : LossSeq n) :
    regret ((probeMachine hB0 A).withClock (T' * B)) ℓ (T' * B) ≤ B * R + T' := by
  rw [regret_withClock]
  exact regret_probeMachine_le hB0 A hA T' R hR ℓ

end Pool.P0028

namespace Pool.P0028
open Pool.P0001 Pool.P0015

/-- Positive control: a one-state machine that always plays arm `0` and queries arm `0` ignores its
played arm's bit. -/
noncomputable def constQ (n : ℕ) [NeZero n] : QMachine n 1 where
  State := Unit
  init := PMF.pure ()
  act _ _ := PMF.pure (0, fun _ => 0)
  next _ _ _ _ := PMF.pure ()

lemma constQ_ignoresPlayed (n : ℕ) [NeZero n] : IgnoresPlayed (constQ n) := fun _ _ _ _ _ _ => rfl

/-- Negative control: a two-state machine that remembers its played arm's bit does not ignore it. -/
noncomputable def memoQ (n : ℕ) [NeZero n] : QMachine n 1 where
  State := Bool
  init := PMF.pure false
  act _ _ := PMF.pure (0, fun _ => 0)
  next _ _ _ o := PMF.pure o.1

lemma not_memoQ_ignoresPlayed (n : ℕ) [NeZero n] : ¬ IgnoresPlayed (memoQ n) := by
  intro h
  have := h 0 false (0, fun _ => 0) true false (fun _ => false)
  have h2 : (PMF.pure true : PMF Bool) true = (PMF.pure false : PMF Bool) true := by
    simpa [memoQ] using congrArg (fun μ : PMF Bool => μ true) this
  simp at h2

end Pool.P0028
