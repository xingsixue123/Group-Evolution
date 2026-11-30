import Pool.P0027.Generic
import Pool.P0027.Statement

/-!
# The single-probe block machine

`probeMachine hB0 A` simulates a play-blind one-query machine `A`, one day per block of `B ≥ 1` rounds. At the
start of each block it draws a uniform probe position `u : Fin B`. At position `u` it pulls the queried arm, at
every other position the played arm. At the end of the block it feeds `A` the probe bit. The virtual vector is
`vprobe ℓ b u i = ℓ (b * B + u) i`: every arm's loss at the probe round. It depends only on `ℓ` and `u`, so it
is oblivious, and it averages over `u` to the block-average loss. Because `A` is play-blind, the missing
played-arm bit does not matter (`stateDist_probeMachine`).
* `regret_probeMachine_le`: regret at most `B * R + T'` over `T' * B` rounds.
* `memBits` via `card_probeMachine`.
-/

open scoped ENNReal

namespace Pool.P0027

open Pool.P0001 Pool.P0015

variable {n B : ℕ} (hB0 : 0 < B) (A : QMachine n 1)

/-- The virtual loss vector of block `b` with probe position `u`: all arms at round `b*B + u`. -/
def vprobe (ℓ : LossSeq n) (b : ℕ) (u : Fin B) : Fin n → Bool := fun i => ℓ (b * B + u) i

/-- The arm pulled at position `p`: the queried arm at the probe position, else the played arm. -/
def pull (a : QAct n 1) (u p : Fin B) : Fin n := if p = u then a.2 0 else a.1

/-- The state of the probe machine. -/
abbrev PState (A : QMachine n 1) (B : ℕ) := A.State × QAct n 1 × Fin B × Bool

noncomputable def pfresh (b : ℕ) (s : A.State) : PMF (PState A B) :=
  (A.act b s).bind fun a => (unif B hB0).map fun u => (s, a, u, false)

/-- The single-probe machine simulating the play-blind learner `A`, one day per block. -/
noncomputable abbrev probeMachine : Machine n where
  State := PState A B
  init := A.init.bind (pfresh hB0 A 0)
  act t st := PMF.pure (pull st.2.1 st.2.2.1 ⟨t % B, Nat.mod_lt _ hB0⟩)
  next t st _ y :=
    if t % B + 1 < B then
      PMF.pure (st.1, st.2.1, st.2.2.1, if t % B = st.2.2.1.val then y else st.2.2.2)
    else (A.next (t / B) st.1 st.2.1
        (false, fun _ => if t % B = st.2.2.1.val then y else st.2.2.2)).bind
      (pfresh hB0 A (t / B + 1))

/-- The probe bit collected before position `p`. -/
def pcol (ℓ : LossSeq n) (b : ℕ) (a : QAct n 1) (u : Fin B) (p : ℕ) : Bool :=
  if u.val < p then ℓ (b * B + u) (a.2 0) else false

noncomputable def prep (ℓ : LossSeq n) (b p : ℕ) : PMF (PState A B) :=
  (avgV hB0 A (vprobe ℓ) b).bind fun s => (A.act b s).bind fun a =>
    (unif B hB0).map fun u => (s, a, u, pcol ℓ b a u p)

lemma pcol_succ (ℓ : LossSeq n) (b r : ℕ) (hr : r < B) (a : QAct n 1) (u : Fin B) :
    (if r = u.val then ℓ (b * B + r) (pull a u ⟨r, hr⟩) else pcol ℓ b a u r) = pcol ℓ b a u (r + 1) := by
  unfold pcol pull
  by_cases h : r = u.val
  · have hu : (⟨r, hr⟩ : Fin B) = u := Fin.ext h
    rw [if_pos h, if_pos hu, if_pos (show u.val < r + 1 by omega), h]
  · rw [if_neg h]
    by_cases h2 : u.val < r
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem stateDist_probeMachine (hA : PlayBlind A) (ℓ : LossSeq n) :
    ∀ t, (probeMachine hB0 A).stateDist ℓ t = prep hB0 A ℓ (t / B) (t % B) := by
  intro t
  induction t with
  | zero =>
    simp only [Nat.zero_div, Nat.zero_mod]
    simp only [Machine.stateDist, probeMachine, prep, avgV, pcol, Nat.not_lt_zero, if_false]
    rfl
  | succ t ih =>
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < B ∧ t = q * B + r :=
      ⟨t / B, t % B, Nat.mod_lt _ hB0, by rw [mul_comm]; exact (Nat.div_add_mod t B).symm⟩
    obtain ⟨hq, hr'⟩ := divmod_aux q r hr
    rw [Machine.stateDist, ih, hq, hr']
    simp only [prep, PMF.bind_bind, PMF.bind_map]
    by_cases hlt : r + 1 < B
    · obtain ⟨hq1, hr1⟩ := divmod_aux q (r + 1) hlt
      rw [show q * B + r + 1 = q * B + (r + 1) by ring, hq1, hr1]
      refine congrArg (fun f => PMF.bind _ f) (funext fun s => ?_)
      refine congrArg (fun f => PMF.bind _ f) (funext fun a => ?_)
      rw [← PMF.bind_pure_comp]
      refine congrArg (fun f => PMF.bind _ f) (funext fun u => ?_)
      simp only [Function.comp_apply, probeMachine, PMF.pure_bind, hr', hq, if_pos hlt]
      rw [pcol_succ ℓ q r hr]
    · have hrB : r + 1 = B := by omega
      obtain ⟨hq1, hr1⟩ := divmod_aux (B := B) (q + 1) 0 hB0
      rw [show q * B + r + 1 = (q + 1) * B + 0 by rw [← hrB]; ring, hq1, hr1]
      simp only [avgV, PMF.bind_bind]
      refine congrArg (fun f => PMF.bind _ f) (funext fun s => ?_)
      refine congrArg (fun f => PMF.bind _ f) (funext fun a => ?_)
      refine congrArg (fun f => PMF.bind _ f) (funext fun u => ?_)
      simp only [Function.comp_apply, probeMachine, PMF.pure_bind, hr', hq, if_neg hlt]
      rw [pcol_succ ℓ q r hr, hrB]
      have hobs : (false, fun _ : Fin 1 => pcol ℓ q a u B) = (false, fun k : Fin 1 => vprobe ℓ q u (a.2 k)) := by
        refine Prod.ext rfl (funext fun k => ?_)
        have hk : k = 0 := Subsingleton.elim _ _
        subst hk
        simp [pcol, vprobe]
      rw [hobs, hA q s a false (vprobe ℓ q u a.1)]
      refine congrArg (fun f => PMF.bind _ f) (funext fun s' => ?_)
      simp only [pfresh, pcol, Nat.not_lt_zero, if_false]

end Pool.P0027

namespace Pool.P0027

open Pool.P0001 Pool.P0015

variable {n B : ℕ} (hB0 : 0 < B) (A : QMachine n 1)

lemma sum_probe_eq (ℓ : LossSeq n) (q : ℕ) (i : Fin n) :
    ∑ r : Fin B, φ (ℓ (q * B + r) i) = B * E (unif B hB0) (fun u => φ (vprobe ℓ q u i)) := by
  rw [E_unif]
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB0.ne'
  rw [← mul_assoc, mul_one_div_cancel hB', one_mul]
  rfl

lemma sum_probe_pull_le (ℓ : LossSeq n) (q : ℕ) (a : QAct n 1) (u : Fin B) :
    ∑ r : Fin B, φ (ℓ (q * B + r) (pull a u r)) ≤ ∑ r : Fin B, φ (ℓ (q * B + r) a.1) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hrest : ∑ r ∈ Finset.univ.erase u, φ (ℓ (q * B + r) (pull a u r)) =
      ∑ r ∈ Finset.univ.erase u, φ (ℓ (q * B + r) a.1) :=
    Finset.sum_congr rfl fun r hr => by
      rw [pull, if_neg (Finset.ne_of_mem_erase hr)]
  rw [hrest]
  have h1 := φ_le_one (ℓ (q * B + u) (pull a u u))
  have h2 := φ_nonneg (ℓ (q * B + u) a.1)
  linarith

lemma expLoss_probeMachine (hA : PlayBlind A) (ℓ : LossSeq n) (q : ℕ) (r : Fin B) :
    (probeMachine hB0 A).expLoss ℓ (q * B + r) =
      E (avgV hB0 A (vprobe ℓ) q) (fun s => E (A.act q s) (fun a => E (unif B hB0) (fun u =>
        φ (ℓ (q * B + r) (pull a u r))))) := by
  classical
  obtain ⟨hq, hr⟩ := divmod_aux (B := B) q r r.is_lt
  change E ((probeMachine hB0 A).armDist ℓ (q * B + r)) _ = _
  rw [Machine.armDist, E_bind, stateDist_probeMachine hB0 A hA, hq, hr, prep, E_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [E_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [E_map]
  refine congrArg _ (funext fun u => ?_)
  simp only [E_pure, hr]

/-- **The single-probe reduction.** If the play-blind one-query machine `A` has regret at most
`R` over `T'` days on every loss sequence, the probe machine has regret at most `B * R + T'` over
`T' * B` rounds on every loss sequence (any block length `B ≥ 1`). -/
theorem regret_probeMachine_le [NeZero n] (hA : PlayBlind A) (T' : ℕ) (R : ℝ)
    (hR : ∀ ℓ', A.regret ℓ' T' ≤ R) (ℓ : LossSeq n) :
    regret (probeMachine hB0 A) ℓ (T' * B) ≤ B * R + T' := by
  obtain ⟨j, hj⟩ := exists_bestLoss_eq ℓ (T' * B)
  have hcum : cumLoss ℓ (T' * B) j =
      B * ∑ q ∈ Finset.range T', E (unif B hB0) (fun u => φ (vprobe ℓ q u j)) := by
    rw [cumLoss, sum_range_mul_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => sum_probe_eq hB0 ℓ q j
  have hblock : ∀ q, ∑ r : Fin B, (probeMachine hB0 A).expLoss ℓ (q * B + r) ≤
      B * E (avgV hB0 A (vprobe ℓ) q) (fun s => E (A.act q s) (fun a =>
        E (unif B hB0) (fun u => φ (vprobe ℓ q u a.1)))) + 1 := by
    intro q
    simp only [expLoss_probeMachine hB0 A hA]
    rw [← E_sum, ← E_smul, ← E_const (avgV hB0 A (vprobe ℓ) q) (1 : ℝ), ← E_add]
    refine E_mono _ fun s => ?_
    rw [← E_sum, ← E_smul, ← E_const (A.act q s) (1 : ℝ), ← E_add]
    refine E_mono _ fun a => ?_
    rw [← E_sum, ← sum_probe_eq hB0]
    calc E (unif B hB0) (fun u => ∑ r : Fin B, φ (ℓ (q * B + r) (pull a u r)))
        ≤ E (unif B hB0) (fun _ => ∑ r : Fin B, φ (ℓ (q * B + r) a.1) + 1) :=
          E_mono _ fun u => sum_probe_pull_le ℓ q a u
      _ = _ := E_const _ _
  have havg := avg_regret_le hB0 A (vprobe ℓ) T' R hR j
  have key : ∑ t ∈ Finset.range (T' * B), (probeMachine hB0 A).expLoss ℓ t ≤
      B * R + cumLoss ℓ (T' * B) j + T' := by
    rw [sum_range_mul_eq]
    calc ∑ q ∈ Finset.range T', ∑ r : Fin B, (probeMachine hB0 A).expLoss ℓ (q * B + r)
        ≤ ∑ q ∈ Finset.range T', (B * E (avgV hB0 A (vprobe ℓ) q) (fun s => E (A.act q s) (fun a =>
            E (unif B hB0) (fun u => φ (vprobe ℓ q u a.1)))) + 1) :=
          Finset.sum_le_sum fun q _ => hblock q
      _ = B * ∑ q ∈ Finset.range T', E (avgV hB0 A (vprobe ℓ) q) (fun s => E (A.act q s) (fun a =>
            E (unif B hB0) (fun u => φ (vprobe ℓ q u a.1)))) + T' := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ B * (R + ∑ q ∈ Finset.range T', E (unif B hB0) (fun u => φ (vprobe ℓ q u j))) + T' := by
          gcongr
      _ = B * R + cumLoss ℓ (T' * B) j + T' := by rw [hcum]; ring
  rw [regret, hj]
  linarith

lemma card_probeMachine :
    Fintype.card (probeMachine hB0 A).State = Fintype.card A.State * (n * n) * B * 2 := by
  simp only [probeMachine, PState, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, QAct, pow_one]
  ring

end Pool.P0027
