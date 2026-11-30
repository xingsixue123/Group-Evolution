import Mathlib
import Pool.P0001.Targets
import Pool.P0294.Statement

/-!
# Audit1: `Pool.P0001.MinimaxPolylogAchievable → Audit1.Target` (v2 reference)

The block between `BEGIN DEFS` and `END DEFS` is copied verbatim from `ReferenceV2.lean`.
-/

namespace Audit1

-- BEGIN DEFS
/-- A randomized finite-state bandit machine on `n` arms. In each round it draws `coinBits`
fresh fair coins, chooses one arm from (current state, this round's coins), observes only the
chosen arm's `{0,1}` loss, and moves to a new state computed from (current state, this round's
coins, the observed loss bit). Only `State` persists between rounds. -/
structure Machine (n : ℕ) where
  State : Type
  [fin : Fintype State]
  init : State
  coinBits : ℕ
  act : State → (Fin coinBits → Bool) → Fin n
  upd : State → (Fin coinBits → Bool) → Bool → State

attribute [instance] Machine.fin

variable {n T : ℕ}

/-- One round's fresh coins. -/
abbrev Machine.Coins (M : Machine n) : Type := Fin M.coinBits → Bool

/-- The real value of a loss bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- State at the start of round `t` (0-indexed), for loss table `ℓ` and coin sequence `ω`. -/
def Machine.stateAt (M : Machine n) (ℓ : Fin T → Fin n → Bool) (ω : Fin T → M.Coins) :
    ℕ → M.State
  | 0 => M.init
  | t + 1 =>
    if h : t < T then
      M.upd (M.stateAt ℓ ω t) (ω ⟨t, h⟩) (ℓ ⟨t, h⟩ (M.act (M.stateAt ℓ ω t) (ω ⟨t, h⟩)))
    else M.stateAt ℓ ω t

/-- Arm pulled in round `t`. -/
def Machine.armAt (M : Machine n) (ℓ : Fin T → Fin n → Bool) (ω : Fin T → M.Coins)
    (t : Fin T) : Fin n :=
  M.act (M.stateAt ℓ ω t) (ω t)

/-- Total loss of the machine along the coin sequence `ω`. -/
noncomputable def Machine.pathLoss (M : Machine n) (ℓ : Fin T → Fin n → Bool)
    (ω : Fin T → M.Coins) : ℝ :=
  ∑ t : Fin T, bit (ℓ t (M.armAt ℓ ω t))

/-- Expected total loss: the exact average over all `2^(coinBits·T)` coin sequences, i.e. the
expectation under independent fresh fair coins. -/
noncomputable def Machine.expLoss (M : Machine n) (ℓ : Fin T → Fin n → Bool) : ℝ :=
  (∑ ω : Fin T → M.Coins, M.pathLoss ℓ ω) / (Fintype.card (Fin T → M.Coins) : ℝ)

/-- Total loss of the fixed arm `i`. -/
noncomputable def armLoss (ℓ : Fin T → Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ t : Fin T, bit (ℓ t i)

/-- Loss of the best fixed arm in hindsight. -/
noncomputable def bestLoss (ℓ : Fin T → Fin n → Bool) : ℝ :=
  ⨅ i : Fin n, armLoss ℓ i

/-- Expected regret against the best fixed arm (oblivious adversary: `ℓ` is fixed). -/
noncomputable def Machine.regret (M : Machine n) (ℓ : Fin T → Fin n → Bool) : ℝ :=
  M.expLoss ℓ - bestLoss ℓ

/-- **Reference target (v2).** There are memory constants `C > 0, k ≥ 1` and regret constants
`D, j`, fixed before `n` and `T`, such that for all `1 ≤ n ≤ T` some machine on `n` arms has
`log₂ |State| ≤ C (log nT)^k` and, for every oblivious `{0,1}` loss table, expected regret at most
`D √(nT) (log nT)^j`. (The machine may depend on `n` and `T`.) -/
def Target : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ 1 ≤ k ∧
  ∃ (D : ℝ) (j : ℕ),
    ∀ n T : ℕ, 1 ≤ n → n ≤ T → ∃ M : Machine n,
      Real.logb 2 (Fintype.card M.State) ≤ C * Real.log ((n : ℝ) * T) ^ k ∧
      ∀ ℓ : Fin T → Fin n → Bool,
        M.regret ℓ ≤ D * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ j
-- END DEFS

end Audit1

namespace Audit1T

open Audit1
open scoped Pool.P0001
open Classical

/-! ## Part A: the expected loss of a reference machine as a forward recursion -/

/-- Uniform average over a finite type. -/
noncomputable def avg {C : Type*} [Fintype C] (g : C → ℝ) : ℝ :=
  (∑ c, g c) / (Fintype.card C : ℝ)

variable {n T : ℕ}

/-- Law of the state at the start of round `t`, as a real vector. -/
noncomputable def mu (M : Machine n) (ℓ : Fin T → Fin n → Bool) : ℕ → M.State → ℝ
  | 0 => fun s => if s = M.init then 1 else 0
  | t + 1 => fun s' =>
    if h : t < T then
      ∑ s, mu M ℓ t s *
        avg (fun c : M.Coins => if M.upd s c (ℓ ⟨t, h⟩ (M.act s c)) = s' then (1 : ℝ) else 0)
    else mu M ℓ t s'

lemma card_seq_pos (M : Machine n) : (0 : ℝ) < Fintype.card (Fin T → M.Coins) := by
  have : 0 < Fintype.card (Fin T → M.Coins) := Fintype.card_pos
  exact_mod_cast this

lemma card_coins_pos (M : Machine n) : (0 : ℝ) < Fintype.card M.Coins := by
  have : 0 < Fintype.card M.Coins := Fintype.card_pos
  exact_mod_cast this

/-- The state at round `t` does not depend on the coins of rounds `≥ t`. -/
lemma stateAt_update (M : Machine n) (ℓ : Fin T → Fin n → Bool) (ω : Fin T → M.Coins)
    (i : Fin T) (c : M.Coins) : ∀ t, t ≤ i.val →
    M.stateAt ℓ (Function.update ω i c) t = M.stateAt ℓ ω t
  | 0, _ => rfl
  | t + 1, h => by
    have ht : t < T := by omega
    have ih := stateAt_update M ℓ ω i c t (by omega)
    have hne : (⟨t, ht⟩ : Fin T) ≠ i := by
      intro e
      rw [← e] at h
      simp at h
    simp only [Machine.stateAt, dif_pos ht, ih, Function.update_of_ne hne]

/-- Resampling one coordinate of a uniform sequence. -/
lemma sum_sum_update {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] (i : ι)
    (h : (ι → C) → ℝ) :
    ∑ ω : ι → C, ∑ c : C, h (Function.update ω i c) = (Fintype.card C : ℝ) * ∑ ω, h ω := by
  let Φ : (ι → C) × C → (ι → C) × C := fun p => (Function.update p.1 i p.2, p.1 i)
  have hΦ : Function.Involutive Φ := by
    rintro ⟨ω, c⟩
    simp [Φ]
  have h1 : ∑ ω : ι → C, ∑ c : C, h (Function.update ω i c) =
      ∑ p : (ι → C) × C, h (Φ p).1 := by
    rw [Fintype.sum_prod_type]
  have h2 : ∑ p : (ι → C) × C, h (Φ p).1 = ∑ p : (ι → C) × C, h p.1 :=
    Equiv.sum_comp hΦ.toPerm (fun p => h p.1)
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

lemma avg_ind {C β : Type*} [Fintype C] [Fintype β] (u : C → β) (f : β → ℝ) :
    ∑ b, avg (fun c => if u c = b then (1 : ℝ) else 0) * f b = avg (fun c => f (u c)) := by
  unfold avg
  simp only [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (u c)]
  · first | (simp; ring) | simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma A2 (M : Machine n) (ℓ : Fin T → Fin n → Bool) (i : Fin T)
    (hA1 : ∀ f : M.State → ℝ,
      (∑ ω : Fin T → M.Coins, f (M.stateAt ℓ ω i)) / (Fintype.card (Fin T → M.Coins) : ℝ)
        = ∑ s, mu M ℓ i s * f s)
    (g : M.State → M.Coins → ℝ) :
    (∑ ω : Fin T → M.Coins, g (M.stateAt ℓ ω i) (ω i)) / (Fintype.card (Fin T → M.Coins) : ℝ)
      = ∑ s, mu M ℓ i s * avg (g s) := by
  rw [← hA1 (fun s => avg (g s))]
  congr 1
  have hN := card_coins_pos M
  have key := sum_sum_update i (fun ω : Fin T → M.Coins => g (M.stateAt ℓ ω i) (ω i))
  have hu : ∀ (ω : Fin T → M.Coins) (c : M.Coins),
      M.stateAt ℓ (Function.update ω i c) i = M.stateAt ℓ ω i :=
    fun ω c => stateAt_update M ℓ ω i c i le_rfl
  simp only [hu, Function.update_self] at key
  unfold avg
  rw [← Finset.sum_div, key]
  field_simp

lemma A1 (M : Machine n) (ℓ : Fin T → Fin n → Bool) : ∀ t, t ≤ T → ∀ f : M.State → ℝ,
    (∑ ω : Fin T → M.Coins, f (M.stateAt ℓ ω t)) / (Fintype.card (Fin T → M.Coins) : ℝ)
      = ∑ s, mu M ℓ t s * f s := by
  intro t
  induction t with
  | zero =>
    intro _ f
    have hZ := card_seq_pos (T := T) M
    simp only [Machine.stateAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hZ.ne']
    simp [mu, ite_mul]
  | succ t ih =>
    intro ht f
    have htT : t < T := by omega
    have hstep : ∀ ω : Fin T → M.Coins, M.stateAt ℓ ω (t + 1) =
        M.upd (M.stateAt ℓ ω t) (ω ⟨t, htT⟩)
          (ℓ ⟨t, htT⟩ (M.act (M.stateAt ℓ ω t) (ω ⟨t, htT⟩))) := by
      intro ω
      simp only [Machine.stateAt, dif_pos htT]
    have h2 := A2 M ℓ ⟨t, htT⟩ (ih (by omega))
      (fun s c => f (M.upd s c (ℓ ⟨t, htT⟩ (M.act s c))))
    simp only [Fin.val_mk] at h2
    simp_rw [hstep]
    rw [h2]
    have hmu : ∀ s', mu M ℓ (t + 1) s' = ∑ s, mu M ℓ t s *
        avg (fun c : M.Coins =>
          if M.upd s c (ℓ ⟨t, htT⟩ (M.act s c)) = s' then (1 : ℝ) else 0) := by
      intro s'
      simp only [mu, dif_pos htT]
    simp_rw [hmu, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, avg_ind]

/-- **Part A.** Expected loss = sum over rounds of the expected one-round loss under `mu`. -/
lemma expLoss_eq (M : Machine n) (ℓ : Fin T → Fin n → Bool) :
    M.expLoss ℓ = ∑ t : Fin T, ∑ s, mu M ℓ t s *
      avg (fun c : M.Coins => bit (ℓ t (M.act s c))) := by
  unfold Machine.expLoss Machine.pathLoss Machine.armAt
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact A2 M ℓ t (A1 M ℓ t t.isLt.le) (fun s c => bit (ℓ t (M.act s c)))

/-! ## Part C: perturbation of a finite Markov chain -/

lemma sum_ind_sum {O X : Type*} [Fintype O] [DecidableEq O] [Fintype X] (nx : X → O) (G : X → ℝ) :
    ∑ o', ∑ x, G x * (if nx x = o' then (1 : ℝ) else 0) = ∑ x, G x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_ite]

lemma sum_mul_ind {O X : Type*} [Fintype O] [DecidableEq O] [Fintype X] (nx : X → O) (a : O → ℝ)
    (G : O → X → ℝ) :
    ∑ o', ∑ o, a o * ∑ x, G o x * (if nx x = o' then (1 : ℝ) else 0) = ∑ o, a o * ∑ x, G o x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.mul_sum, sum_ind_sum]

lemma perturb {O X : Type*} [Fintype O] [DecidableEq O] [Fintype X] (T : ℕ)
    (P Q : O → X → ℝ) (hP0 : ∀ o x, 0 ≤ P o x) (hP1 : ∀ o, ∑ x, P o x = 1)
    (hQ0 : ∀ o x, 0 ≤ Q o x) (hQ1 : ∀ o, ∑ x, Q o x = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ o, ∑ x, |P o x - Q o x| ≤ ε)
    (nx : ℕ → X → O) (L : ℕ → X → ℝ) (hL0 : ∀ t x, 0 ≤ L t x) (hL1 : ∀ t x, L t x ≤ 1)
    (p q : ℕ → O → ℝ) (h0 : ∀ o, p 0 o = q 0 o) (hq00 : ∀ o, 0 ≤ q 0 o)
    (hq01 : ∑ o, q 0 o = 1)
    (hp : ∀ t < T, ∀ o', p (t + 1) o' =
      ∑ o, p t o * ∑ x, P o x * (if nx t x = o' then (1 : ℝ) else 0))
    (hq : ∀ t < T, ∀ o', q (t + 1) o' =
      ∑ o, q t o * ∑ x, Q o x * (if nx t x = o' then (1 : ℝ) else 0)) :
    |∑ t ∈ Finset.range T, ∑ o, q t o * ∑ x, Q o x * L t x
      - ∑ t ∈ Finset.range T, ∑ o, p t o * ∑ x, P o x * L t x| ≤ T * T * ε := by
  have hind0 : ∀ (t : ℕ) (x : X) (o' : O), (0 : ℝ) ≤ if nx t x = o' then (1 : ℝ) else 0 := by
    intro t x o'
    split_ifs <;> norm_num
  have hqprob : ∀ t, t ≤ T → (∀ o, 0 ≤ q t o) ∧ ∑ o, q t o = 1 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hq00, hq01⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      refine ⟨fun o' => ?_, ?_⟩
      · rw [hq t (by omega) o']
        exact Finset.sum_nonneg fun o _ => mul_nonneg (ih0 o)
          (Finset.sum_nonneg fun x _ => mul_nonneg (hQ0 o x) (hind0 t x o'))
      · simp_rw [hq t (by omega)]
        rw [sum_mul_ind]
        simp_rw [hQ1, mul_one]
        exact ih1
  have hd : ∀ t, t ≤ T → ∑ o, |p t o - q t o| ≤ t * ε := by
    intro t
    induction t with
    | zero => intro _; simp [h0]
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      obtain ⟨hq0t, hq1t⟩ := hqprob t (by omega)
      have hpt : ∀ o', |p (t + 1) o' - q (t + 1) o'| ≤
          ∑ o, |p t o - q t o| * ∑ x, P o x * (if nx t x = o' then (1 : ℝ) else 0) +
          ∑ o, q t o * ∑ x, |P o x - Q o x| * (if nx t x = o' then (1 : ℝ) else 0) := by
        intro o'
        rw [hp t (by omega), hq t (by omega)]
        have expand : (∑ o, p t o * ∑ x, P o x * (if nx t x = o' then (1 : ℝ) else 0)) -
            ∑ o, q t o * ∑ x, Q o x * (if nx t x = o' then (1 : ℝ) else 0) =
            ∑ o, ((p t o - q t o) * ∑ x, P o x * (if nx t x = o' then (1 : ℝ) else 0) +
              q t o * ∑ x, (P o x - Q o x) * (if nx t x = o' then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun o _ => ?_
          simp only [sub_mul, Finset.sum_sub_distrib]
          ring
        rw [expand, ← Finset.sum_add_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun x _ =>
            mul_nonneg (hP0 o x) (hind0 t x o'))]
        · rw [abs_mul, abs_of_nonneg (hq0t o)]
          refine mul_le_mul_of_nonneg_left ?_ (hq0t o)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
          rw [abs_mul, abs_of_nonneg (hind0 t x o')]
      calc ∑ o', |p (t + 1) o' - q (t + 1) o'|
          ≤ ∑ o', (∑ o, |p t o - q t o| * ∑ x, P o x * (if nx t x = o' then (1 : ℝ) else 0) +
              ∑ o, q t o * ∑ x, |P o x - Q o x| * (if nx t x = o' then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun o' _ => hpt o'
        _ = ∑ o, |p t o - q t o| * ∑ x, P o x + ∑ o, q t o * ∑ x, |P o x - Q o x| := by
            rw [Finset.sum_add_distrib, sum_mul_ind, sum_mul_ind]
        _ ≤ t * ε + ε := by
            simp_rw [hP1, mul_one]
            have : ∑ o, q t o * ∑ x, |P o x - Q o x| ≤ ∑ o, q t o * ε :=
              Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hε o) (hq0t o)
            rw [← Finset.sum_mul, hq1t, one_mul] at this
            linarith
        _ = ((t + 1 : ℕ) : ℝ) * ε := by push_cast; ring
  have hround : ∀ t, t < T → |∑ o, q t o * ∑ x, Q o x * L t x -
      ∑ o, p t o * ∑ x, P o x * L t x| ≤ t * ε + ε := by
    intro t ht
    obtain ⟨hq0t, hq1t⟩ := hqprob t ht.le
    have hdt := hd t ht.le
    have expand : (∑ o, q t o * ∑ x, Q o x * L t x) - ∑ o, p t o * ∑ x, P o x * L t x =
        ∑ o, ((q t o - p t o) * ∑ x, P o x * L t x + q t o * ∑ x, (Q o x - P o x) * L t x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [expand]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ o, |(q t o - p t o) * ∑ x, P o x * L t x + q t o * ∑ x, (Q o x - P o x) * L t x|
        ≤ ∑ o, (|p t o - q t o| + q t o * ε) := Finset.sum_le_sum fun o _ => by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_sub_comm]
            have h1 : |∑ x, P o x * L t x| ≤ 1 := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hP0 o x) (hL0 t x))]
              calc ∑ x, P o x * L t x ≤ ∑ x, P o x :=
                    Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hP0 o x) (hL1 t x)
                _ = 1 := hP1 o
            calc |p t o - q t o| * |∑ x, P o x * L t x| ≤ |p t o - q t o| * 1 :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = |p t o - q t o| := mul_one _
          · rw [abs_mul, abs_of_nonneg (hq0t o)]
            refine mul_le_mul_of_nonneg_left ?_ (hq0t o)
            calc |∑ x, (Q o x - P o x) * L t x| ≤ ∑ x, |(Q o x - P o x) * L t x| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ x, |P o x - Q o x| := Finset.sum_le_sum fun x _ => by
                  rw [abs_mul, abs_sub_comm, abs_of_nonneg (hL0 t x)]
                  exact mul_le_of_le_one_right (abs_nonneg _) (hL1 t x)
              _ ≤ ε := hε o
      _ = ∑ o, |p t o - q t o| + ε := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1t, one_mul]
      _ ≤ t * ε + ε := by linarith
  rw [← Finset.sum_sub_distrib]
  calc |∑ t ∈ Finset.range T, (∑ o, q t o * ∑ x, Q o x * L t x -
        ∑ o, p t o * ∑ x, P o x * L t x)|
      ≤ ∑ t ∈ Finset.range T, |∑ o, q t o * ∑ x, Q o x * L t x -
        ∑ o, p t o * ∑ x, P o x * L t x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range T, (T : ℝ) * ε := Finset.sum_le_sum fun t ht => by
        have h1 := hround t (Finset.mem_range.1 ht)
        have h2 : (t : ℝ) + 1 ≤ T := by exact_mod_cast (Finset.mem_range.1 ht)
        nlinarith
    _ = T * T * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ## Part D: a dyadic sampler for any finite law -/

lemma exists_weights {X : Type*} [Fintype X] (P : X → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (m : ℕ) :
    ∃ w : X → ℕ, ∑ x, w x = 2 ^ m ∧
      ∑ x, |(w x : ℝ) / 2 ^ m - P x| ≤ 2 * Fintype.card X / 2 ^ m := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hP1
  obtain ⟨x0⟩ := hX
  have hNpos : (0 : ℝ) < 2 ^ m := by positivity
  let v : X → ℕ := fun x => ⌊(2 : ℝ) ^ m * P x⌋₊
  have hv_le : ∀ x, (v x : ℝ) ≤ 2 ^ m * P x := fun x =>
    Nat.floor_le (mul_nonneg hNpos.le (hP0 x))
  have hv_gt : ∀ x, (2 : ℝ) ^ m * P x < v x + 1 := fun x => Nat.lt_floor_add_one _
  have hsum_le_real : ∑ x, (v x : ℝ) ≤ 2 ^ m := by
    calc ∑ x, (v x : ℝ) ≤ ∑ x, (2 : ℝ) ^ m * P x := Finset.sum_le_sum fun x _ => hv_le x
      _ = 2 ^ m := by rw [← Finset.mul_sum, hP1, mul_one]
  have hsum_le : ∑ x, v x ≤ 2 ^ m := by exact_mod_cast hsum_le_real
  set r : ℕ := 2 ^ m - ∑ x, v x with hr_def
  have hr : (r : ℝ) = 2 ^ m - ∑ x, (v x : ℝ) := by
    rw [hr_def, Nat.cast_sub hsum_le]
    push_cast
    ring
  refine ⟨fun x => v x + if x = x0 then r else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x0]
    simp only [Finset.mem_univ, if_true]
    omega
  · let e : X → ℝ := fun x => P x - v x / 2 ^ m
    have he0 : ∀ x, 0 ≤ e x := by
      intro x
      have := hv_le x
      simp only [e]
      rw [sub_nonneg, div_le_iff₀ hNpos]
      linarith
    have he1 : ∀ x, e x ≤ 1 / 2 ^ m := by
      intro x
      have := hv_gt x
      simp only [e]
      rw [le_div_iff₀ hNpos]
      have h2 : (P x - v x / 2 ^ m) * 2 ^ m = 2 ^ m * P x - v x := by
        field_simp
      rw [h2]
      linarith
    have hsume : ∑ x, e x = r / 2 ^ m := by
      simp only [e]
      rw [Finset.sum_sub_distrib, hP1, ← Finset.sum_div, hr]
      field_simp
    have hterm : ∀ x, |((v x + if x = x0 then r else 0 : ℕ) : ℝ) / 2 ^ m - P x| ≤
        e x + (if x = x0 then (r : ℝ) else 0) / 2 ^ m := by
      intro x
      have hite : (0 : ℝ) ≤ (if x = x0 then (r : ℝ) else 0) / 2 ^ m := by
        apply div_nonneg _ hNpos.le
        split_ifs <;> positivity
      have heq : ((v x + if x = x0 then r else 0 : ℕ) : ℝ) / 2 ^ m - P x =
          (if x = x0 then (r : ℝ) else 0) / 2 ^ m - e x := by
        simp only [e]
        push_cast
        rw [add_div]
        ring
      rw [heq, abs_le]
      have := he0 x
      constructor <;> linarith
    calc ∑ x, |((v x + if x = x0 then r else 0 : ℕ) : ℝ) / 2 ^ m - P x|
        ≤ ∑ x, (e x + (if x = x0 then (r : ℝ) else 0) / 2 ^ m) :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = 2 * (r / 2 ^ m) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq' Finset.univ x0,
            hsume]
          simp only [Finset.mem_univ, if_true]
          ring
      _ = 2 * ∑ x, e x := by rw [hsume]
      _ ≤ 2 * ∑ _x : X, 1 / (2 : ℝ) ^ m := by
          gcongr with x
          exact he1 x
      _ = 2 * Fintype.card X / 2 ^ m := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

lemma exists_fiber_map {X C : Type*} [Fintype X] [Fintype C] (w : X → ℕ)
    (hw : ∑ x, w x = Fintype.card C) :
    ∃ samp : C → X, ∀ F : X → ℝ, ∑ c, F (samp c) = ∑ x, (w x : ℝ) * F x := by
  have hcard : Fintype.card C = Fintype.card (Σ x, Fin (w x)) := by
    rw [Fintype.card_sigma]
    simp [hw]
  let e : C ≃ Σ x, Fin (w x) := Fintype.equivOfCardEq hcard
  refine ⟨fun c => (e c).1, fun F => ?_⟩
  rw [Equiv.sum_comp e (fun y => F y.1), Fintype.sum_sigma]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma card_bits (m : ℕ) : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by
  simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Part D.** Fair coins approximate any finite law to within `2 |X| / 2^m` in `ℓ¹`. -/
lemma exists_sampler {X : Type*} [Fintype X] (P : X → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (m : ℕ) :
    ∃ samp : (Fin m → Bool) → X, ∃ Q : X → ℝ, (∀ x, 0 ≤ Q x) ∧ (∑ x, Q x = 1) ∧
      (∑ x, |P x - Q x| ≤ 2 * Fintype.card X / 2 ^ m) ∧
      ∀ F : X → ℝ, avg (fun c => F (samp c)) = ∑ x, Q x * F x := by
  obtain ⟨w, hw, herr⟩ := exists_weights P hP0 hP1 m
  have hw' : ∑ x, w x = Fintype.card (Fin m → Bool) := by
    rw [hw]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨samp, hsamp⟩ := exists_fiber_map w hw'
  have hNpos : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨samp, fun x => (w x : ℝ) / 2 ^ m, fun x => by positivity, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have : (∑ x, (w x : ℝ)) = 2 ^ m := by exact_mod_cast hw
    rw [this, div_self hNpos.ne']
  · calc ∑ x, |P x - (w x : ℝ) / 2 ^ m| = ∑ x, |(w x : ℝ) / 2 ^ m - P x| :=
          Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
      _ ≤ _ := herr
  · intro F
    unfold avg
    rw [hsamp F, card_bits, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-! ## Part B: the pool's expected loss through a lifted chain on `Option State` -/

section PoolSide

variable {n : ℕ} (M : Pool.P0001.Machine n)

/-- One draw of everything a pool machine needs in a round: the state used, the arm, and the next
state for each of the two possible loss bits. -/
abbrev PX : Type := M.State × Fin n × M.State × M.State

/-- `none` is a pre-start state whose effective state is drawn from `M.init`. -/
noncomputable def eff : Option M.State → PMF M.State
  | none => M.init
  | some s => PMF.pure s

noncomputable def joint1 (s : M.State) : PMF (PX M) :=
  (M.act 0 s).bind fun a => (M.next 0 s a false).bind fun z0 =>
    (M.next 0 s a true).map fun z1 => (s, a, z0, z1)

noncomputable def joint (o : Option M.State) : PMF (PX M) := (eff M o).bind (joint1 M)

def nxt (ℓh : Pool.P0001.LossSeq n) (t : ℕ) (x : PX M) : Option M.State :=
  some (if ℓh t x.2.1 then x.2.2.2 else x.2.2.1)

noncomputable def lifted (ℓh : Pool.P0001.LossSeq n) : ℕ → PMF (Option M.State)
  | 0 => PMF.pure none
  | t + 1 => (lifted ℓh t).bind fun o => (joint M o).map (nxt M ℓh t)

lemma map_const' {α β : Type*} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

lemma bind_pure' {α : Type*} (p : PMF α) : p.bind (fun a => PMF.pure a) = p := PMF.bind_pure p

lemma map_id' {α : Type*} (p : PMF α) : p.map (fun a => a) = p := PMF.map_id p

lemma joint1_map_next (ℓh : Pool.P0001.LossSeq n) (t : ℕ) (s : M.State) :
    (joint1 M s).map (fun x => if ℓh t x.2.1 then x.2.2.2 else x.2.2.1) =
      (M.act 0 s).bind fun a => M.next 0 s a (ℓh t a) := by
  unfold joint1
  rw [PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_bind]
  cases h : ℓh t a
  · simp only [PMF.map_comp, Function.comp_def, h, Bool.false_eq_true, if_false, map_const',
      bind_pure']
  · simp only [PMF.map_comp, Function.comp_def, h, if_true, map_id', PMF.bind_const]

lemma joint1_map_arm (s : M.State) : (joint1 M s).map (fun x => x.2.1) = M.act 0 s := by
  unfold joint1
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (M.act 0 s)]
  congr 1
  funext a
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, map_const', PMF.bind_const]

lemma lifted_eff (hom : M.IsHomogeneous) (ℓh : Pool.P0001.LossSeq n) :
    ∀ t, (lifted M ℓh t).bind (eff M) = M.stateDist ℓh t
  | 0 => by simp [lifted, eff, Pool.P0001.Machine.stateDist, PMF.pure_bind]
  | t + 1 => by
    rw [lifted, PMF.bind_bind]
    have key : ∀ o, ((joint M o).map (nxt M ℓh t)).bind (eff M) =
        (eff M o).bind (fun s => (M.act t s).bind fun a => M.next t s a (ℓh t a)) := by
      intro o
      rw [PMF.bind_map]
      have hc : (eff M ∘ nxt M ℓh t) =
          PMF.pure ∘ (fun x : PX M => if ℓh t x.2.1 then x.2.2.2 else x.2.2.1) := by
        funext x
        simp [nxt, eff]
      rw [hc, PMF.bind_pure_comp, joint, PMF.map_bind]
      congr 1
      funext s
      rw [joint1_map_next, hom.1 t s]
      simp_rw [hom.2 t s]
    simp_rw [key]
    rw [← PMF.bind_bind, lifted_eff hom ℓh t, Pool.P0001.Machine.stateDist]

lemma lifted_arm (hom : M.IsHomogeneous) (ℓh : Pool.P0001.LossSeq n) (t : ℕ) :
    M.armDist ℓh t = (lifted M ℓh t).bind (fun o => (joint M o).map (fun x => x.2.1)) := by
  rw [Pool.P0001.Machine.armDist, ← lifted_eff M hom ℓh t, PMF.bind_bind]
  congr 1
  funext o
  rw [joint, PMF.map_bind]
  congr 1
  funext s
  rw [joint1_map_arm, hom.1 t s]

end PoolSide

/-! ### Real-valued expectations under finite PMFs -/

/-- Expectation of `F` under a PMF on a finite type. -/
noncomputable def E {α : Type*} [Fintype α] (p : PMF α) (F : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * F a

lemma toReal_bind_apply {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum
    (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]

lemma E_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β) (F : β → ℝ) :
    E (p.bind f) F = E p (fun a => E (f a) F) := by
  unfold E
  simp_rw [toReal_bind_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma E_pure {α : Type*} [Fintype α] (a : α) (F : α → ℝ) : E (PMF.pure a) F = F a := by
  unfold E
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma E_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (F : β → ℝ) :
    E (p.map g) F = E p (fun a => F (g a)) := by
  rw [← PMF.bind_pure_comp, E_bind]
  simp only [Function.comp_apply, E_pure]

lemma toReal_sum_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a),
    ← tsum_fintype (L := .unconditional _) (fun a => p a), PMF.tsum_coe, ENNReal.toReal_one]

lemma E_ind {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) (a' : α) :
    E p (fun a => if a = a' then (1 : ℝ) else 0) = (p a').toReal := by
  unfold E
  rw [Finset.sum_eq_single a']
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma bit_eq_toNat (b : Bool) : ((b.toNat : ℕ) : ℝ) = bit b := by
  cases b <;> simp [bit]

lemma bit_nonneg' (b : Bool) : 0 ≤ bit b := by unfold bit; split <;> norm_num

lemma bit_le_one' (b : Bool) : bit b ≤ 1 := by unfold bit; split <;> norm_num

section PoolReal

variable {n : ℕ} (M : Pool.P0001.Machine n)

noncomputable def jointR (o : Option M.State) (x : PX M) : ℝ := ((joint M o) x).toReal

lemma jointR_nonneg (o : Option M.State) (x : PX M) : 0 ≤ jointR M o x := ENNReal.toReal_nonneg

lemma jointR_sum (o : Option M.State) : ∑ x, jointR M o x = 1 := toReal_sum_pmf _

lemma lifted_rec (ℓh : Pool.P0001.LossSeq n) (t : ℕ) (o' : Option M.State) :
    ((lifted M ℓh (t + 1)) o').toReal = ∑ o, ((lifted M ℓh t) o).toReal *
      ∑ x, jointR M o x * (if nxt M ℓh t x = o' then (1 : ℝ) else 0) := by
  rw [← E_ind, lifted, E_bind]
  simp_rw [E_map]
  rfl

lemma pool_expLoss_eq (hom : M.IsHomogeneous) (ℓh : Pool.P0001.LossSeq n) (t : ℕ) :
    M.expLoss ℓh t = ∑ o, ((lifted M ℓh t) o).toReal *
      ∑ x, jointR M o x * bit (ℓh t x.2.1) := by
  have h1 : M.expLoss ℓh t = E (M.armDist ℓh t) (fun a => bit (ℓh t a)) := by
    unfold Pool.P0001.Machine.expLoss E
    simp_rw [bit_eq_toNat]
  rw [h1, lifted_arm M hom, E_bind]
  simp_rw [E_map]
  rfl

end PoolReal

/-! ## Part E: the reference machine that simulates a pool machine with fair coins -/

section Approx

variable {n : ℕ} (M : Pool.P0001.Machine n)

lemma sampData (m : ℕ) (o : Option M.State) :
    ∃ samp : (Fin m → Bool) → PX M, ∃ Q : PX M → ℝ, (∀ x, 0 ≤ Q x) ∧ (∑ x, Q x = 1) ∧
      (∑ x, |jointR M o x - Q x| ≤ 2 * Fintype.card (PX M) / 2 ^ m) ∧
      ∀ F : PX M → ℝ, avg (fun c => F (samp c)) = ∑ x, Q x * F x :=
  exists_sampler (jointR M o) (jointR_nonneg M o) (jointR_sum M o) m

noncomputable def samp (m : ℕ) (o : Option M.State) : (Fin m → Bool) → PX M :=
  Classical.choose (sampData M m o)

noncomputable def Qw (m : ℕ) (o : Option M.State) : PX M → ℝ :=
  Classical.choose (Classical.choose_spec (sampData M m o))

lemma Qw_spec (m : ℕ) (o : Option M.State) :
    (∀ x, 0 ≤ Qw M m o x) ∧ (∑ x, Qw M m o x = 1) ∧
      (∑ x, |jointR M o x - Qw M m o x| ≤ 2 * Fintype.card (PX M) / 2 ^ m) ∧
      ∀ F : PX M → ℝ, avg (fun c => F (samp M m o c)) = ∑ x, Qw M m o x * F x :=
  Classical.choose_spec (Classical.choose_spec (sampData M m o))

/-- The reference machine: state `Option M.State` (`none` = before round 0), `m` fair coins per
round, which it turns into one draw of `(state used, arm, next state if loss 0, next state if
loss 1)` from a dyadic approximation of the pool machine's law. -/
noncomputable def approxMachine (m : ℕ) : Audit1.Machine n where
  State := Option M.State
  init := none
  coinBits := m
  act o c := (samp M m o c).2.1
  upd o c b := some (if b then (samp M m o c).2.2.2 else (samp M m o c).2.2.1)

lemma approx_card (m : ℕ) :
    Fintype.card (approxMachine M m).State = Fintype.card M.State + 1 :=
  Fintype.card_option

/-- Extend a finite loss table to a pool loss sequence (zero losses after round `T`). -/
def extend {T : ℕ} (ℓ : Fin T → Fin n → Bool) : Pool.P0001.LossSeq n :=
  fun t i => if h : t < T then ℓ ⟨t, h⟩ i else false

lemma extend_fin {T : ℕ} (ℓ : Fin T → Fin n → Bool) (t : Fin T) (i : Fin n) :
    extend ℓ t i = ℓ t i := by
  simp [extend, t.isLt]

lemma approx_mu_rec {T : ℕ} (m : ℕ) (ℓ : Fin T → Fin n → Bool) (t : ℕ) (ht : t < T)
    (o' : Option M.State) :
    mu (approxMachine M m) ℓ (t + 1) o' = ∑ o : Option M.State, mu (approxMachine M m) ℓ t o *
      ∑ x, Qw M m o x * (if nxt M (extend ℓ) t x = o' then (1 : ℝ) else 0) := by
  simp only [mu, dif_pos ht]
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  rw [← (Qw_spec M m o).2.2.2 (fun x => if nxt M (extend ℓ) t x = o' then (1 : ℝ) else 0)]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  refine if_congr ?_ rfl rfl
  simp [approxMachine, nxt, extend, ht]

lemma approx_expLoss {T : ℕ} (m : ℕ) (ℓ : Fin T → Fin n → Bool) :
    (approxMachine M m).expLoss ℓ = ∑ t ∈ Finset.range T, ∑ o : Option M.State,
      mu (approxMachine M m) ℓ t o * ∑ x, Qw M m o x * bit (extend ℓ t x.2.1) := by
  rw [expLoss_eq, ← Fin.sum_univ_eq_sum_range
    (fun t => ∑ o : Option M.State, mu (approxMachine M m) ℓ t o *
      ∑ x, Qw M m o x * bit (extend ℓ t x.2.1)) T]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun o _ => ?_
  congr 1
  rw [← (Qw_spec M m o).2.2.2 (fun x => bit (extend ℓ t x.2.1))]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [approxMachine, extend_fin]

lemma cumLoss_extend {T : ℕ} (ℓ : Fin T → Fin n → Bool) (i : Fin n) :
    Pool.P0001.cumLoss (extend ℓ) T i = armLoss ℓ i := by
  unfold Pool.P0001.cumLoss armLoss
  rw [← Fin.sum_univ_eq_sum_range (fun t => (((extend ℓ t i).toNat : ℕ) : ℝ)) T]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [extend_fin, bit_eq_toNat]

lemma bestLoss_extend {T : ℕ} (ℓ : Fin T → Fin n → Bool) :
    Pool.P0001.bestLoss (extend ℓ) T = bestLoss ℓ := by
  unfold Pool.P0001.bestLoss bestLoss
  simp_rw [cumLoss_extend]

/-- **Key simulation bound.** With enough coins, the reference machine's regret exceeds the pool
machine's by at most `1`. -/
theorem approx_regret (hom : M.IsHomogeneous) {T : ℕ} (ℓ : Fin T → Fin n → Bool) :
    (approxMachine M (2 * Fintype.card (PX M) * T * T)).regret ℓ ≤
      Pool.P0001.regret M (extend ℓ) T + 1 := by
  set m := 2 * Fintype.card (PX M) * T * T with hm
  set ε : ℝ := 2 * Fintype.card (PX M) / 2 ^ m with hε
  have hNpos : (0 : ℝ) < 2 ^ m := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hpert := perturb (O := Option M.State) (X := PX M) T (jointR M) (Qw M m)
    (jointR_nonneg M) (jointR_sum M) (fun o => (Qw_spec M m o).1) (fun o => (Qw_spec M m o).2.1)
    ε hε0 (fun o => (Qw_spec M m o).2.2.1) (nxt M (extend ℓ)) (fun t x => bit (extend ℓ t x.2.1))
    (fun t x => bit_nonneg' _) (fun t x => bit_le_one' _)
    (fun t o => ((lifted M (extend ℓ) t) o).toReal) (mu (approxMachine M m) ℓ)
    (by
      intro o
      simp only [lifted, mu, PMF.pure_apply]
      split_ifs <;> simp_all [approxMachine])
    (by intro o; simp only [mu]; split_ifs <;> norm_num)
    (by simp [mu, approxMachine])
    (fun t _ o' => lifted_rec M (extend ℓ) t o')
    (fun t ht o' => approx_mu_rec M m ℓ t ht o')
  have hTT : (T : ℝ) * T * ε ≤ 1 := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    have hlt' : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast hlt.le
    rw [hε, hm] at *
    rw [show (T : ℝ) * T * (2 * Fintype.card (PX M) / 2 ^ (2 * Fintype.card (PX M) * T * T)) =
      ((2 * Fintype.card (PX M) * T * T : ℕ) : ℝ) / 2 ^ (2 * Fintype.card (PX M) * T * T) by
        push_cast; ring]
    rw [div_le_one hNpos]
    exact hlt'
  rw [← approx_expLoss M m ℓ] at hpert
  have hpool : ∑ t ∈ Finset.range T, M.expLoss (extend ℓ) t =
      ∑ t ∈ Finset.range T, ∑ o, ((lifted M (extend ℓ) t) o).toReal *
        ∑ x, jointR M o x * bit (extend ℓ t x.2.1) :=
    Finset.sum_congr rfl fun t _ => pool_expLoss_eq M hom (extend ℓ) t
  rw [← hpool] at hpert
  unfold Machine.regret Pool.P0001.regret
  rw [bestLoss_extend]
  have := (abs_le.1 hpert).2
  linarith

end Approx

/-! ## Part F: the transfer theorem -/

/-- The one-state machine on one arm. -/
def oneArm : Machine 1 where
  State := Unit
  init := ()
  coinBits := 0
  act := fun _ _ => 0
  upd := fun _ _ _ => ()

lemma oneArm_regret {T : ℕ} (ℓ : Fin T → Fin 1 → Bool) : oneArm.regret ℓ = 0 := by
  have hpath : ∀ ω, oneArm.pathLoss ℓ ω = armLoss ℓ 0 := by
    intro ω
    rfl
  have hZ := card_seq_pos (T := T) oneArm
  have hexp : oneArm.expLoss ℓ = armLoss ℓ 0 := by
    unfold Machine.expLoss
    simp only [hpath, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have : Nonempty (Fin 1) := ⟨0⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin 1 => armLoss ℓ i)
  have hbest : bestLoss ℓ = armLoss ℓ 0 := by
    unfold bestLoss
    rw [← hi, Subsingleton.elim i 0]
  unfold Machine.regret
  rw [hexp, hbest, sub_self]

lemma one_le_log_nT {n T : ℕ} (hn : 2 ≤ n) (hnT : n ≤ T) : 1 ≤ Real.log ((n : ℝ) * T) := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) * T := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (2 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
    nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- **Transfer.** The pool's positive target implies the audit's (v2) reference target. -/
theorem transfer : Pool.P0001.MinimaxPolylogAchievable → Audit1.Target := by
  rintro ⟨F, hhom, ⟨C, k, hmem⟩, ⟨C', k', hreg⟩⟩
  refine ⟨|C| + 1, k + 1, by positivity, by omega, |C'| + 1, k', ?_⟩
  intro n T hn hnT
  by_cases h1 : n = 1
  · subst h1
    refine ⟨oneArm, ?_, fun ℓ => ?_⟩
    · have hcard : Fintype.card oneArm.State = 1 := rfl
      rw [hcard]
      simp only [Nat.cast_one, Real.logb_one]
      have hlog0 : 0 ≤ Real.log ((1 : ℝ) * (T : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hnT
        simpa using this)
      exact mul_nonneg (by positivity) (pow_nonneg hlog0 _)
    · rw [oneArm_regret]
      have hlog : 0 ≤ Real.log ((1 : ℕ) * (T : ℝ)) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ T := by exact_mod_cast hnT
        simpa using this)
      have : 0 ≤ (|C'| + 1) * Real.sqrt ((1 : ℕ) * (T : ℝ)) := by positivity
      exact mul_nonneg this (pow_nonneg hlog _)
  · have hn2 : 2 ≤ n := by omega
    set M := F n T hn with hM
    refine ⟨approxMachine M (2 * Fintype.card (PX M) * T * T), ?_, fun ℓ => ?_⟩
    · -- memory
      have hL := one_le_log_nT hn2 hnT
      set L := Real.log ((n : ℝ) * T) with hLdef
      have hmemM : Real.logb 2 (Fintype.card M.State) ≤ C * L ^ k := hmem n T hn hnT
      have hcard_pos : (1 : ℝ) ≤ Fintype.card M.State := by
        obtain ⟨s, -⟩ := M.init.support_nonempty
        have : 0 < Fintype.card M.State := Fintype.card_pos_iff.2 ⟨s⟩
        exact_mod_cast this
      have hlog2 : Real.logb 2 (Fintype.card (approxMachine M (2 * Fintype.card (PX M) * T * T)).State)
          ≤ 1 + Real.logb 2 (Fintype.card M.State) := by
        rw [approx_card]
        push_cast
        calc Real.logb 2 ((Fintype.card M.State : ℝ) + 1)
            ≤ Real.logb 2 (2 * Fintype.card M.State) :=
              Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
          _ = 1 + Real.logb 2 (Fintype.card M.State) := by
              rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      have hpow1 : 1 ≤ L ^ (k + 1) := one_le_pow₀ hL
      have hpow2 : L ^ k ≤ L ^ (k + 1) := pow_le_pow_right₀ hL (by omega)
      have hpow0 : 0 ≤ L ^ k := pow_nonneg (by linarith) _
      have hCk : C * L ^ k ≤ |C| * L ^ (k + 1) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) hpow0).trans
          (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg C))
      calc _ ≤ 1 + Real.logb 2 (Fintype.card M.State) := hlog2
        _ ≤ 1 + C * L ^ k := by linarith
        _ ≤ (|C| + 1) * L ^ (k + 1) := by nlinarith
    · -- regret
      have hL := one_le_log_nT hn2 hnT
      have hsim := approx_regret M (hhom n T hn) ℓ
      have hR : Pool.P0001.regret M (extend ℓ) T ≤
          C' * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k' := hreg n T hn hnT (extend ℓ)
      have hS : 1 ≤ Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k' := by
        have hsq : 1 ≤ Real.sqrt ((n : ℝ) * T) := by
          rw [Real.one_le_sqrt]
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans hn hnT)
          nlinarith
        have hpw : 1 ≤ Real.log ((n : ℝ) * T) ^ k' := one_le_pow₀ hL
        nlinarith
      have hC'S : C' * (Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k') ≤
          |C'| * (Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k') :=
        mul_le_mul_of_nonneg_right (le_abs_self C') (by linarith)
      calc (approxMachine M (2 * Fintype.card (PX M) * T * T)).regret ℓ
          ≤ Pool.P0001.regret M (extend ℓ) T + 1 := hsim
        _ ≤ C' * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k' + 1 := by linarith
        _ ≤ (|C'| + 1) * Real.sqrt ((n : ℝ) * T) * Real.log ((n : ℝ) * T) ^ k' := by
          rw [mul_assoc, mul_assoc]
          nlinarith [hC'S, hS]

/-- **Main consequence.** The pool's final theorem gives the audit's (v2) reference target. -/
theorem audit_target_holds : Audit1.Target := transfer Pool.P0294.main

/-! ## Part G: the converse, `Audit1.Target → Pool.P0001.MinimaxPolylogAchievable` -/

section Converse

open scoped ENNReal

/-- The uniform law on a finite nonempty type. -/
noncomputable def unif (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  PMF.ofFintype (fun _ => ((Fintype.card X : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

lemma E_unif {X : Type*} [Fintype X] [Nonempty X] (F : X → ℝ) : E (unif X) F = avg F := by
  unfold E avg unif
  simp only [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

variable {n : ℕ}

/-- A reference machine as a pool machine: same states; the arm law is the push-forward of the
round's coins; the transition law is the update conditioned on the pulled arm. -/
@[reducible] noncomputable def toPool (M : Machine n) : Pool.P0001.Machine n where
  State := M.State
  fintypeState := M.fin
  init := PMF.pure M.init
  act _ s := (unif M.Coins).map (M.act s)
  next _ s a b :=
    if h : ∃ c, M.act s c = a then
      haveI : Nonempty {c : M.Coins // M.act s c = a} := ⟨⟨h.choose, h.choose_spec⟩⟩
      (unif {c : M.Coins // M.act s c = a}).map (fun c => M.upd s c.1 b)
    else PMF.pure s

lemma toPool_hom (M : Machine n) : (toPool M).IsHomogeneous :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma toPool_memBits (M : Machine n) :
    (toPool M).memBits = Real.logb 2 (Fintype.card M.State) := rfl

lemma toPool_act_E (M : Machine n) (t : ℕ) (s : M.State) (H : Fin n → ℝ) :
    E ((toPool M).act t s) H = avg (fun c : M.Coins => H (M.act s c)) := by
  show E ((unif M.Coins).map (M.act s)) H = _
  rw [E_map, E_unif]

lemma toPool_next_E (M : Machine n) (t : ℕ) (s : M.State) (a : Fin n) (b : Bool)
    (h : ∃ c, M.act s c = a) (G : M.State → ℝ) :
    E (α := M.State) ((toPool M).next t s a b) G =
      (∑ c ∈ Finset.univ.filter (fun c => M.act s c = a), G (M.upd s c b)) /
        ((Finset.univ.filter (fun c => M.act s c = a)).card : ℝ) := by
  have : Nonempty {c : M.Coins // M.act s c = a} := ⟨⟨h.choose, h.choose_spec⟩⟩
  have hdef : (toPool M).next t s a b =
      (unif {c : M.Coins // M.act s c = a}).map (fun c => M.upd s c.1 b) := by
    simp only [toPool, dif_pos h]
  rw [hdef, E_map, E_unif]
  unfold avg
  congr 1
  · exact (Finset.sum_subtype (p := fun c => M.act s c = a) _ (fun x => by simp)
      (fun c => G (M.upd s c b))).symm
  · exact_mod_cast Fintype.card_subtype _

/-- Grouping coins by the arm they select. -/
lemma fiber_sum {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A] (f : C → A)
    (g : C → A → ℝ) :
    ∑ c, (∑ c' ∈ Finset.univ.filter (fun c' => f c' = f c), g c' (f c)) /
      ((Finset.univ.filter (fun c' => f c' = f c)).card : ℝ) = ∑ c, g c (f c) := by
  let Φ : A → ℝ := fun a => (∑ c' ∈ Finset.univ.filter (fun c' => f c' = a), g c' a) /
    ((Finset.univ.filter (fun c' => f c' = a)).card : ℝ)
  show ∑ c, Φ (f c) = _
  rw [← Finset.sum_fiberwise Finset.univ f (fun c => Φ (f c)),
    ← Finset.sum_fiberwise Finset.univ f (fun c => g c (f c))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ c ∈ Finset.univ.filter (fun c => f c = a), Φ (f c) = Φ a :=
    fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  have h2 : ∀ c ∈ Finset.univ.filter (fun c => f c = a), g c (f c) = g c a :=
    fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  by_cases h0 : (Finset.univ.filter (fun c => f c = a)).card = 0
  · rw [Finset.card_eq_zero] at h0
    simp [h0]
  · have : ((Finset.univ.filter (fun c => f c = a)).card : ℝ) ≠ 0 := by exact_mod_cast h0
    simp only [Φ]
    field_simp

/-- One round of the pool machine `toPool M` has the same law as one round of `M`. -/
lemma toPool_round_E (M : Machine n) (t : ℕ) (s : M.State) (ℓt : Fin n → Bool)
    (G : M.State → ℝ) :
    E (α := M.State) (((toPool M).act t s).bind fun a => (toPool M).next t s a (ℓt a)) G =
      avg (fun c : M.Coins => G (M.upd s c (ℓt (M.act s c)))) := by
  rw [E_bind, toPool_act_E M t s]
  unfold avg
  congr 1
  rw [← fiber_sum (M.act s) (fun c a => G (M.upd s c (ℓt a)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact toPool_next_E M t s (M.act s c) (ℓt (M.act s c)) ⟨c, rfl⟩ G

lemma toPool_stateDist (M : Machine n) (T : ℕ) (ℓh : Pool.P0001.LossSeq n) :
    ∀ t, t ≤ T → ∀ s : M.State,
      ((toPool M).stateDist ℓh t s).toReal = mu (T := T) M (fun t i => ℓh t i) t s := by
  intro t
  induction t with
  | zero =>
    intro _ s
    show ((PMF.pure M.init) s).toReal = _
    rw [PMF.pure_apply]
    simp only [mu]
    by_cases hs : s = M.init <;> simp [hs]
  | succ t ih =>
    intro ht s'
    have htT : t < T := by omega
    rw [Pool.P0001.Machine.stateDist, toReal_bind_apply]
    simp only [mu, dif_pos htT]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih (by omega) s]
    congr 1
    rw [← E_ind (α := M.State), toPool_round_E M t s (ℓh t)]

lemma toPool_expLoss (M : Machine n) (T : ℕ) (ℓh : Pool.P0001.LossSeq n) (t : ℕ) (ht : t ≤ T) :
    (toPool M).expLoss ℓh t = ∑ s : M.State, mu (T := T) M (fun t i => ℓh t i) t s *
      avg (fun c : M.Coins => bit (ℓh t (M.act s c))) := by
  have h1 : (toPool M).expLoss ℓh t = E ((toPool M).armDist ℓh t) (fun a => bit (ℓh t a)) := by
    unfold Pool.P0001.Machine.expLoss E
    simp_rw [bit_eq_toNat]
  rw [h1, Pool.P0001.Machine.armDist, E_bind]
  unfold E
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toPool_stateDist M T ℓh t ht s]
  congr 1
  exact toPool_act_E M t s _

lemma toPool_regret (M : Machine n) (T : ℕ) (ℓh : Pool.P0001.LossSeq n) :
    Pool.P0001.regret (toPool M) ℓh T = M.regret (T := T) (fun t i => ℓh t i) := by
  unfold Pool.P0001.regret Machine.regret
  congr 1
  · rw [expLoss_eq, ← Fin.sum_univ_eq_sum_range (fun t => (toPool M).expLoss ℓh t) T]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact toPool_expLoss M T ℓh t t.isLt.le
  · unfold Pool.P0001.bestLoss bestLoss
    congr 1
    funext i
    unfold Pool.P0001.cumLoss armLoss
    rw [← Fin.sum_univ_eq_sum_range (fun t => (((ℓh t i).toNat : ℕ) : ℝ)) T]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [bit_eq_toNat]

/-- A one-state machine on `n ≥ 1` arms (used only for `n > T`, which the targets ignore). -/
def constM (n : ℕ) (hn : 1 ≤ n) : Machine n where
  State := Unit
  init := ()
  coinBits := 0
  act := fun _ _ => ⟨0, hn⟩
  upd := fun _ _ _ => ()

/-- **Converse.** The audit's (v2) reference target implies the pool's positive target. -/
theorem converse : Audit1.Target → Pool.P0001.MinimaxPolylogAchievable := by
  rintro ⟨C, k, -, -, D, j, h⟩
  choose M hM using h
  refine ⟨fun n T hn => if hnT : n ≤ T then toPool (M n T hn hnT) else toPool (constM n hn),
    ?_, ⟨C, k, ?_⟩, ⟨D, j, ?_⟩⟩
  · intro n T hn
    dsimp only
    split
    · exact toPool_hom _
    · exact toPool_hom _
  · intro n T hn hnT
    dsimp only
    rw [dif_pos hnT, toPool_memBits]
    exact (hM n T hn hnT).1
  · intro n T hn hnT ℓh
    dsimp only
    rw [dif_pos hnT, toPool_regret]
    exact (hM n T hn hnT).2 _

/-- **Equivalence.** The pool's positive target and the audit's (v2) reference target are
equivalent. -/
theorem target_iff : Pool.P0001.MinimaxPolylogAchievable ↔ Audit1.Target :=
  ⟨transfer, converse⟩

end Converse

end Audit1T

#print axioms Audit1T.converse
#print axioms Audit1T.target_iff
#print axioms Audit1T.transfer
#print axioms Audit1T.audit_target_holds
