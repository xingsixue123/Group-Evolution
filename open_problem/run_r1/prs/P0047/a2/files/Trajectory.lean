import Pool.P0047.IX

/-!
# IX concentration for an arbitrary machine, via a finite trajectory ghost

`ix_concentration` asks for a process `Z` that is a function of the state and that increases by exactly the
IX increment along every reachable transition. For `T ≥ 2` a general machine's state does not determine the
running IX sum. Here we meet that hypothesis for **every** machine `M` and **every** horizon `T`.

We augment `M` (with P0023's `augment`) by a finite ghost `trajGhost M T = Fin T → Option (M.State × Fin n)`.
At round `t < T` the ghost records the pair (state at round `t`, arm pulled at round `t`). The augmented machine
has the same arm law and the same regret as `M` (P0023's `augment_armDist` and `augment_regret`). On it, the
running IX sum `ixSum` is a function of the state, and `ix_concentration` applies.

* `trajGhost`, `trajNext`, `trajMachine`: the ghost type, its update and the augmented machine.
* `ixSum M ℓ γ i T t p`: `Σ_{r < t} 2γ(ℓ̂_r(i) − ℓ_r(i))`, read from the recorded trajectory.
* `ix_concentration_traj`: for every machine, every loss sequence, every arm `i`, every horizon `T`, and
  `γ, δ > 0`, the law of the state of the augmented machine at round `T` gives
  `P(ixSum T ≥ log(1/δ)) ≤ δ`. That is, `P(Σ_{t<T}(ℓ̂_t(i) − ℓ_t(i)) ≥ log(1/δ)/(2γ)) ≤ δ`.

This is still one fixed horizon `T` and one arm `i`. Bounds that hold simultaneously for all `t ≤ T`, or for
several arms, need a union bound, which is not provided here.
-/

open Real Finset Pool.P0001 Pool.P0012 Pool.P0023
open scoped ENNReal

namespace Pool.P0047

variable {n : ℕ}

/-- The ghost: for each round `r < T`, the recorded (state, pulled arm), or `none` if not yet recorded. -/
abbrev trajGhost (M : Machine n) (T : ℕ) : Type := Fin T → Option (M.State × Fin n)

/-- Ghost update at round `t`: record `(s, a)` in slot `t` (if `t < T`); other slots are unchanged. -/
def trajNext (M : Machine n) (T : ℕ) :
    ℕ → M.State → trajGhost M T → Fin n → Bool → M.State → trajGhost M T :=
  fun t s g a _ _ => fun r => if r.val = t then some (s, a) else g r

/-- `M` augmented with the trajectory ghost, started empty. -/
noncomputable def trajMachine (M : Machine n) (T : ℕ) : Machine n :=
  augment M (trajGhost M T) (fun _ => none) (trajNext M T)

/-- The IX increment contributed by a recorded slot (zero for an empty slot). -/
noncomputable def slotIncr (M : Machine n) (ℓ : LossSeq n) (γ : ℝ) (i : Fin n) (r : ℕ)
    (o : Option (M.State × Fin n)) : ℝ :=
  match o with
  | none => 0
  | some q => ixIncr M ℓ γ i r q.1 q.2

/-- The running IX sum of arm `i` over the rounds `r < t`, read from the trajectory ghost. -/
noncomputable def ixSum (M : Machine n) (ℓ : LossSeq n) (γ : ℝ) (i : Fin n) (T : ℕ) (t : ℕ)
    (p : (trajMachine M T).State) : ℝ :=
  ∑ r : Fin T, if r.val < t then slotIncr M ℓ γ i r.val (p.2 r) else 0

lemma trajMachine_act (M : Machine n) (T t : ℕ) (p : (trajMachine M T).State) :
    (trajMachine M T).act t p = M.act t p.1 := rfl

lemma ixIncr_trajMachine (M : Machine n) (ℓ : LossSeq n) (γ : ℝ) (i : Fin n) (T t : ℕ)
    (p : (trajMachine M T).State) (a : Fin n) :
    ixIncr (trajMachine M T) ℓ γ i t p a = ixIncr M ℓ γ i t p.1 a := rfl

/-- A transition of positive probability of the augmented machine writes the ghost by `trajNext`. -/
lemma trajMachine_next_ghost (M : Machine n) (T t : ℕ) (p : (trajMachine M T).State) (a : Fin n) (b : Bool)
    (p' : (trajMachine M T).State) (h : (trajMachine M T).next t p a b p' ≠ 0) :
    p'.2 = trajNext M T t p.1 p.2 a b p'.1 := by
  have hmem : p' ∈ ((M.next t p.1 a b).map
      fun s' => (s', trajNext M T t p.1 p.2 a b s')).support := (PMF.mem_support_iff _ _).mpr h
  rw [PMF.support_map] at hmem
  obtain ⟨s', _, hs'⟩ := hmem
  rw [← hs']

/-- One round of `ixSum`: going from `t` to `t + 1 ≤ T` adds the IX increment of the pulled arm. -/
lemma ixSum_succ (M : Machine n) (ℓ : LossSeq n) (γ : ℝ) (i : Fin n) (T t : ℕ) (ht : t < T)
    (p : (trajMachine M T).State) (a : Fin n) (b : Bool) (s' : M.State) :
    ixSum M ℓ γ i T (t + 1) (s', trajNext M T t p.1 p.2 a b s') =
      ixSum M ℓ γ i T t p + ixIncr M ℓ γ i t p.1 a := by
  unfold ixSum
  have hsplit : ∀ r : Fin T,
      (if r.val < t + 1 then slotIncr M ℓ γ i r.val (trajNext M T t p.1 p.2 a b s' r) else 0) =
        (if r.val < t then slotIncr M ℓ γ i r.val (p.2 r) else 0) +
          (if r.val = t then ixIncr M ℓ γ i t p.1 a else 0) := by
    intro r
    unfold trajNext
    by_cases hrt : r.val = t
    · simp only [hrt, lt_add_one, ite_true, lt_irrefl, ite_false, zero_add]
      rfl
    · have hne : r.val ≠ t := hrt
      by_cases hlt : r.val < t
      · have : r.val < t + 1 := by omega
        simp only [this, hlt, hne, ite_true, ite_false, add_zero]
      · have : ¬ r.val < t + 1 := by omega
        simp only [this, hlt, hne, ite_false, add_zero]
  rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin T)]
  · simp
  · intro r _ hr
    have : r.val ≠ t := fun h => hr (Fin.ext h)
    simp [this]
  · simp

/-- **IX concentration for every machine.** For any machine `M`, loss sequence `ℓ`, arm `i`, horizon `T`,
`γ > 0` and `δ > 0`, under the law at round `T` of `M` augmented with the trajectory ghost (same arm law and
same regret as `M`), `P(Σ_{t<T} 2γ(ℓ̂_t(i) − ℓ_t(i)) ≥ log(1/δ)) ≤ δ`. -/
theorem ix_concentration_traj (M : Machine n) (ℓ : LossSeq n) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (i : Fin n) (T : ℕ) :
    probGe (trajMachine M T) ℓ T (ixSum M ℓ γ i T T) (log (1 / δ)) ≤ δ := by
  refine ix_concentration (trajMachine M T) ℓ hγ hδ i (ixSum M ℓ γ i T) ?_ ?_
  · intro s _
    simp [ixSum]
  · intro t ht p _ a p' _ hn
    have hg := trajMachine_next_ghost M T t p a (ℓ t a) p' hn
    have hp' : p' = (p'.1, trajNext M T t p.1 p.2 a (ℓ t a) p'.1) := Prod.ext rfl hg
    rw [hp', ixSum_succ M ℓ γ i T t ht p a (ℓ t a) p'.1, ixIncr_trajMachine]

/-- The augmented machine has the same arm law as `M` at every round (so the same process of pulls). -/
theorem trajMachine_armDist (M : Machine n) (T : ℕ) (ℓ : LossSeq n) (t : ℕ) :
    (trajMachine M T).armDist ℓ t = M.armDist ℓ t :=
  augment_armDist M _ _ _ ℓ t

/-- The augmented machine has the same regret as `M`. -/
theorem trajMachine_regret (M : Machine n) (T : ℕ) (ℓ : LossSeq n) (T' : ℕ) :
    regret (trajMachine M T) ℓ T' = regret M ℓ T' :=
  augment_regret M _ _ _ ℓ T'

end Pool.P0047
