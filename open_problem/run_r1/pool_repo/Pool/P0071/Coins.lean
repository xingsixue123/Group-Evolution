import Pool.P0061.Process
import Pool.P0062.Slots
import Pool.P0048.Forced
import Pool.P0063.GoodRunProb

/-!
# One-level K-query pool baseline, regret side (1/2): actual-run certificates and the coin model

* `cover_of_drop'`, `cert_actual`: in any run, a copy dropped by the merges of epoch `a` was covered by a filter of
  start-pool copies, so a learner within `Rh` of the start pool loses at most `θ + len·Rh` against it on
  `[E c, a+1)` (no passivity needed: an evicted copy is never in that iteration's filter).
* `exists_first_drop`: the epoch at which a copy leaves the pools.
* The coin model: copies `Copy n NE = Fin (NE*n)` (`cp a i`, entry epoch `ent`), and P0063's coin array uncurried,
  `J = Slot × Copy` (`ωsOf`, `φOf` are P0063's readings). The opportunity of a copy (`Sopp`, `vopp`): its sampling
  bit `true` and its filter bits `false` in its P0062 clock slots. `passive_force`: in the forced run it is
  passive (P0052 `PassiveRun`); `agreeOff_ωs`, `agreeOff_φ`: forcing changes no other copy's coins.
-/

open Finset Pool.P0030 Pool.P0034 Pool.P0042 Pool.P0052 Pool.P0061 Pool.P0062 Pool.P0048

namespace Pool.P0071



variable {ι : Type*} [LinearOrder ι] [Fintype ι] (E : ι → ℕ) (C : ι → ℕ → ℝ) (θ : ℝ) (R K : ℕ)
  (lev : ℕ → ℕ)

/-- A copy evicted by `m` merge iterations was covered at some iteration by a filter subset of the input not
containing it (no passivity needed: an evicted copy is never in that iteration's filter). -/
theorem cover_of_evicted' (t : ℕ) (c : ι) :
    ∀ (m : ℕ) (φ : Fin m → ι → Bool) (Q : Finset ι), c ∈ Q →
      c ∉ iter (mstep E C t θ R) Q m φ →
      ∃ F : Finset ι, F ⊆ Q ∧ c ∉ F ∧ Covered E C t θ F c R := by
  classical
  intro m
  induction m with
  | zero => intro φ Q hc hn; exact absurd hc hn
  | succ m ih =>
    intro φ Q hc hn
    by_cases hin : c ∈ iter (mstep E C t θ R) Q m (Fin.init φ)
    · simp only [iter] at hn
      set Q' := iter (mstep E C t θ R) Q m (Fin.init φ)
      have hQ' : Q' ⊆ Q := iter_sub (mstep E C t θ R) Q (mstep_sub E C t θ R) m _
      unfold mstep filterRound at hn
      simp only [mem_union, mem_filter, not_or, not_and, not_not] at hn
      refine ⟨Fof Q' (φ (Fin.last m)), fun x hx => hQ' (mem_filter.1 hx).1, hn.2, hn.1 hin⟩
    · exact ih (Fin.init φ) Q hc hin

/-- **Eviction certificate in the actual run.** A copy in the start pool of epoch `a` and in no sub-pool after
epoch `a` is covered at time `a + 1` by a filter set of start-pool copies not containing it. -/
theorem cover_of_drop' {ωs : ι → Bool} {φ : ℕ → ℕ → Fin K → ι → Bool} {a : ℕ} {c : ι}
    (hin : InP (startPool E C θ R K lev ωs φ a) c) (hout : ¬ InP (pools E C θ R K lev ωs φ (a + 1)) c) :
    ∃ F : Finset ι, (∀ f ∈ F, InP (startPool E C θ R K lev ωs φ a) f) ∧ c ∉ F ∧
      Covered E C (a + 1) θ F c R := by
  classical
  obtain ⟨ℓ, hℓ, h1, h2⟩ := exists_drop (fun m => InP (beforeMerge E C θ R K lev ωs φ a m) c) hin
    (lev a + 1) hout
  rw [beforeMerge_succ] at h2
  set P := beforeMerge E C θ R K lev ωs φ a ℓ with hP
  have hQ : c ∈ P (ℓ + 1) ∪ P ℓ := by
    obtain ⟨j, hj⟩ := h1
    by_cases hj1 : j = ℓ
    · subst hj1; exact mem_union_right _ hj
    by_cases hj2 : j = ℓ + 1
    · subst hj2; exact mem_union_left _ hj
    exfalso; apply h2; refine ⟨j, ?_⟩
    unfold mergeOne
    rw [Function.update_of_ne hj1, Function.update_of_ne hj2]; exact hj
  have hev : c ∉ iter (mstep E C (a + 1) θ R) (P (ℓ + 1) ∪ P ℓ) K (φ a ℓ) := by
    intro hc; apply h2; refine ⟨ℓ + 1, ?_⟩
    unfold mergeOne
    rw [Function.update_of_ne (by omega), Function.update_self]; exact hc
  obtain ⟨F, hFQ, hcF, hcov⟩ := cover_of_evicted' E C θ R (a + 1) c K (φ a ℓ) _ hQ hev
  refine ⟨F, fun f hf => ?_, hcF, hcov⟩
  rcases mem_union.1 (hFQ hf) with h3 | h3
  · exact inP_beforeMerge E C θ R K lev ℓ ⟨ℓ + 1, h3⟩
  · exact inP_beforeMerge E C θ R K lev ℓ ⟨ℓ, h3⟩

/-- **Actual-run certificate.** -/
theorem cert_actual (ep : ℕ → ι → ℝ) (A : ℕ → ℝ) (Rh : ℝ) {ωs : ι → Bool} {φ : ℕ → ℕ → Fin K → ι → Bool}
    {a : ℕ} {c : ι}
    (hin : InP (startPool E (cumL ep) θ R K lev ωs φ a) c)
    (hout : ¬ InP (pools E (cumL ep) θ R K lev ωs φ (a + 1)) c)
    (hA : ∀ u f, InP (startPool E (cumL ep) θ R K lev ωs φ u) f → A u ≤ ep u f + Rh) :
    E c ≤ a + 1 ∧ ∑ u ∈ Ico (E c) (a + 1), A u ≤
      ∑ u ∈ Ico (E c) (a + 1), ep u c + θ + ((a + 1 - E c : ℕ) : ℝ) * Rh := by
  classical
  obtain ⟨F, hF, hcF, ch, -, hchF, hok, hcov⟩ := cover_of_drop' E (cumL ep) θ R K lev hin hout
  have hEc : E c ≤ a + 1 := Pool.P0041.chain_le_t E (a + 1) ch (E c) hok
  refine ⟨hEc, ?_⟩
  have hpres : ∀ f ∈ ch, ∀ u, E f ≤ u → u < a + 1 → A u ≤ ep u f + Rh := by
    intro f hf u hfu hua
    exact hA u f (inP_interval E (cumL ep) θ R K lev (a - E f) a rfl (hF f (hchF f hf)) u hfu (by omega))
  have h1 := sum_le_pieceSum E ep A Rh (a + 1) ch (E c) hok hpres
  rw [Lint_cumL ep c hEc] at hcov
  linarith

/-- First drop: a copy in the start pool of epoch `a` that is in no sub-pool after epoch `b` (`a ≤ b`) is dropped at
some epoch `a' ∈ [a, b]`: present in the start pool of `a'`, absent after it. -/
theorem exists_first_drop {ωs : ι → Bool} {φ : ℕ → ℕ → Fin K → ι → Bool} {c : ι} {a : ℕ}
    (hin : InP (startPool E C θ R K lev ωs φ a) c) :
    ∀ d, ¬ InP (pools E C θ R K lev ωs φ (a + d + 1)) c →
      ∃ a', a ≤ a' ∧ a' ≤ a + d ∧ InP (startPool E C θ R K lev ωs φ a') c ∧
        ¬ InP (pools E C θ R K lev ωs φ (a' + 1)) c := by
  intro d
  induction d with
  | zero => intro h; exact ⟨a, le_rfl, by omega, hin, by simpa using h⟩
  | succ d ih =>
    intro h
    by_cases hd : InP (pools E C θ R K lev ωs φ (a + d + 1)) c
    · refine ⟨a + d + 1, by omega, by omega, ?_, by simpa [add_assoc] using h⟩
      obtain ⟨j, hj⟩ := hd
      have hE := ((Pool.P0062.mem_level E C θ R K lev (ωs := ωs) (φ := φ) (c := c) (a + d + 1)).1 j hj).1
      refine ⟨j, ?_⟩
      simp only [startPool, beforeMerge]
      by_cases hj0 : j = 0
      · subst hj0; rw [Function.update_self]; exact mem_union_left _ hj
      · rw [Function.update_of_ne hj0]; exact hj
    · obtain ⟨a', h1, h2, h3, h4⟩ := ih hd
      exact ⟨a', h1, by omega, h3, h4⟩




variable (n NE L K : ℕ)

/-- Copies: `(entry epoch a, arm i)` encoded as `a * n + i`. -/
abbrev Copy := Fin (NE * n)

/-- Entry epoch of a copy. -/
def ent (c : Copy n NE) : ℕ := c.val / n

/-- The copy of arm `i` entering at epoch `a`. -/
def cp {n NE : ℕ} (a : Fin NE) (i : Fin n) : Copy n NE :=
  ⟨a.val * n + i.val, by
    have : a.val * n + i.val < (a.val + 1) * n := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right n (by omega))⟩

theorem ent_cp {a : Fin NE} {i : Fin n} : ent n NE (cp a i) = a.val := by
  unfold ent cp
  simp only
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Fin.pos i), Nat.div_eq_of_lt i.isLt, zero_add]

theorem cp_injective_left {i : Fin n} : Function.Injective (fun a : Fin NE => cp a i) := by
  intro a b h
  have := congrArg (ent n NE) h
  simp only [ent_cp] at this
  exact Fin.ext this

theorem ent_mono : Monotone (ent n NE) := fun _ _ h => Nat.div_le_div_right (Fin.le_def.1 h)

/-- Coin index (uncurried P0063 array): `(slot, copy)`. -/
abbrev J := Pool.P0063.Slot NE L K × Copy n NE

variable {n NE L K}

/-- Sampling bits of a coin vector (P0063's reading). -/
def ωsOf (ω : J n NE L K → Bool) : Copy n NE → Bool := Pool.P0063.ωsOf (ent n NE) K (Function.curry ω)

/-- Filter bits (P0063's reading: false from epoch `NE` on and above level `L`). -/
def φOf (ω : J n NE L K → Bool) : ℕ → ℕ → Fin K → Copy n NE → Bool := Pool.P0063.φOf K (Function.curry ω)

/-- The opportunity coordinates of the copy `c`: its sampling bit and its filter bits in its clock slots. -/
noncomputable def Sopp (c : Copy n NE) : Finset (J n NE L K) := by
  classical
  exact univ.filter fun j => j.2 = c ∧ match j.1 with
    | Sum.inl a => a.val = ent n NE c
    | Sum.inr (a', ℓ, _) => (a'.val, ℓ.val) ∈ slots L (ent n NE c) NE

/-- Their values: sampled, never in a filter. -/
def vopp : J n NE L K → Bool := fun j => match j.1 with
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem ent_lt (c : Copy n NE) : ent n NE c < NE := by
  unfold ent
  have := c.isLt
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at this
    · exact h
  rw [Nat.div_lt_iff_lt_mul hn]; linarith [Nat.mul_comm NE n]

/-- The forced run samples `c`. -/
theorem ωsOf_force_self (c : Copy n NE) (ω : J n NE L K → Bool) :
    ωsOf (force (Sopp (L := L) (K := K) c) vopp ω) c = true := by
  classical
  simp [ωsOf, Pool.P0063.ωsOf, ent_lt c, force, Sopp, vopp]

/-- Forcing `c` changes no other copy's sampling bit. -/
theorem agreeOff_ωs (c : Copy n NE) (ω : J n NE L K → Bool) :
    AgreeOff c (ωsOf (force (Sopp (L := L) (K := K) c) vopp ω)) (ωsOf ω) := by
  classical
  intro x hx
  simp [ωsOf, Pool.P0063.ωsOf, force, Sopp, hx]

/-- Forcing `c` changes no other copy's filter bits. -/
theorem agreeOff_φ (c : Copy n NE) (ω : J n NE L K → Bool) (a ℓ : ℕ) (k : Fin K) :
    AgreeOff c (φOf (force (Sopp c) vopp ω) a ℓ k) (φOf ω a ℓ k) := by
  classical
  intro x hx
  simp [φOf, Pool.P0063.φOf, force, Sopp, hx]

/-- In the forced run, `c` is passive. -/
theorem passive_force (E' : Copy n NE → ℕ) (hE' : E' = ent n NE) (C : Copy n NE → ℕ → ℝ) (θ : ℝ) (R : ℕ)
    (c : Copy n NE) (ω : J n NE L K → Bool) :
    PassiveRun E' C θ R K (levPR L) c (ωsOf (force (Sopp c) vopp ω)) (φOf (force (Sopp c) vopp ω)) := by
  subst hE'
  refine passiveRun_of_slots_lt (ent n NE) C θ R K (L := L) (NE := NE) (fun x hx k => ?_) (fun a ℓ k ha => ?_)
  · classical
    simp only [φOf, Pool.P0063.φOf]
    split_ifs with h
    · simp [force, Sopp, vopp, hx]
    · rfl
  · simp only [φOf, Pool.P0063.φOf]
    rw [dif_neg (by omega)]


end Pool.P0071
