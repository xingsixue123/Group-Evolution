import Pool.P0070.Relabel

/-!
# Multi-slot layouts: slot-order coupling when an occupant holds several slots (P0150's open step N1, core)

P0070's slot-order coupling (`sum_run_slots`) compares two layouts of the same occupants into `s` uniformly drawn
slots, each occupant holding **one** slot (`Compat`: both injective). With P0150's thread-dependent probe rates, a
member of thread `j` is observed with probability `x_j`. Under one uniform slot draw this means it holds
`k_j ∝ x_j` slots, so layouts are no longer injective.

* `MCompat oA oB`: every slot content (an occupant, or empty) fills equally many slots in both layouts.
* `exists_perm_m`: multi-compatible layouts differ by a permutation of the slots (fiberwise bijections, Mathlib's
  `Equiv.ofFiberEquiv`).
* `mcompat_of_compat`: P0070's `Compat` implies `MCompat` (bridge: the one-slot case).
* `mcompat_of_some`: it suffices that every occupant holds equally many slots (the empty fiber follows).
* **`sum_run_slots_m`**: P0070's slot-order coupling for multi-compatible layouts. Two processes whose next state
  depends only on the observed content (and an extra coin) have final states with the same law.
-/

namespace Pool.P0163

open Finset Pool.P0070

variable {I : Type*} {s : ℕ}

open Classical in
/-- **Multi-compatible layouts**: every slot content fills equally many slots. -/
def MCompat (oA oB : Fin s → Option I) : Prop :=
  ∀ o : Option I, (univ.filter (fun y => oA y = o)).card = (univ.filter (fun y => oB y = o)).card

open Classical in
/-- **Multi-compatible layouts differ by a permutation of the slots.** -/
theorem exists_perm_m (oA oB : Fin s → Option I) (h : MCompat oA oB) :
    ∃ τ : Equiv.Perm (Fin s), ∀ y, oA (τ y) = oB y := by
  have hc : ∀ o, Fintype.card {y // oB y = o} = Fintype.card {y // oA y = o} := by
    intro o
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h o).symm
  let e : ∀ o, {y // oB y = o} ≃ {y // oA y = o} := fun o => Fintype.equivOfCardEq (hc o)
  exact ⟨Equiv.ofFiberEquiv e, fun y => Equiv.ofFiberEquiv_map e y⟩

open Classical in
/-- **Bridge**: P0070's one-slot compatibility implies multi-compatibility. -/
theorem mcompat_of_compat (oA oB : Fin s → Option I) (h : Compat oA oB) : MCompat oA oB := by
  obtain ⟨τ, hτ⟩ := exists_perm oA oB h
  intro o
  refine Finset.card_bij (fun y _ => τ.symm y) (fun y hy => ?_) (fun y _ y' _ hyy => τ.symm.injective hyy)
    (fun y hy => ⟨τ y, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← hy, ← hτ (τ.symm y), Equiv.apply_symm_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hτ y]; exact hy

open Classical in
/-- It suffices that every occupant holds equally many slots: then the empty slots are equally many too. -/
theorem mcompat_of_some [Fintype I] (oA oB : Fin s → Option I)
    (h : ∀ x, (univ.filter (fun y => oA y = some x)).card = (univ.filter (fun y => oB y = some x)).card) :
    MCompat oA oB := by
  have htot : ∀ o' : Fin s → Option I, s = (univ.filter (fun y => o' y = none)).card +
      ∑ x : I, (univ.filter (fun y => o' y = some x)).card := by
    intro o'
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin s))) (t := (univ : Finset (Option I)))
      (f := o') (fun y _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at this
    exact this
  intro o
  cases o with
  | some x => exact h x
  | none =>
    have hA := htot oA
    have hB := htot oB
    have : ∑ x : I, (univ.filter (fun y => oA y = some x)).card = ∑ x : I, (univ.filter (fun y => oB y = some x)).card :=
      Finset.sum_congr rfl fun x _ => h x
    omega

open Classical in
/-- Layouts that differ by a permutation of the slots are multi-compatible (e.g. entry order vs copy last within each
thread's block of slots). -/
theorem mcompat_of_perm (oA oB : Fin s → Option I) (π : Equiv.Perm (Fin s)) (h : ∀ y, oB y = oA (π y)) :
    MCompat oA oB := by
  intro o
  refine Finset.card_bij (fun y _ => π.symm y) (fun y hy => ?_) (fun y _ y' _ hyy => π.symm.injective hyy)
    (fun y hy => ⟨π y, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [h, Equiv.apply_symm_apply]; exact hy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [← h]; exact hy

/-- **Blow-up**: every slot of a layout on `s` slots is split into `k` slots (slot `y` of `Fin (s * k)` shows the
content of slot `(finProdFinEquiv.symm y).1`). Every occupant then holds `k` times as many slots. -/
def blowup (k : ℕ) (o : Fin s → Option I) : Fin (s * k) → Option I := fun y => o (finProdFinEquiv.symm y).1

/-- Multi-compatibility survives the blow-up: the slot permutation lifts. -/
theorem mcompat_blowup (k : ℕ) (oA oB : Fin s → Option I) (h : MCompat oA oB) :
    MCompat (blowup k oA) (blowup k oB) := by
  obtain ⟨τ, hτ⟩ := exists_perm_m oA oB h
  let π : Equiv.Perm (Fin (s * k)) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr τ (Equiv.refl (Fin k))).trans finProdFinEquiv)
  refine mcompat_of_perm _ _ π (fun y => ?_)
  simp only [blowup, π, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_fst]
  exact (hτ _).symm

variable {S Z : Type*} [Fintype Z]

/-- **Slot-order coupling for multi-slot layouts.** A process observes at each round the content of a uniformly drawn
slot (and draws another coin `z ∼ ν`); its next state depends only on the observed content and on `z`. Two layouts
that are multi-compatible at every state give final states with the same law. -/
theorem sum_run_slots_m (ν : Z → ℝ) (next : ℕ → S → Option I → Z → S) (oA oB : S → Fin s → Option I)
    (hc : ∀ st, MCompat (oA st) (oB st)) (s0 : S) (T : ℕ) (f : S → ℝ) :
    ∑ ω, wR (fun yz : Fin s × Z => ν yz.2 / s) ω *
        f (run (fun u st yz => next u st (oB st yz.1) yz.2) s0 T ω) =
      ∑ ω, wR (fun yz : Fin s × Z => ν yz.2 / s) ω *
        f (run (fun u st yz => next u st (oA st yz.1) yz.2) s0 T ω) := by
  choose τ hτ using fun st => exists_perm_m (oA st) (oB st) (hc st)
  refine sum_run_eq (fun yz : Fin s × Z => ν yz.2 / s) _ _ s0
    (fun _ st => Equiv.prodCongr (τ st) (Equiv.refl Z)) ?_ ?_ T f
  · intro u st yz
    simp [hτ]
  · intro u st yz
    rfl

end Pool.P0163
