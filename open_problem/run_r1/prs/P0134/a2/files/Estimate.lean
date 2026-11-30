import Pool.P0128.Corr
import Pool.P0126.FOExp
import Pool.P0134.Tools

set_option linter.unusedSectionVars false

/-!
# The estimated loss of the one-free-observation machine: learner hypothesis and unbiasedness

On the array side (P0091's coin array `ω'` and uniform slots `yy`), the FO process `FA` that P0128's machine runs:
* `FA`, `presF`, `obsF`, `bF`, `awF`, `bTF`, `pF`: the process, presence, the observed copy, the virtual bits,
  awake specialists, specialist losses and P0089/P0096's play distribution on the virtual losses.
* `Areal` (array-side real loss of a unit: Hedge average of real losses for `FA`; not identified here with
  P0128's machine, and a real loss only under `Hyp`, i.e. `NE ≤ 2^L`) and `Aest` (`Ns ×` the Hedge average of
  the virtual losses), `BadF` (some start pool exceeds the capacity).
* **`hA_Aest`**: `Aest` satisfies P0126's learner hypothesis, with `α = Ns·α₀`, `β = Ns·η/2` (P0089's
  `hedge_interval_hyp` on the virtual losses, scaled by `Ns`; `Chat_FA_succ`).
* Update invariances (`extY_update`, `FA_update`, `presF_update`, `obsF_update`, `obsF_update_self`, `pF_update`,
  `Areal_update`, `VF_update`, `Ov_update`), `presF_mem`, `pF_nonneg`, `pF_eq_zero`, `sum_pF_le`,
  `LF_le_one`, `Areal_le_one`, `Aest_nonneg`, `Aest_le`, `bF_le_one`.
* **`avg_unit`**, **`E_Areal_le`**, `E_sum_Areal_le`: unbiasedness: averaging unit `a`'s slot,
  `Areal ≤ E_slot[Aest] + Ov` (`Ov` = overflow of unit `a`), via P0105's `slotSum_occSort` and `sum_wR_coord`.
* `Ov_le_notGood`, `bad_le_notGood`: overflow and bad arrays contradict P0119's `GoodA`.
-/

namespace Pool.P0134

open Finset Pool.P0104 Pool.P0113 Pool.P0128 Pool.P0095 Pool.P0065 Pool.P0082 Pool.P0105

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι) (NE : ℕ)

section ArraySide

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns]

/-- The one-free-observation process driven by a coin array and slots (P0126's objects for this machine). -/
noncomputable def FA (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ) :
    FOSt ι :=
  foRun (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
    (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
    (extY p.Ns yy) a

/-- Presence in the start pools of unit `a`. -/
def presF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ) (c : ι) : Prop :=
  ∃ r l, c ∈ startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt
    (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') a (FA p NE ℓ ω' yy a).pools r l

/-- The observed copy of unit `a`. -/
noncomputable def obsF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ) :
    Option ι :=
  obsAt (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
    (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
    (extY p.Ns yy) a

/-- The virtual bit of copy `c` in unit `a`: its real bit if it is the observed copy, `0` otherwise. -/
noncomputable def bF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ)
    (c : ι) : ℕ :=
  if obsF p NE ℓ ω' yy a = some c then (ℓ (a + 1) (p.arm c)).toNat else 0

/-- Awake specialists. -/
noncomputable def awF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) :
    ℕ → Pool.P0089.Spec ι (pv p).L → Bool :=
  Pool.P0089.specAw (L := (pv p).L) (presF p NE ℓ ω' yy)

/-- Virtual specialist losses. -/
noncomputable def bTF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) :
    ℕ → Pool.P0089.Spec ι (pv p).L → ℕ := fun a s => bF p NE ℓ ω' yy a s.1

/-- The finite-precision dyadic Hedge's play distribution on the virtual losses. -/
noncomputable def pF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ)
    (j : Pool.P0089.Spec ι (pv p).L) : ℝ :=
  Pool.P0089.pprob (fun _ => (1 : ℝ)) (pv p).η (awF p NE ℓ ω' yy) (fun s j => (bTF p NE ℓ ω' yy s j : ℝ))
    (Pool.P0096.ρM (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (awF p NE ℓ ω' yy) (bTF p NE ℓ ω' yy)) a j

open Classical in
/-- **The array-side real loss** of unit `a` (day `a + 1`): for the array-driven process `FA`, the Hedge average
(`pF`) of the real losses, or arm `0`'s loss when no copy is present; `0` from `NE` on. This is a definition on the
array side: no declaration of this file identifies it with the expected loss of P0128's machine (that needs P0128's
identification on fitting paths and a coin-law transfer). It is meaningful as a real loss only in P0113's regime
`Hyp (pv p) NE` (in particular `NE ≤ 2^L`): for units `a ≥ 2^L` no dyadic specialist is awake, so `pF ≡ 0` and
`Areal = 0` even when copies are present. -/
noncomputable def Areal [NeZero n] (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns)
    (a : ℕ) : ℝ :=
  if a < NE then
    (if ∃ c, presF p NE ℓ ω' yy a c then ∑ j, pF p NE ℓ ω' yy a j * LF p ℓ a j.1
     else ((ℓ (a + 1) ⟨0, NeZero.pos n⟩).toNat : ℝ))
  else 0

open Classical in
/-- **The estimated loss** of unit `a`: `Ns ·` the Hedge average of the virtual losses (or arm `0`'s loss when no
copy is present); `0` from `NE` on. -/
noncomputable def Aest [NeZero n] (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns)
    (a : ℕ) : ℝ :=
  if a < NE then
    (if ∃ c, presF p NE ℓ ω' yy a c then p.Ns * ∑ j, pF p NE ℓ ω' yy a j * (bTF p NE ℓ ω' yy a j : ℝ)
     else ((ℓ (a + 1) ⟨0, NeZero.pos n⟩).toNat : ℝ))
  else 0

/-- A bad (array, slots): some start pool before `NE` exceeds the capacity. -/
def BadF (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) : Prop :=
  ∃ a < NE, p.Ns < (Finset.univ.biUnion (mkP (pv p) (startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt
    (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') a (FA p NE ℓ ω' yy a).pools))).card

end ArraySide

section Learner

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]

theorem bF_le_one (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ) (c : ι) :
    (bF p NE ℓ ω' yy a c : ℝ) ≤ 1 := by
  unfold bF; split_ifs
  · cases ℓ (a + 1) (p.arm c) <;> simp
  · simp

/-- The realized estimate increment of the FO process is `Ns ·` the virtual bit. -/
theorem Chat_FA_succ (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (c : ι)
    (u : ℕ) :
    Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
        (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
        (extY p.Ns yy) c (u + 1) =
      Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
        (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
        (extY p.Ns yy) c u + p.Ns * (bF p NE ℓ ω' yy u c : ℝ) := by
  rw [Chat_succ]
  congr 1
  unfold bF obsF
  split_ifs <;> simp [LF]

/-- **The estimated loss satisfies P0126's learner hypothesis** (P0089's `hedge_interval_hyp` on the virtual losses,
scaled by `Ns`): on every interval of a copy's presence,
`Σ Aest ≤ Ĉ f b − Ĉ f a + Ns·(2L+1)(log |Spec| + δ·NE)/η + Ns·(η/2)·(b − a)`. -/
theorem hA_Aest [Nonempty ι] (h : Hyp (pv p) NE) (hη : 0 < (pv p).η)
    (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (f : ι) (a b : ℕ) (hab : a ≤ b)
    (hpres : ∀ u, a ≤ u → u < b → presF p NE ℓ ω' yy u f) :
    ∑ u ∈ Finset.Ico a b, Aest p NE ℓ ω' yy u ≤
      Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
        (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
        (extY p.Ns yy) f b -
      Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
        (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
        (extY p.Ns yy) f a +
      p.Ns * ((2 * (pv p).L + 1) * (Real.log (Fintype.card (Pool.P0089.Spec ι (pv p).L)) + 2 * ((pv p).δ / 2) * NE) /
        (pv p).η) + p.Ns * ((pv p).η / 2) * ((b - a : ℕ) : ℝ) := by
  have hs : (0 : ℝ) ≤ p.Ns := Nat.cast_nonneg _
  have hc0 : ∀ t c, (0 : ℝ) ≤ (bF p NE ℓ ω' yy t c : ℝ) := fun _ _ => Nat.cast_nonneg _
  have hc1 : ∀ t c, (bF p NE ℓ ω' yy t c : ℝ) ≤ 1 := fun t c => bF_le_one p NE ℓ ω' yy t c
  have hP := Pool.P0089.hedge_interval_hyp (L := (pv p).L) (presF p NE ℓ ω' yy) (fun t c => (bF p NE ℓ ω' yy t c : ℝ))
    hc0 hc1 hη (δ := (pv p).δ / 2) (by have := h.hδ; positivity)
    (Pool.P0096.ρM (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (awF p NE ℓ ω' yy) (bTF p NE ℓ ω' yy))
    (fun t => Pool.P0096.abs_ρM_le h.hδ t) NE h.hL f a b hab hpres
  simp only at hP
  -- the Chat difference
  have hdiff : Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev
        p.Ns (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω')
        (φC NE (pv p).D (pv p).Lf (pv p).K ω') (extY p.Ns yy) f b -
      Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns
        (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω')
        (extY p.Ns yy) f a = p.Ns * ∑ u ∈ Finset.Ico a b, (bF p NE ℓ ω' yy u f : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_Ico_sub _ hab]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Chat_FA_succ]; ring
  have hsum : ∑ u ∈ Finset.Ico a b, Aest p NE ℓ ω' yy u = p.Ns * ∑ u ∈ Finset.Ico a b,
      (if u < NE then Pool.P0089.palgLoss (fun _ => (1 : ℝ)) (pv p).η (Pool.P0089.specAw (L := (pv p).L)
        (presF p NE ℓ ω' yy)) (Pool.P0089.specLoss (L := (pv p).L) (fun t c => (bF p NE ℓ ω' yy t c : ℝ)))
        (Pool.P0096.ρM (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (awF p NE ℓ ω' yy) (bTF p NE ℓ ω' yy)) u else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    have hex : ∃ c, presF p NE ℓ ω' yy u c := ⟨f, hpres u hu.1 hu.2⟩
    unfold Aest
    split_ifs with h1
    · rfl
    · simp
  rw [hsum, hdiff]
  have := mul_le_mul_of_nonneg_left hP hs
  nlinarith

end Learner

section Unbiased

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]
variable (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool)

/-- The start-pool members of unit `a`. -/
noncomputable def VF (yy : Fin NE → Fin p.Ns) (a : ℕ) : Finset ι :=
  members (pv p).D (pv p).Lv (startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt
    (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') a (FA p NE ℓ ω' yy a).pools)

theorem extY_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) (u : ℕ) (hu : u ≠ a) :
    extY p.Ns (Function.update yy a z) u = extY p.Ns yy u := by
  unfold extY
  split_ifs with h
  · rw [Function.update_of_ne (fun h' => hu (by rw [← h']))]
  · rfl

theorem extY_update_self (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) :
    extY p.Ns (Function.update yy a z) a = z := by
  unfold extY; rw [dif_pos a.2]; simp

theorem FA_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) (u : ℕ) (hu : u ≤ a) :
    FA p NE ℓ ω' (Function.update yy a z) u = FA p NE ℓ ω' yy u := by
  unfold FA
  exact foRun_congr_y _ _ _ _ _ _ _ _ _ _ _ _ _ _ u (fun v hv => extY_update p NE yy a z v (by omega))

theorem presF_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) (u : ℕ) (hu : u ≤ a) :
    presF p NE ℓ ω' (Function.update yy a z) u = presF p NE ℓ ω' yy u := by
  funext c; unfold presF; rw [FA_update p NE ℓ ω' yy a z u hu]

theorem obsF_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) (u : ℕ) (hu : u < a) :
    obsF p NE ℓ ω' (Function.update yy a z) u = obsF p NE ℓ ω' yy u := by
  unfold obsF obsAt
  have := FA_update p NE ℓ ω' yy a z u hu.le
  unfold FA at this
  rw [this, extY_update p NE yy a z u (by omega)]

theorem obsF_update_self (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) :
    obsF p NE ℓ ω' (Function.update yy a z) a = occSort p.Ns (VF p NE ℓ ω' yy a) z := by
  unfold obsF obsAt
  have := FA_update p NE ℓ ω' yy a z a le_rfl
  unfold FA at this
  rw [this, extY_update_self]
  rfl

theorem pF_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) :
    pF p NE ℓ ω' (Function.update yy a z) a = pF p NE ℓ ω' yy a := by
  funext j
  unfold pF
  have h1 := Pool.P0134.pprobM_congr (fun _ : Pool.P0089.Spec ι (pv p).L => (1 : ℝ)) (pv p).η (pv p).δ
    (aw := awF p NE ℓ ω' (Function.update yy a z)) (aw' := awF p NE ℓ ω' yy)
    (b := bTF p NE ℓ ω' (Function.update yy a z)) (b' := bTF p NE ℓ ω' yy) a
    (fun s hs => by unfold awF; funext j; unfold Pool.P0089.specAw; rw [presF_update p NE ℓ ω' yy a z s hs])
    (fun s hs => by funext j; unfold bTF bF; rw [obsF_update p NE ℓ ω' yy a z s hs])
  exact congrFun h1 j

end Unbiased

section Avg

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]
variable (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool)

open Classical in
/-- Overflow indicator of unit `a`. -/
noncomputable def Ov (yy : Fin NE → Fin p.Ns) (a : ℕ) : ℝ := if p.Ns < (VF p NE ℓ ω' yy a).card then 1 else 0

theorem presF_mem (hD : 0 < (pv p).D) (hLv : 0 < (pv p).Lv) (hlev : ∀ r a, (pv p).lev r a + 1 < (pv p).Lv)
    (yy : Fin NE → Fin p.Ns) (a : ℕ) {c : ι} (hc : presF p NE ℓ ω' yy a c) : c ∈ VF p NE ℓ ω' yy a := by
  obtain ⟨r, l, hm⟩ := hc
  have hok := start_ok (E := (pv p).E) (thr0 := (pv p).thr0) (Bt := (pv p).Bt) hD hLv
    (tpools_ok (E := (pv p).E) (thr0 := (pv p).thr0) (Bt := (pv p).Bt) (C := Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D
    (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω')
    (φC NE (pv p).D (pv p).Lf (pv p).K ω') (extY p.Ns yy)) (θ := p.Ns * (pv p).θ) (R := (pv p).R) hD hLv hlev
    (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω') a)
    (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (x := a)
  have hpe := foRun_pools_eq (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt
    (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns) (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω')
    (φC NE (pv p).D (pv p).Lf (pv p).K ω') (extY p.Ns yy) a
  unfold FA at hm
  rw [hpe] at hm
  obtain ⟨-, -, hl, hr⟩ := hok c r l hm
  unfold VF FA
  rw [hpe]
  simp only [members, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨r, hr, l, hl, hm⟩

theorem pF_nonneg (yy : Fin NE → Fin p.Ns) (a : ℕ) (j : Pool.P0089.Spec ι (pv p).L) : 0 ≤ pF p NE ℓ ω' yy a j :=
  Pool.P0089.pprob_nonneg (fun _ => one_pos) a j

theorem pF_eq_zero (yy : Fin NE → Fin p.Ns) (a : ℕ) (j : Pool.P0089.Spec ι (pv p).L)
    (hj : ¬ presF p NE ℓ ω' yy a j.1) : pF p NE ℓ ω' yy a j = 0 := by
  unfold pF Pool.P0089.pprob
  rw [if_neg]
  unfold awF Pool.P0089.specAw
  simp only [decide_eq_true_eq, not_and]
  intro _ _ _ h; exact hj h

theorem sum_pF_le (yy : Fin NE → Fin p.Ns) (a : ℕ) : ∑ j, pF p NE ℓ ω' yy a j ≤ 1 := by
  by_cases hex : ∃ i, awF p NE ℓ ω' yy a i = true
  · obtain ⟨i, hi⟩ := hex
    exact (Pool.P0089.sum_pprob (fun _ => one_pos) a hi).le
  · push Not at hex
    have : ∀ j, pF p NE ℓ ω' yy a j = 0 := fun j => by
      unfold pF Pool.P0089.pprob; simp [hex j]
    simp [this]

theorem LF_le_one (a : ℕ) (c : ι) : LF p ℓ a c ≤ 1 := by
  unfold LF; cases ℓ (a + 1) (p.arm c) <;> simp

theorem LF_nonneg (a : ℕ) (c : ι) : 0 ≤ LF p ℓ a c := Nat.cast_nonneg _

theorem Areal_le_one (yy : Fin NE → Fin p.Ns) (a : ℕ) : Areal p NE ℓ ω' yy a ≤ 1 := by
  unfold Areal
  split_ifs
  · calc ∑ j, pF p NE ℓ ω' yy a j * LF p ℓ a j.1 ≤ ∑ j, pF p NE ℓ ω' yy a j :=
          Finset.sum_le_sum fun j _ => by
            nlinarith [pF_nonneg p NE ℓ ω' yy a j, LF_le_one p ℓ a j.1]
      _ ≤ 1 := sum_pF_le p NE ℓ ω' yy a
  · cases ℓ (a + 1) ⟨0, NeZero.pos n⟩ <;> simp
  · exact zero_le_one

theorem Aest_nonneg (yy : Fin NE → Fin p.Ns) (a : ℕ) : 0 ≤ Aest p NE ℓ ω' yy a := by
  unfold Aest
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pF_nonneg p NE ℓ ω' yy a j) (Nat.cast_nonneg _))
  · exact Nat.cast_nonneg _
  · exact le_rfl

end Avg

section AvgUnit

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]
variable (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool)

theorem Areal_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) :
    Areal p NE ℓ ω' (Function.update yy a z) a = Areal p NE ℓ ω' yy a := by
  unfold Areal
  rw [presF_update p NE ℓ ω' yy a z a le_rfl, pF_update p NE ℓ ω' yy a z]

theorem VF_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) :
    VF p NE ℓ ω' (Function.update yy a z) a = VF p NE ℓ ω' yy a := by
  unfold VF; rw [FA_update p NE ℓ ω' yy a z a le_rfl]

theorem Ov_update (yy : Fin NE → Fin p.Ns) (a : Fin NE) (z : Fin p.Ns) :
    Ov p NE ℓ ω' (Function.update yy a z) a = Ov p NE ℓ ω' yy a := by
  unfold Ov; rw [VF_update]

open Classical in
/-- **Unbiasedness of the estimated loss**: averaging unit `a`'s slot, the estimated loss gives the expected real
loss when the members fit in the slots; in general `Areal ≤ E_slot[Aest] + Ov`. -/
theorem avg_unit (hD : 0 < (pv p).D) (hLv : 0 < (pv p).Lv) (hlev : ∀ r a, (pv p).lev r a + 1 < (pv p).Lv)
    (yy : Fin NE → Fin p.Ns) (a : Fin NE) :
    ∑ z : Fin p.Ns, (1 / (p.Ns : ℝ)) * (Areal p NE ℓ ω' (Function.update yy a z) a -
      Aest p NE ℓ ω' (Function.update yy a z) a - Ov p NE ℓ ω' (Function.update yy a z) a) ≤ 0 := by
  have hs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
  simp only [Areal_update, Ov_update]
  set V := VF p NE ℓ ω' yy a with hV
  have hAest : ∀ z, Aest p NE ℓ ω' (Function.update yy a z) a =
      if ∃ c, presF p NE ℓ ω' yy a c then
        p.Ns * ∑ j, pF p NE ℓ ω' yy a j *
          (if occSort p.Ns V z = some j.1 then ((ℓ (a + 1) (p.arm j.1)).toNat : ℝ) else 0)
      else ((ℓ (a + 1) ⟨0, NeZero.pos n⟩).toNat : ℝ) := by
    intro z
    unfold Aest
    rw [if_pos a.2, presF_update p NE ℓ ω' yy a z a le_rfl, pF_update p NE ℓ ω' yy a z]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold bTF bF
    rw [obsF_update_self p NE ℓ ω' yy a z, ← hV]
    by_cases h : occSort p.Ns V z = some j.1 <;> simp [h]
  simp only [hAest]
  by_cases hex : ∃ c, presF p NE ℓ ω' yy a c
  · have hA1 : Areal p NE ℓ ω' yy a = ∑ j, pF p NE ℓ ω' yy a j * LF p ℓ a j.1 := by
      unfold Areal; rw [if_pos a.2, if_pos hex]
    simp only [if_pos hex]
    by_cases hov : p.Ns < V.card
    · have hO : Ov p NE ℓ ω' yy a = 1 := by unfold Ov; rw [← hV, if_pos hov]
      rw [hO]
      refine Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      have h1 := Areal_le_one p NE ℓ ω' yy a
      have h2 : 0 ≤ (p.Ns : ℝ) * ∑ j, pF p NE ℓ ω' yy a j *
          (if occSort p.Ns V z = some j.1 then ((ℓ (a + 1) (p.arm j.1)).toNat : ℝ) else 0) :=
        mul_nonneg hs.le (Finset.sum_nonneg fun j _ => mul_nonneg (pF_nonneg p NE ℓ ω' yy a j)
          (by split_ifs <;> simp))
      linarith
    · have hO : Ov p NE ℓ ω' yy a = 0 := by unfold Ov; rw [← hV, if_neg hov]
      rw [hO]
      push Not at hov
      -- the slot average of the estimated loss
      set g : Option ι → ℝ := fun o => ∑ j, pF p NE ℓ ω' yy a j *
        (if o = some j.1 then ((ℓ (a + 1) (p.arm j.1)).toNat : ℝ) else 0) with hg
      have hg0 : g none = 0 := by simp [hg]
      have hslot := slotSum_occSort (ι := ι) p.Ns V hov g hg0
      have hsum : ∑ c ∈ V, g (some c) = ∑ j, pF p NE ℓ ω' yy a j * LF p ℓ a j.1 := by
        simp only [hg, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Option.some.injEq, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']
        split_ifs with hj
        · rfl
        · have : ¬ presF p NE ℓ ω' yy a j.1 := fun h' => hj (presF_mem p NE ℓ ω' hD hLv hlev yy a h')
          rw [pF_eq_zero p NE ℓ ω' yy a j this, zero_mul]
      have hE : ∑ z : Fin p.Ns, (1 / (p.Ns : ℝ)) * ((p.Ns : ℝ) * g (occSort p.Ns V z)) =
          ∑ j, pF p NE ℓ ω' yy a j * LF p ℓ a j.1 := by
        rw [← hsum, ← hslot]
        refine Finset.sum_congr rfl fun z _ => ?_
        field_simp
      have : ∑ z : Fin p.Ns, (1 / (p.Ns : ℝ)) * (Areal p NE ℓ ω' yy a -
          (p.Ns : ℝ) * g (occSort p.Ns V z) - 0) = 0 := by
        simp only [sub_zero, mul_sub, Finset.sum_sub_distrib]
        rw [hE, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA1]
        field_simp
        ring
      exact le_of_eq this
  · simp only [if_neg hex]
    have hA1 : Areal p NE ℓ ω' yy a = ((ℓ (a + 1) ⟨0, NeZero.pos n⟩).toNat : ℝ) := by
      unfold Areal; rw [if_pos a.2, if_neg hex]
    rw [hA1]
    refine Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have : 0 ≤ Ov p NE ℓ ω' yy a := by unfold Ov; split_ifs <;> norm_num
    linarith

end AvgUnit

section EArea

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]
variable (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool)

/-- **In expectation over the slots, the array-side real loss `Areal` is at most the estimated loss plus
overflow.** No `Hyp` is assumed; without it `Areal` may be `0` for units `≥ 2^L` (see `Areal`). -/
theorem E_Areal_le (hD : 0 < (pv p).D) (hLv : 0 < (pv p).Lv) (hlev : ∀ r a, (pv p).lev r a + 1 < (pv p).Lv)
    (a : ℕ) (ha : a < NE) :
    ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * Areal p NE ℓ ω' yy a ≤
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        (Aest p NE ℓ ω' yy a + Ov p NE ℓ ω' yy a) := by
  have hs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
  have h := Pool.P0134.sum_wR_coord (fun _ : Fin p.Ns => 1 / (p.Ns : ℝ)) (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp) ⟨a, ha⟩
    (fun yy => Areal p NE ℓ ω' yy a - Aest p NE ℓ ω' yy a - Ov p NE ℓ ω' yy a) (fun _ => 0)
    (fun _ _ => rfl) (fun yy => avg_unit p NE ℓ ω' hD hLv hlev yy ⟨a, ha⟩)
  simp only [mul_zero, Finset.sum_const_zero] at h
  have : ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * Areal p NE ℓ ω' yy a -
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        (Aest p NE ℓ ω' yy a + Ov p NE ℓ ω' yy a) =
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        (Areal p NE ℓ ω' yy a - Aest p NE ℓ ω' yy a - Ov p NE ℓ ω' yy a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun yy _ => by ring
  linarith

end EArea

section Expect

variable (ℓ : Pool.P0001.LossSeq n) [NeZero p.Ns] [NeZero n]

theorem E_sum_Areal_le (hD : 0 < (pv p).D) (hLv : 0 < (pv p).Lv) (hlev : ∀ r a, (pv p).lev r a + 1 < (pv p).Lv)
    (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) :
    ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy * ∑ a ∈ range NE, Areal p NE ℓ ω' yy a ≤
      ∑ yy : Fin NE → Fin p.Ns, Pool.P0070.wR (fun _ => 1 / (p.Ns : ℝ)) yy *
        ∑ a ∈ range NE, (Aest p NE ℓ ω' yy a + Ov p NE ℓ ω' yy a) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin NE → Fin p.Ns)))]
  exact Finset.sum_le_sum fun a ha => E_Areal_le p NE ℓ ω' hD hLv hlev a (Finset.mem_range.1 ha)

open Classical in
/-- Overflow at a unit, or a bad array, contradicts P0119's `GoodA` for the array-driven run. -/
theorem Ov_le_notGood (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (S : ℕ)
    (a : ℕ) (ha : a < NE) :
    Ov p NE ℓ ω' yy a ≤ if Pool.P0119.GoodA (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D
      (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) NE S (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω')
      (φC NE (pv p).D (pv p).Lf (pv p).K ω') (extY p.Ns yy) then 0 else 1 := by
  unfold Ov
  split_ifs with h1 h2 <;> try norm_num
  have := h2.1 a ha
  unfold VF FA at h1
  unfold Pool.P0111.Vst at this
  omega

open Classical in
theorem bad_le_notGood (hD : 0 < (pv p).D) (hLv : 0 < (pv p).Lv)
    (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (S : ℕ) :
    (if BadF p NE ℓ ω' yy then (1 : ℝ) else 0) ≤ if Pool.P0119.GoodA (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R
      (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) NE S
      (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') (φC NE (pv p).D (pv p).Lf (pv p).K ω') (extY p.Ns yy)
      then 0 else 1 := by
  split_ifs with h1 h2 <;> try norm_num
  obtain ⟨a, ha, hbig⟩ := h1
  have h3 := h2.1 a ha
  unfold Pool.P0111.Vst at h3
  have hsub : (Finset.univ.biUnion (mkP (pv p) (startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt
      (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') a (FA p NE ℓ ω' yy a).pools))) ⊆
      members (pv p).D (pv p).Lv (startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt
        (ωsC (pv p).E NE (pv p).D (pv p).Lf (pv p).K ω') a (FA p NE ℓ ω' yy a).pools) := by
    intro c hc
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mkP] at hc
    obtain ⟨k, hk⟩ := hc
    simp only [members, Finset.mem_biUnion, Finset.mem_range]
    have hk2 : (k : ℕ) < (pv p).D * (pv p).Lv := by
      have h1 := k.2; have h2 := Pool.P0104.Lt_succ (pv p) hD hLv; omega
    refine ⟨(k : ℕ) / (pv p).Lv, ?_, (k : ℕ) % (pv p).Lv, Nat.mod_lt _ hLv, hk⟩
    exact (Nat.div_lt_iff_lt_mul hLv).2 hk2
  have := Finset.card_le_card hsub
  unfold FA at this hbig
  omega

end Expect

section Final

attribute [local instance] Pool.P0082.coinFintype

variable [NeZero n] [NeZero p.Ns] (ℓ : Pool.P0001.LossSeq n)

theorem Aest_le (ω' : SlotC NE (pv p).D (pv p).Lf (pv p).K × ι → Bool) (yy : Fin NE → Fin p.Ns) (a : ℕ) :
    Aest p NE ℓ ω' yy a ≤ p.Ns := by
  have hs : (1 : ℝ) ≤ p.Ns := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p.Ns)
  unfold Aest
  split_ifs
  · have : ∑ j, pF p NE ℓ ω' yy a j * (bTF p NE ℓ ω' yy a j : ℝ) ≤ 1 :=
      le_trans (Finset.sum_le_sum fun j _ => by
        have h0 := pF_nonneg p NE ℓ ω' yy a j
        have h1 : (bTF p NE ℓ ω' yy a j : ℝ) ≤ 1 := bF_le_one p NE ℓ ω' yy a j.1
        nlinarith) (sum_pF_le p NE ℓ ω' yy a)
    nlinarith
  · have : ((ℓ (a + 1) ⟨0, NeZero.pos n⟩).toNat : ℝ) ≤ 1 := by cases ℓ (a + 1) ⟨0, NeZero.pos n⟩ <;> simp
    linarith
  · positivity

end Final

end Pool.P0134
