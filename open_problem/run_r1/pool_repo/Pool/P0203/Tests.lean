import Pool.P0203.DSlot
import Pool.P0194.Tests

/-! Tests for the slot concentration on P0194's round coins, on P0194's test instance (one copy, one thread with
one slot, `x = 1/2`, `wB = wE = 1/4`). -/

open Pool.P0001 Pool.P0050 Pool.P0194 Pool.P0194.Tests Pool.P0203

namespace Pool.P0203.Tests

/-- The instance's layout places the member in exactly one slot (`LayOK`). -/
theorem layOK_par : Pool.P0191.LayOK par.sl par.lay where
  one j V x _ hx := by
    have hx0 : x = 0 := Subsingleton.elim _ _
    subst hx0
    simp [par, hx]
  mem j V k y h := par.lay_mem j V k y h

theorem isLaw_par : par.IsLaw := par_intended.1

/-- P0194's instance with two pool levels (`Lv = 2`), so that P0065's level condition `lev + 1 < Lv` holds. -/
noncomputable abbrev parL : ParD 2 (Fin 1) := { par with Lv := 2 }

theorem layOK_parL : Pool.P0191.LayOK parL.sl parL.lay := layOK_par

theorem isLaw_parL : parL.IsLaw := isLaw_par

open Classical in
/-- **Non-vacuity**: the all-copies bound instantiates on P0194's test instance (with `Lv = 2`). -/
theorem goodDS_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL) {L : ℝ}
    (hL : 0 < L) (T : ℕ) :
    (∑ ω : Fin T → RC parL, Pool.P0092.wgt (nuD parL isLaw_parL (by norm_num)) ω *
      if ∀ c, Pool.P0158.GoodV (DS parL ℓ (fun _ => true) φ rc0 c) (gateS parL ℓ (fun _ => true) φ rc0 c)
          (rS parL c) (Pool.P0158.rmax1 (rS parL c)) L T ω then (0 : ℝ) else 1) ≤
      Fintype.card (Fin 1) * (2 * ((T : ℝ) + 1) ^ 2 * Real.exp (-L)) := by
  have h := prob_not_goodDS_all parL ℓ (fun _ => true) φ rc0 isLaw_parL (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by norm_num) layOK_parL (fun _ => by norm_num) (fun _ => by norm_num) hL T
  convert h

/-- **Positive control (the estimate).** On a slot round at round 0 the sampled copy's slot estimate is its loss
divided by the slot weight `1/2`. -/
theorem slotEst_slot (ℓ : LossSeq 2) (ω : ℕ → RC par) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool)
    (h : (ω 0).1 = some (some ⟨0, 0⟩)) :
    slotEst par ℓ (fun _ => true) φ ω 0 0 = ((ℓ 0 0).toNat : ℝ) / (1 / 2) := by
  have hm := mem0 ℓ ω φ
  simp only [slotEst, h, Option.getD_some, Pool.P0176.obsR, Pool.P0176.dzC]
  have hb : (0 : Fin 1) ∈ Pool.P0176.blockMem 1 (sp par ℓ ω (fun _ => true) φ 0) 0 := by
    simpa [Pool.P0095.members, Pool.P0176.blockMem] using hm
  have hl : par.lay 0 (Pool.P0176.blockMem 1 (sp par ℓ ω (fun _ => true) φ 0) 0) 0 = some 0 := by
    show (if (0 : Fin 1) ∈ _ then some 0 else none) = some 0
    rw [if_pos hb]
  have hb' : (0 : Fin 1) ∈ Pool.P0176.blockMem 1 (sp par ℓ ω (fun _ => true) φ 0) ((0 : Fin 1) : ℕ) := hb
  rw [if_pos hb']
  show ((ℓ 0 (par.arm 0)).toNat : ℝ) / (1 / 2) = _
  rfl

/-- **Negative control (the gate is needed).** The copy is unsampled (`ωs = false`), so it is never a member and its
slot estimate is `0` on every round, while its loss can be `1`: the UNGATED error `slotEst − ℓ` has mean `−1`, not
`0`. `DS` gates it off (`gateS = false`). -/
theorem gate_needed (ω : ℕ → RC par) (φ : ℕ → ℕ → ℕ → Fin par.K → Fin 1 → Bool) :
    slotEst par (fun _ _ => true) (fun _ => false) φ ω 0 0 = 0 ∧
      ℓr par (fun _ _ => true) 0 0 = 1 := by
  constructor
  · simp only [slotEst, Pool.P0176.dzC]
    rcases h : (ω 0).1 with _ | _ | ⟨j, k⟩
    · rfl
    · rfl
    · have hnb : (0 : Fin 1) ∉ Pool.P0176.blockMem 1 (sp par (fun _ _ => true) ω (fun _ => false) φ 0) j := by
        simp [Pool.P0176.blockMem, sp, pool, Pool.P0156.gRun, Pool.P0065.startPools, Pool.P0065.sample,
          Pool.P0065.inherit, Pool.P0065.newAtT]
        split_ifs <;> simp
      simp only [Option.getD_some, Pool.P0176.obsR]
      rw [if_neg hnb]; rfl
  · simp [ℓr]

open Classical in
/-- **Transport instantiates** on the test instance: a full coin sequence whose length-`T` prefix is in the good event
has its run sums of (data increment − loss) over active rounds bounded on every interval (`goodV_run`). -/
theorem goodV_run_instance (ℓ : LossSeq 2) (φ : ℕ → ℕ → ℕ → Fin parL.K → Fin 1 → Bool) (rc0 : RC parL)
    (ω : ℕ → RC parL) {L : ℝ} (T : ℕ)
    (hgood : Pool.P0158.GoodV (DS parL ℓ (fun _ => true) φ rc0 0) (gateS parL ℓ (fun _ => true) φ rc0 0)
      (rS parL 0) (Pool.P0158.rmax1 (rS parL 0)) L T (pre parL ω T)) :
    |∑ u ∈ Finset.Ico 0 T, if (0 : Fin 1) ∈ active parL ℓ ω (fun _ => true) φ u ∧
        Pool.P0176.Fits parL.Lv parL.sl (sp parL ℓ ω (fun _ => true) φ u) then
        (Pool.P0156.gChat parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
            (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
            (fun _ => true) φ 0 (u + 1) -
          Pool.P0156.gChat parL.E parL.thr0 parL.θ parL.R parL.K parL.D parL.Lv parL.Bt parL.lev
            (Pool.P0176.dzUpd parL.D parL.Lv parL.sl 1 1 parL.xr (ℓr parL ℓ) (rhD parL ℓ ω) parL.lay (zc parL ω)) ∅
            (fun _ => true) φ 0 u) - ℓr parL ℓ u 0
      else 0| <
      Pool.P0158.widV (∑ s ∈ Finset.Ico 0 T, rS parL 0 s) (Pool.P0158.rmax1 (rS parL 0) 0 T) L :=
  goodV_run parL ℓ (fun _ => true) φ rc0 ω 0 T hgood 0 T (Nat.zero_le T) le_rfl

end Pool.P0203.Tests
