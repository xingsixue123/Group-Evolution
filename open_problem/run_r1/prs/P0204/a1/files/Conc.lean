import Pool.P0187.Identity
import Pool.P0189.BaseSub
import Pool.P0158.FreedV
import Pool.P0204.Place

open Finset Pool.P0001 Pool.P0050 Pool.P0181

namespace Pool.P0204

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : Par n ι) (ℓ : LossSeq n)
  (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool)

/-- The member's estimated increment at round `s`: `S·Lz` when the drawn position holds `x`. -/
noncomputable def incX (ω : ℕ → RC P) (s : ℕ) (x : ι) : ℝ :=
  if P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ s)) (ω s).1 = some x then (P.S : ℝ) * Lz P ℓ s x else 0

/-- BASE's estimated increment at round `s` (the increment of `B̂`). -/
noncomputable def incB (ω : ℕ → RC P) (s : ℕ) : ℝ :=
  if P.isBase (ω s).1 then P.cB * ((ℓ s (bAct P ℓ ω s)).toNat : ℝ) else 0

/-- The true per-round gap of member `x` against BASE's policy. -/
noncomputable def trueG (ω : ℕ → RC P) (s : ℕ) (x : ι) : ℝ :=
  ((ℓ s (P.arm x)).toNat : ℝ) - bPol P ℓ ω s

/-- The pool's data of `x` grow by `incX` at every round where `x` is not retired. -/
theorem est_sum (ω : ℕ → RC P) (x : ι) :
    ∀ m, P.E x ≤ m → (∀ u, P.E x ≤ u → u < m → x ∉ (pool P ℓ ω ωs φ u).aux) →
      (pool P ℓ ω ωs φ m).est x m - (pool P ℓ ω ωs φ m).est x (P.E x)
        = ∑ u ∈ Ico (P.E x) m, incX P ℓ ωs φ ω u x := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp
  | succ m hEm ih =>
    intro hret
    have hstep := Pool.P0156.gRun_succ_est P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt P.lev
      (Pool.P0156.zUpd P.D P.Lv P.S (Lz P ℓ) P.occ (fun v => (ω v).1) (rhZ P ℓ ω)) ∅ ωs φ m
    have hinc := Pool.P0156.zInc_active P.E P.thr0 P.θ P.R P.K P.D P.Lv P.Bt P.lev P.S (Lz P ℓ) P.occ
      (fun v => (ω v).1) (rhZ P ℓ ω) ωs φ m (hret m hEm (by omega))
    have e1 : (pool P ℓ ω ωs φ (m + 1)).est x (m + 1) = (pool P ℓ ω ωs φ m).est x m + incX P ℓ ωs φ ω m x := by
      unfold pool
      rw [hstep]
      simp only [Pool.P0156.gStep, show ¬ (m + 1 ≤ m) by omega, if_false, le_refl, if_true]
      rw [hinc]
      rfl
    have e2 : (pool P ℓ ω ωs φ (m + 1)).est x (P.E x) = (pool P ℓ ω ωs φ m).est x (P.E x) := by
      unfold pool
      rw [hstep]
      simp only [Pool.P0156.gStep, if_pos hEm]
    rw [e1, e2, Finset.sum_Ico_succ_top hEm, ← ih (fun u h1 h2 => hret u h1 (by omega))]
    ring

/-- `B̂` grows by `incB`. -/
theorem Bh_sum (ω : ℕ → RC P) (a : ℕ) : ∀ m, a ≤ m → Bh P ℓ ω m - Bh P ℓ ω a = ∑ u ∈ Ico a m, incB P ℓ ω u := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.sum_Ico_succ_top ham, ← ih]
    simp only [Bh, incB]
    ring

/-- **The estimated gap is the sum of estimated increments** while `x` is not retired. -/
theorem estGap_eq (ω : ℕ → RC P) (x : ι) (m : ℕ) (hm : P.E x ≤ m)
    (hret : ∀ u, P.E x ≤ u → u < m → x ∉ (pool P ℓ ω ωs φ u).aux) :
    (pool P ℓ ω ωs φ m).est x m - (pool P ℓ ω ωs φ m).est x (P.E x) - (Bh P ℓ ω m - Bh P ℓ ω (P.E x))
      = ∑ u ∈ Ico (P.E x) m, (incX P ℓ ωs φ ω u x - incB P ℓ ω u) := by
  rw [est_sum P ℓ ωs φ ω x m hm hret, Bh_sum P ℓ ω (P.E x) m hm, Finset.sum_sub_distrib]

section Coins

/-- Averaging a function of the position coin: positions are uniform. -/
theorem sum_wR_pos (hS : 0 < P.S) (hN : 0 < P.N) (g : Fin P.S → ℝ) :
    ∑ rc : RC P, wR P rc * g rc.1 = (1 / (P.S : ℝ)) * ∑ y, g y := by
  have hconst : ∀ y : Fin P.S, ∑ r : Fin P.N × P.AB.Y × P.AB.Z, wR P (y, r)
      = ∑ r : Fin P.N × P.AB.Y × P.AB.Z, wR P (⟨0, hS⟩, r) := fun y => by simp [wR]
  have h1 := Pool.P0187.sum_wR P hS hN
  rw [Fintype.sum_prod_type] at h1
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hS' : (P.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hc : ∑ r : Fin P.N × P.AB.Y × P.AB.Z, wR P (⟨0, hS⟩, r) = 1 / (P.S : ℝ) := by
    field_simp; linarith
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only []
  rw [← Finset.sum_mul, hconst y, hc]

/-- Averaging a BASE-only quantity of the BASE action coin. -/
theorem sum_wR_baseOnly (hS : 0 < P.S) (hN : 0 < P.N) (G : P.AB.Y → ℝ) :
    ∑ rc : RC P, wR P rc * (if P.isBase rc.1 then G rc.2.2.1 else 0) =
      Pool.P0189.qB P * ∑ y, (P.AB.μ y).toReal * G y := by
  have h := Pool.P0189.sum_wR_base P hS hN (fun y _ => G y) 0
  have hν : ∑ zB : P.AB.Z, (P.AB.ν zB).toReal = 1 := Pool.P0092.sum_toReal_one P.AB.ν
  rw [h, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hν, mul_one]

/-- Positions holding `x` under a placing layout: exactly one if `x` is placed. -/
theorem card_pos_eq_one {V : Finset ι} {o : Fin P.S → Option ι} (h : Places o V) {x : ι} (hx : x ∈ V) :
    (univ.filter fun y => o y = some x).card = 1 := by
  obtain ⟨y0, hy0⟩ := (h.2 x).2 hx
  rw [Finset.card_eq_one]
  refine ⟨y0, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hy => h.1 y y0 x hy hy0, fun e => e ▸ hy0⟩

/-- Mean of the member increment under a placing layout. -/
theorem mean_incX (hN : 0 < P.N) (hS : 0 < P.S) {V : Finset ι} {o : Fin P.S → Option ι}
    (h : Places o V) {x : ι} (hx : x ∈ V) (c : ℝ) :
    ∑ rc : RC P, wR P rc * (if o rc.1 = some x then (P.S : ℝ) * c else 0) = c := by
  rw [sum_wR_pos P hS hN (fun y => if o y = some x then (P.S : ℝ) * c else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, card_pos_eq_one P h hx]
  have hS' : (P.S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp; simp

/-- Second moment of the member increment under a placing layout. -/
theorem sq_incX (hN : 0 < P.N) (hS : 0 < P.S) {V : Finset ι} {o : Fin P.S → Option ι}
    (h : Places o V) {x : ι} (hx : x ∈ V) (c : ℝ) :
    ∑ rc : RC P, wR P rc * (if o rc.1 = some x then (P.S : ℝ) * c else 0) ^ 2 = P.S * c ^ 2 := by
  have : ∀ rc : RC P, (if o rc.1 = some x then (P.S : ℝ) * c else 0) ^ 2 =
      (if o rc.1 = some x then (P.S : ℝ) * (P.S * c ^ 2) else 0) := by
    intro rc; split_ifs <;> ring
  simp only [this]
  exact mean_incX P hN hS h hx _

end Coins

section Incr

open Classical

/-- The round is well placed for `x`: `x` is active and the layout places the start-pool members. -/
def Ok (ω : ℕ → RC P) (s : ℕ) (x : ι) : Prop :=
  x ∈ active P ℓ ω ωs φ s ∧ Places (P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ s)))
    (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ s))

/-- The centred increment of member `x` at round `s` (zero off well-placed rounds). -/
noncomputable def Dfull (ω : ℕ → RC P) (s : ℕ) (x : ι) : ℝ :=
  if Ok P ℓ ωs φ ω s x then trueG P ℓ ω s x - (incX P ℓ ωs φ ω s x - incB P ℓ ω s) else 0

theorem bPol_congr' {ω ω' : ℕ → RC P} (u : ℕ) (h : Agree P ω ω' u) : bPol P ℓ ω u = bPol P ℓ ω' u := by
  unfold bPol; rw [sB_congr (ℓ := ℓ) u h]

theorem Ok_congr {ω ω' : ℕ → RC P} (s : ℕ) (x : ι) (h : Agree P ω ω' s) :
    Ok P ℓ ωs φ ω s x ↔ Ok P ℓ ωs φ ω' s x := by
  unfold Ok; rw [active_congr ωs φ s h, sp_congr ωs φ s h]

theorem Dfull_congr {ω ω' : ℕ → RC P} (s : ℕ) (x : ι) (h : Agree P ω ω' (s + 1)) :
    Dfull P ℓ ωs φ ω s x = Dfull P ℓ ωs φ ω' s x := by
  have hs : Agree P ω ω' s := h.mono (by omega)
  have hz : ω s = ω' s := h s (by omega)
  unfold Dfull trueG incX incB
  rw [propext (Ok_congr P ℓ ωs φ s x hs), bPol_congr' P ℓ s hs, sp_congr ωs φ s hs, hz,
    bAct_congr s h]

variable (rc0 : RC P)

theorem ext_snoc_lt' {u : ℕ} (ω : Fin u → RC P) (z : RC P) :
    Agree P (Pool.P0187.ext P rc0 (Fin.snoc ω z : Fin (u + 1) → RC P)) (Pool.P0187.ext P rc0 ω) u := by
  intro v hv
  simp only [Pool.P0187.ext, hv, Nat.lt_succ_of_lt hv, dite_true]
  have : (⟨v, Nat.lt_succ_of_lt hv⟩ : Fin (u + 1)) = Fin.castSucc ⟨v, hv⟩ := rfl
  rw [this, Fin.snoc_castSucc]

theorem ext_snoc_last' {u : ℕ} (ω : Fin u → RC P) (z : RC P) :
    Pool.P0187.ext P rc0 (Fin.snoc ω z : Fin (u + 1) → RC P) u = z := by
  simp only [Pool.P0187.ext, Nat.lt_succ_self, dite_true]
  have : (⟨u, Nat.lt_succ_self u⟩ : Fin (u + 1)) = Fin.last u := rfl
  rw [this, Fin.snoc_last]

/-- The increment at round `s` after appending the round coin `z` to a prefix. -/
theorem Dfull_snoc {s : ℕ} (ω : Fin s → RC P) (z : RC P) (x : ι) :
    Dfull P ℓ ωs φ (Pool.P0187.ext P rc0 (Fin.snoc ω z : Fin (s + 1) → RC P)) s x =
      if Ok P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x then
        trueG P ℓ (Pool.P0187.ext P rc0 ω) s x -
          ((if P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) ωs φ s)) z.1 = some x
              then (P.S : ℝ) * Lz P ℓ s x else 0) -
            (if P.isBase z.1 then P.cB * ((ℓ s (P.AB.act 0 (sB P ℓ (Pool.P0187.ext P rc0 ω) s) z.2.2.1)).toNat : ℝ)
              else 0))
      else 0 := by
  have hA := ext_snoc_lt' P rc0 ω z
  have hz := ext_snoc_last' P rc0 ω z
  unfold Dfull trueG incX incB bAct
  rw [propext (Ok_congr P ℓ ωs φ s x hA), bPol_congr' P ℓ s hA, sp_congr ωs φ s hA, hz,
    sB_congr (ℓ := ℓ) s hA]

/-- The member increment process on coin prefixes. -/
noncomputable def Dx (x : ι) (s : ℕ) (ω : Fin (s + 1) → RC P) : ℝ := Dfull P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x

end Incr

section Freedman

variable (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P)
  (hLw : ∀ u x, P.Lw u x = 1) (hqc : Pool.P0189.qB P * P.cB = 1)

theorem toNat_le_one (b : Bool) : ((b.toNat : ℕ) : ℝ) ≤ 1 := by cases b <;> simp

theorem toNat_nonneg (b : Bool) : (0 : ℝ) ≤ ((b.toNat : ℕ) : ℝ) := Nat.cast_nonneg _

include hqc in
theorem cB_pos : 0 < P.cB := by
  have h0 := Pool.P0189.qB_nonneg P
  by_contra h
  push_neg at h
  nlinarith

theorem bPol_nonneg' (ω : ℕ → RC P) (u : ℕ) : 0 ≤ bPol P ℓ ω u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (toNat_nonneg _)

/-- Variance identity: if `Σ w = 1` and `Σ w·X = a` then `Σ w·(a − X)² = Σ w·X² − a²`. -/
theorem var_eq {Y : Type} [Fintype Y] (w X : Y → ℝ) (a : ℝ) (h1 : ∑ z, w z = 1) (hX : ∑ z, w z * X z = a) :
    ∑ z, w z * (a - X z) ^ 2 = ∑ z, w z * X z ^ 2 - a ^ 2 := by
  have : ∀ z, w z * (a - X z) ^ 2 = a ^ 2 * w z - 2 * a * (w z * X z) + w z * X z ^ 2 := fun z => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hX]
  ring

include hS hN hLw hqc in
/-- **The member increments satisfy P0158's hypotheses**: range `1 + cB`, mean `0`, second moment `≤ S + cB`. -/
theorem incrV_Dx (x : ι) :
    Pool.P0158.IncrV (Pool.P0187.nu P hS hN) (Dx P ℓ ωs φ rc0 x) (fun _ => 1 + P.cB) (fun _ => (P.S : ℝ) + P.cB) := by
  have hcB := cB_pos P hqc
  have hq0 := Pool.P0189.qB_nonneg P
  have hLz : ∀ u y, Lz P ℓ u y = ((ℓ u (P.arm y)).toNat : ℝ) := fun u y => by
    unfold Lz; rw [hLw, one_mul]
  -- common notation for a prefix
  have key : ∀ (s : ℕ) (ω : Fin s → RC P), Ok P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x →
      (∑ z : RC P, wR P z * (if P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) ωs φ s)) z.1
          = some x then (P.S : ℝ) * Lz P ℓ s x else 0) = ((ℓ s (P.arm x)).toNat : ℝ)) ∧
      (∑ z : RC P, wR P z * (if P.isBase z.1 then
          P.cB * ((ℓ s (P.AB.act 0 (sB P ℓ (Pool.P0187.ext P rc0 ω) s) z.2.2.1)).toNat : ℝ) else 0)
          = bPol P ℓ (Pool.P0187.ext P rc0 ω) s) := by
    intro s ω hok
    have hmem : x ∈ Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) ωs φ s) :=
      (Finset.mem_sdiff.mp hok.1).1
    refine ⟨by rw [mean_incX P hN hS hok.2 hmem, hLz], ?_⟩
    rw [sum_wR_baseOnly P hS hN (fun y => P.cB * ((ℓ s (P.AB.act 0 (sB P ℓ (Pool.P0187.ext P rc0 ω) s) y)).toNat : ℝ))]
    unfold bPol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    linear_combination ((P.AB.μ y).toReal * ((ℓ s (P.AB.act 0 (sB P ℓ (Pool.P0187.ext P rc0 ω) s) y)).toNat : ℝ)) * hqc
  refine ⟨fun s ω z => ?_, fun s ω => ?_, fun s ω => ?_⟩
  · -- range
    unfold Dx
    rw [Dfull_snoc P ℓ ωs φ rc0 ω z x]
    by_cases hok : Ok P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x
    · rw [if_pos hok]
      have hX : 0 ≤ (if P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) ωs φ s)) z.1 = some x
          then (P.S : ℝ) * Lz P ℓ s x else 0) := by
        split_ifs
        · rw [hLz]; positivity
        · exact le_rfl
      have hB : (if P.isBase z.1 then P.cB * ((ℓ s (P.AB.act 0 (sB P ℓ (Pool.P0187.ext P rc0 ω) s) z.2.2.1)).toNat : ℝ)
          else 0) ≤ P.cB := by
        split_ifs
        · exact mul_le_of_le_one_right hcB.le (toNat_le_one _)
        · exact hcB.le
      unfold trueG
      linarith [bPol_nonneg' P ℓ (Pool.P0187.ext P rc0 ω) s, toNat_le_one (ℓ s (P.arm x))]
    · rw [if_neg hok]; linarith
  · -- mean
    simp only [Dx, Dfull_snoc P ℓ ωs φ rc0 ω _ x, Pool.P0187.nu_toReal]
    by_cases hok : Ok P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x
    · simp only [if_pos hok, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Pool.P0187.sum_wR P hS hN, one_mul]
      obtain ⟨k1, k2⟩ := key s ω hok
      rw [k1, k2]; unfold trueG; ring
    · simp [if_neg hok]
  · -- second moment
    simp only [Dx, Dfull_snoc P ℓ ωs φ rc0 ω _ x, Pool.P0187.nu_toReal]
    by_cases hok : Ok P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x
    · simp only [if_pos hok]
      obtain ⟨k1, k2⟩ := key s ω hok
      set V := Pool.P0095.members P.D P.Lv (sp P ℓ (Pool.P0187.ext P rc0 ω) ωs φ s)
      set e := Pool.P0187.ext P rc0 ω
      set fX : RC P → ℝ := fun z => if P.occ V z.1 = some x then (P.S : ℝ) * Lz P ℓ s x else 0 with hfX
      set fB : RC P → ℝ := fun z => if P.isBase z.1 then
          P.cB * ((ℓ s (P.AB.act 0 (sB P ℓ e s) z.2.2.1)).toNat : ℝ) else 0 with hfB
      have hmean : ∑ z, wR P z * (fX z - fB z) = trueG P ℓ e s x := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [k1, k2]; rfl
      rw [var_eq (wR P) (fun z => fX z - fB z) _ (Pool.P0187.sum_wR P hS hN) hmean]
      have hprod : ∀ z, (fX z - fB z) ^ 2 = fX z ^ 2 + fB z ^ 2 := by
        intro z
        by_cases hz : P.occ V z.1 = some x
        · have hb : P.isBase z.1 = false := P.slot_base _ (P.occ_slot V z.1 x hz)
          simp only [hfX, hfB, hz, hb, if_true]; simp
        · simp only [hfX, hz, if_false]; ring
      simp only [hprod, mul_add, Finset.sum_add_distrib]
      have hmem : x ∈ V := (Finset.mem_sdiff.mp hok.1).1
      have h1 : ∑ z, wR P z * fX z ^ 2 = P.S * Lz P ℓ s x ^ 2 := sq_incX P hN hS hok.2 hmem _
      have h2 : ∑ z, wR P z * fB z ^ 2 ≤ P.cB := by
        have : ∀ z, fB z ^ 2 = if P.isBase z.1 then
            P.cB ^ 2 * ((ℓ s (P.AB.act 0 (sB P ℓ e s) z.2.2.1)).toNat : ℝ) ^ 2 else 0 := by
          intro z; simp only [hfB]; split_ifs <;> ring
        simp only [this]
        rw [sum_wR_baseOnly P hS hN (fun y => P.cB ^ 2 * ((ℓ s (P.AB.act 0 (sB P ℓ e s) y)).toNat : ℝ) ^ 2)]
        have hle : ∑ y : P.AB.Y, (P.AB.μ y).toReal * (P.cB ^ 2 * ((ℓ s (P.AB.act 0 (sB P ℓ e s) y)).toNat : ℝ) ^ 2)
            ≤ P.cB ^ 2 := by
          calc _ ≤ ∑ y : P.AB.Y, (P.AB.μ y).toReal * P.cB ^ 2 := by
                refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                exact mul_le_of_le_one_right (sq_nonneg _)
                  (pow_le_one₀ (toNat_nonneg _) (toNat_le_one (ℓ s (P.AB.act 0 (sB P ℓ e s) y))))
            _ = P.cB ^ 2 := by rw [← Finset.sum_mul, Pool.P0092.sum_toReal_one P.AB.μ, one_mul]
        calc Pool.P0189.qB P * _ ≤ Pool.P0189.qB P * P.cB ^ 2 := mul_le_mul_of_nonneg_left hle hq0
          _ = P.cB := by rw [sq, ← mul_assoc, hqc, one_mul]
      have h3 : P.S * Lz P ℓ s x ^ 2 ≤ P.S := by
        rw [hLz]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _)
          (pow_le_one₀ (toNat_nonneg _) (toNat_le_one (ℓ s (P.arm x))))
      nlinarith [sq_nonneg (trueG P ℓ e s x)]
    · simp only [if_neg hok]; simp; positivity

end Freedman

section Good

variable (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P)

/-- A run sum of a quantity that reads the coins up to its own round is the path sum on the extended path. -/
theorem runSum_ext (G : ℕ → (ℕ → RC P) → ℝ)
    (hG : ∀ s (ω ω' : ℕ → RC P), Agree P ω ω' (s + 1) → G s ω = G s ω') :
    ∀ (T : ℕ) (ω : Fin T → RC P),
      Pool.P0092.runSum (fun s ω' => G s (Pool.P0187.ext P rc0 ω')) T ω
        = ∑ s ∈ range T, G s (Pool.P0187.ext P rc0 ω) := by
  intro T
  induction T with
  | zero => intro ω; simp [Pool.P0092.runSum]
  | succ T ih =>
    intro ω
    simp only [Pool.P0092.runSum]
    rw [ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun s hs => hG s _ _ ?_
    exact (Pool.P0187.ext_init_agree P rc0 ω).mono (by have := Finset.mem_range.mp hs; omega)

/-- The gated run sum of the member increments over `[a, b)`, `b ≤ T`, is the path sum of `Dfull`. -/
theorem runSum_gD_Dx (x : ι) (a b T : ℕ) (hbT : b ≤ T) (ω : Fin T → RC P) :
    Pool.P0092.runSum (Pool.P0139.gD (Dx P ℓ ωs φ rc0 x) (fun _ _ => true) a b) T ω
      = ∑ s ∈ Ico a b, Dfull P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x := by
  have h := runSum_ext P rc0 (fun s ω => if a ≤ s ∧ s < b then Dfull P ℓ ωs φ ω s x else 0)
    (fun s ω ω' hA => by simp only [Dfull_congr P ℓ ωs φ s x hA]) T ω
  have e : Pool.P0139.gD (Dx P ℓ ωs φ rc0 x) (fun _ _ => true) a b =
      fun s ω' => (fun s ω => if a ≤ s ∧ s < b then Dfull P ℓ ωs φ ω s x else 0) s (Pool.P0187.ext P rc0 ω') := by
    funext s ω'
    simp only [Pool.P0139.gD, Dx, and_true]
  rw [e, h, ← Finset.sum_filter]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **The good event**: for every copy and every horizon `m ≤ T` after its entry, the member's centred increments
since entry sum to less than Freedman's width. -/
def Good (L : ℝ) (T : ℕ) (ω : Fin T → RC P) : Prop :=
  ∀ x, ∀ m ≤ T, P.E x ≤ m →
    ∑ s ∈ Ico (P.E x) m, Dfull P ℓ ωs φ (Pool.P0187.ext P rc0 ω) s x
      < Pool.P0158.widV (∑ _s ∈ Ico (P.E x) m, ((P.S : ℝ) + P.cB)) (1 + P.cB) L

open Classical in
include hS hN in
/-- **The good event fails with probability `≤ |ι|·(T+1)·e^{−L}`.** -/
theorem prob_not_good (hLw : ∀ u x, P.Lw u x = 1) (hqc : Pool.P0189.qB P * P.cB = 1) {L : ℝ} (hL : 0 < L)
    (T : ℕ) :
    (∑ ω : Fin T → RC P, Pool.P0092.wgt (Pool.P0187.nu P hS hN) ω * if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1)
      ≤ (Fintype.card ι : ℝ) * ((T : ℝ) + 1) * Real.exp (-L) := by
  have hcB := cB_pos P hqc
  set I : Finset (ι × ℕ) := (univ ×ˢ range (T + 1)).filter (fun p => P.E p.1 ≤ p.2) with hI
  let f : ι × ℕ → (Fin T → RC P) → ℝ := fun p ω =>
    Pool.P0092.runSum (Pool.P0139.gD (Dx P ℓ ωs φ rc0 p.1) (fun _ _ => true) (P.E p.1) p.2) T ω -
      Pool.P0158.widV (∑ _s ∈ Ico (P.E p.1) p.2, ((P.S : ℝ) + P.cB)) (1 + P.cB) L
  have hstep : (∑ ω : Fin T → RC P, Pool.P0092.wgt (Pool.P0187.nu P hS hN) ω *
      if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1) ≤
      ∑ ω : Fin T → RC P, Pool.P0092.wgt (Pool.P0187.nu P hS hN) ω * if ∃ i ∈ I, (0 : ℝ) ≤ f i ω then 1 else 0 := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Pool.P0092.wgt_nonneg _ ω)
    by_cases hg : Good P ℓ ωs φ rc0 L T ω
    · rw [if_pos hg]; split_ifs <;> norm_num
    · rw [if_neg hg]
      have : ∃ i ∈ I, (0 : ℝ) ≤ f i ω := by
        unfold Good at hg
        push_neg at hg
        obtain ⟨x, m, hmT, hEm, hge⟩ := hg
        refine ⟨(x, m), ?_, ?_⟩
        · simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
          exact ⟨by omega, hEm⟩
        · simp only [f]
          rw [runSum_gD_Dx P ℓ ωs φ rc0 x (P.E x) m T hmT ω]
          linarith
      rw [if_pos this]
  refine hstep.trans ((Pool.P0092.probGe_exists_le (Pool.P0187.nu P hS hN) I f 0).trans ?_)
  have hone : ∀ i ∈ I, Pool.P0092.probGe (Pool.P0187.nu P hS hN) T (f i) 0 ≤ Real.exp (-L) := by
    intro i hi
    simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hi
    have h := Pool.P0158.interval_tailV (Pool.P0187.nu P hS hN) (Dx P ℓ ωs φ rc0 i.1) (fun _ _ => true)
      (incrV_Dx P ℓ ωs φ hS hN rc0 hLw hqc i.1) (fun _ => by have : (0 : ℝ) ≤ P.S := Nat.cast_nonneg _; linarith)
      (ρ := 1 + P.cB) (by linarith) hL (a := P.E i.1) (b := i.2) (T := T) (by omega) (fun _ _ _ => le_rfl)
    refine le_trans (Pool.P0092.probGe_mono _ fun ω hω => ?_) h
    simp only [f] at hω
    linarith
  calc ∑ i ∈ I, Pool.P0092.probGe (Pool.P0187.nu P hS hN) T (f i) 0 ≤ ∑ _i ∈ I, Real.exp (-L) :=
        Finset.sum_le_sum hone
    _ = (I.card : ℝ) * Real.exp (-L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * ((T : ℝ) + 1) * Real.exp (-L) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have : I.card ≤ Fintype.card ι * (T + 1) := by
          calc I.card ≤ (univ ×ˢ range (T + 1) : Finset (ι × ℕ)).card := Finset.card_filter_le _ _
            _ = Fintype.card ι * (T + 1) := by rw [Finset.card_product, Finset.card_univ, Finset.card_range]
        exact_mod_cast this

end Good

section Assembly

variable (hS : 0 < P.S) (hN : 0 < P.N) (rc0 : RC P)

theorem widV_mono {V V' ρ L : ℝ} (hL : 0 ≤ L) (hV : V ≤ V') : Pool.P0158.widV V ρ L ≤ Pool.P0158.widV V' ρ L := by
  unfold Pool.P0158.widV
  have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hV hL)
  linarith

/-- The probe width used at the checks: Freedman's width for the whole horizon. -/
noncomputable def Wd (L : ℝ) (T : ℕ) : ℝ := Pool.P0158.widV ((T : ℝ) * ((P.S : ℝ) + P.cB)) (1 + P.cB) L

/-- Every start-pool member set before `T` fits the layout. -/
def Fit (T : ℕ) (ω : ℕ → RC P) : Prop :=
  ∀ t < T, Places (P.occ (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t)))
    (Pool.P0095.members P.D P.Lv (sp P ℓ ω ωs φ t))

/-- **Concentration at the checks (discharges P0196's `hconc`)** on the good event and the fit event. -/
theorem conc_of_good {L : ℝ} (hL : 0 ≤ L) (hcB : 0 ≤ P.cB) {T : ℕ} (ω : Fin T → RC P)
    (hg : Good P ℓ ωs φ rc0 L T ω) (hfit : Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω)) (x : ι) (m : ℕ)
    (hEm : P.E x < m) (hmT : m < T)
    (hact : ∀ t, P.E x ≤ t → t < m → x ∈ active P ℓ (Pool.P0187.ext P rc0 ω) ωs φ t) :
    ∑ t ∈ Ico (P.E x) m, (((ℓ t (P.arm x)).toNat : ℝ) - bPol P ℓ (Pool.P0187.ext P rc0 ω) t)
      ≤ Pool.P0196.estGap P ℓ ωs φ (Pool.P0187.ext P rc0 ω) x m + Wd P L T := by
  set e := Pool.P0187.ext P rc0 ω
  have h1 := hg x m hmT.le hEm.le
  have hD : ∀ t ∈ Ico (P.E x) m, Dfull P ℓ ωs φ e t x = trueG P ℓ e t x - (incX P ℓ ωs φ e t x - incB P ℓ e t) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    unfold Dfull
    rw [if_pos ⟨hact t ht.1 ht.2, hfit t (by omega)⟩]
  rw [Finset.sum_congr rfl hD, Finset.sum_sub_distrib] at h1
  have hret : ∀ u, P.E x ≤ u → u < m → x ∉ (pool P ℓ e ωs φ u).aux := fun u h1 h2 =>
    (Finset.mem_sdiff.mp (hact u h1 h2)).2
  have hest : Pool.P0196.estGap P ℓ ωs φ e x m = ∑ u ∈ Ico (P.E x) m, (incX P ℓ ωs φ e u x - incB P ℓ e u) := by
    unfold Pool.P0196.estGap
    exact estGap_eq P ℓ ωs φ e x m hEm.le hret
  have hW : Pool.P0158.widV (∑ _s ∈ Ico (P.E x) m, ((P.S : ℝ) + P.cB)) (1 + P.cB) L ≤ Wd P L T := by
    unfold Wd
    apply widV_mono hL
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((m - P.E x : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : m - P.E x ≤ T)
    exact mul_le_mul_of_nonneg_right this (by have : (0 : ℝ) ≤ P.S := Nat.cast_nonneg _; linarith)
  rw [hest]
  unfold trueG at h1
  linarith

theorem probeVal_le_one (ω : ℕ → RC P) (u : ℕ) (y : Fin P.S) : Pool.P0187.probeVal P ℓ ωs φ ω u y ≤ 1 := by
  unfold Pool.P0187.probeVal
  split_ifs
  · rcases occAt P ℓ ωs φ ω u y with _ | x
    · norm_num
    · simp only []
      have := toNat_le_one (ℓ u (P.arm x)); have := bPol_nonneg' P ℓ ω u; linarith
  · norm_num

theorem probe_sum_le (ω : ℕ → RC P) (T : ℕ) :
    ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ ω t y ≤ (P.S : ℝ) * T :=
  (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => probeVal_le_one P ℓ ωs φ ω t y).trans
    (by simp [mul_comm])

open Classical in
include hS hN in
/-- **Probing term of P0181's process in expectation (P0166's C9, probing part).** Over i.i.d. round coins and for
fixed sampling/filter bits, with unit data weights (`Lw = 1`), `B̂` unbiased (`qB·cB = 1`) and margins `≤ Λb`, the
expected probing sum over `T` rounds is at most `(Λb + W + Bmin)·#{sampled copies entering before T}` plus
`S·T·(|ι|(T+1)e^{−L} + P(some start-pool member set before T does not fit the layout))`, with
`W = widV(T(S + cB), 1 + cB, L)` (Freedman's width, `≈ 2√(T(S + cB)L) + 2(1 + cB)L`). -/
theorem probe_expect_le (hD : 0 < P.D) (hLv : 0 < P.Lv) (hlev : ∀ r a, P.lev r a + 1 < P.Lv)
    (hB : 0 < P.Bmin) (hLw : ∀ u x, P.Lw u x = 1) (hqc : Pool.P0189.qB P * P.cB = 1)
    (Λb : ℝ) (hΛb : 0 ≤ Λb) (hΛ : ∀ x c, P.Λ x c ≤ Λb) {L : ℝ} (hL : 0 < L) (T : ℕ) :
    Pool.P0129.expect (Pool.P0187.nu P hS hN) T (fun ω =>
        ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω) t y)
      ≤ (Λb + Wd P L T + P.Bmin) * ((univ.filter (fun x => ωs x = true ∧ P.E x < T)).card : ℝ)
        + (P.S : ℝ) * T * ((Fintype.card ι : ℝ) * ((T : ℝ) + 1) * Real.exp (-L)
          + ∑ ω : Fin T → RC P, Pool.P0092.wgt (Pool.P0187.nu P hS hN) ω *
              if Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1) := by
  have hcB := cB_pos P hqc
  set ν := Pool.P0187.nu P hS hN
  set A := (Λb + Wd P L T + P.Bmin) * ((univ.filter (fun x => ωs x = true ∧ P.E x < T)).card : ℝ) with hA
  have hW0 : 0 ≤ Wd P L T := by
    unfold Wd Pool.P0158.widV
    have := Real.sqrt_nonneg ((T : ℝ) * ((P.S : ℝ) + P.cB) * L)
    have : 0 ≤ (1 + P.cB) * L := by positivity
    linarith
  have hA0 : 0 ≤ A := by
    have : (0 : ℝ) ≤ P.Bmin := Nat.cast_nonneg _
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  -- pathwise bound
  have hpath : ∀ ω : Fin T → RC P,
      ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω) t y
        ≤ A + (P.S : ℝ) * T * ((if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1) +
            (if Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1)) := by
    intro ω
    by_cases hg : Good P ℓ ωs φ rc0 L T ω
    · by_cases hf : Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω)
      · rw [if_pos hg, if_pos hf]
        simp only [add_zero, mul_zero]
        exact probe_total_le_sampled P ℓ ωs φ hD hLv hlev (Pool.P0187.ext P rc0 ω) T hB Λb
          (Wd P L T) (by linarith) hΛ hf
          (fun x _ m h1 h2 hact _ => conc_of_good P ℓ ωs φ rc0 hL.le hcB.le ω hg hf x m h1 h2 hact)
      · rw [if_neg hf]
        have := probe_sum_le P ℓ ωs φ (Pool.P0187.ext P rc0 ω) T
        split_ifs <;> nlinarith
    · rw [if_neg hg]
      have := probe_sum_le P ℓ ωs φ (Pool.P0187.ext P rc0 ω) T
      have hST : (0 : ℝ) ≤ (P.S : ℝ) * T := by positivity
      split_ifs <;> nlinarith
  unfold Pool.P0129.expect
  calc ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
        ∑ t ∈ range T, ∑ y : Fin P.S, Pool.P0187.probeVal P ℓ ωs φ (Pool.P0187.ext P rc0 ω) t y
      ≤ ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω * (A + (P.S : ℝ) * T *
          ((if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1) +
            (if Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpath ω) (Pool.P0092.wgt_nonneg ν ω)
    _ = A + (P.S : ℝ) * T * ((∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
            if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1) +
          ∑ ω : Fin T → RC P, Pool.P0092.wgt ν ω *
            if Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1) := by
        have e : ∀ ω : Fin T → RC P, Pool.P0092.wgt ν ω * (A + (P.S : ℝ) * T *
            ((if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1) +
              (if Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1)))
            = A * Pool.P0092.wgt ν ω + (P.S : ℝ) * T * (Pool.P0092.wgt ν ω *
                if Good P ℓ ωs φ rc0 L T ω then (0 : ℝ) else 1)
              + (P.S : ℝ) * T * (Pool.P0092.wgt ν ω *
                if Fit P ℓ ωs φ T (Pool.P0187.ext P rc0 ω) then (0 : ℝ) else 1) := fun ω => by ring
        rw [Finset.sum_congr rfl (fun ω _ => e ω), Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Pool.P0092.sum_wgt]
        ring
    _ ≤ _ := by
        have hST : (0 : ℝ) ≤ (P.S : ℝ) * T := by positivity
        have := prob_not_good P ℓ ωs φ hS hN rc0 hLw hqc hL T
        nlinarith

end Assembly

end Pool.P0204
