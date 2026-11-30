import Pool.P0104.Machine
import Pool.P0027.Statement

/-!
# The one-free-observation threaded machine (a wrapper around P0104's K-query machine)

* `varm`, `pv p`: virtual per-copy arms (copy `c` is virtual arm `c + 1`; virtual arm `0` is no copy). P0104's
  machine with virtual arms has the same states and the same update; only its queries name copies, not arms.
* `vbits`: the virtual bits fed to the K-query machine. The observed bit goes on the slots whose virtual arm is the
  observed slot's (on valid data: exactly the observed copy; an empty slot credits no copy), `false` elsewhere.
* `Zw`, `fomν`, `fomν_apply`: a day's coin is P0104's day coin and an independent uniform slot for the next day.
* **`fom p`**: a `P0064.QCoinAlg n 1`. It plays P0104's Hedge over the pool (real arms), observes the real arm of
  the stored slot's occupant, and feeds P0104's machine (with virtual arms) the virtual bits.
* `playBlind_fom`: it is play-blind (P0027).
* `memBits_fom_le`: P0104's memory bound plus `log₂ Ns`.
-/

namespace Pool.P0128

open Finset Pool.P0104 Pool.P0064
open scoped ENNReal

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

/-- Virtual arms: copy `c` is the virtual arm `c + 1`; the virtual arm `0` is no copy (empty slots). -/
noncomputable def varm (c : ι) : Fin (Fintype.card ι + 1) := (Fintype.equivFin ι c).succ

omit [DecidableEq ι] [LinearOrder ι] in
theorem varm_inj : Function.Injective (varm (ι := ι)) := fun a b h => by
  unfold varm at h; exact (Fintype.equivFin ι).injective (Fin.succ_injective _ h)

omit [DecidableEq ι] [LinearOrder ι] in
theorem varm_ne_zero (c : ι) : varm c ≠ 0 := Fin.succ_ne_zero _

/-- The machine parameters with virtual arms (all other fields unchanged). -/
noncomputable def pv : Prm (Fintype.card ι + 1) ι where
  E := p.E
  thr0 := p.thr0
  arm := varm
  D := p.D
  Lv := p.Lv
  Bt := p.Bt
  lev := p.lev
  θ := p.θ
  R := p.R
  K := p.K
  Lf := p.Lf
  L := p.L
  η := p.η
  δ := p.δ
  Ns := p.Ns
  TT := p.TT
  NN := p.NN
  MM := p.MM

/-- The virtual bits fed to the K-query machine: the observed bit at every slot whose virtual arm is the observed
slot's, `false` elsewhere. On valid data the occupied slots carry distinct copies, so only the observed copy is
credited; an empty observed slot credits no copy. -/
noncomputable def vbits (x : Raw (pv p)) (y : Fin p.Ns) (b : Bool) : Fin p.Ns → Bool := fun k =>
  if qry (pv p) x k = qry (pv p) x y then b else false

/-- The day coin of the wrapper: the K-query machine's day coin and the next day's slot. -/
abbrev Zw := (Jd (pv p) → Bool) × Fin p.Ns

/-- The wrapper's day-coin law: the K-query machine's day coin (P0104's `qd`) and an independent uniform slot. -/
noncomputable def fomν [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) : PMF (Zw p) :=
  PMF.ofFintype (fun zy => ENNReal.ofReal (Pool.P0051.bernWt (qd (pv p) ps q) zy.1 / p.Ns)) (by
    have hNs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun zy _ => div_nonneg
      (Pool.P0051.bernWt_nonneg (qd_mem (pv p) hps hq) zy.1) hNs.le)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (∑ x : Jd (pv p) → Bool, (p.Ns : ℝ) * (Pool.P0051.bernWt (qd (pv p) ps q) x / p.Ns)) =
        ∑ x : Jd (pv p) → Bool, Pool.P0051.bernWt (qd (pv p) ps q) x from
      Finset.sum_congr rfl fun x _ => by field_simp]
    rw [Pool.P0051.sum_bernWt, ENNReal.ofReal_one])

theorem fomν_apply [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (zy : Zw p) :
    (fomν p hps hq zy).toReal = Pool.P0051.bernWt (qd (pv p) ps q) zy.1 / p.Ns := by
  have hNs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
  unfold fomν
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg
    (Pool.P0051.bernWt_nonneg (qd_mem (pv p) hps hq) zy.1) hNs.le)]

open Classical in
/-- **The one-free-observation machine** (a `P0064.QCoinAlg n 1`): P0104's threaded machine with virtual per-copy
arms, observing the occupant of one pre-drawn uniform slot per day and feeding the K-query machine the virtual bits
(`vbits`). It plays P0104's Hedge over the pool (real arms). The initial stored slot is the fixed slot `0`, not a
uniform draw, so day `0`'s observation is not uniform; day `0` belongs to no FO unit (unit `a` is day `a + 1`, whose
slot is drawn by day `a`'s coin, `runW_snd`), so it is unused by the identification. -/
noncomputable def fom [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    QCoinAlg n 1 where
  S := St (pv p) × Fin p.Ns
  Z := Zw p
  ν := fomν p hps hq
  s0 := ((mach (pv p) hps hq).s0, 0)
  play _ s := playL p s.1.1
  query _ s _ := qry p s.1.1 s.2
  upd t s o z := ((mach (pv p) hps hq).upd t s.1 (vbits p s.1.1 s.2 (o 0)) z.1, z.2)

/-- **Play-blind**: the update never reads the played arm or its loss bit. -/
theorem playBlind_fom [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    Pool.P0027.PlayBlind (fom p hps hq).toQ := fun _ _ _ _ _ _ => rfl

open Classical in
/-- **Memory**: P0104's bound plus `log₂ Ns` for the stored slot. The update reads the day index (P0104's machine is
clocked), so this counts no clock; a homogeneous version (P0001's `withClock`, as used by P0027) costs
`log₂ (T + 1)` more bits. -/
theorem memBits_fom_le [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (fom p hps hq).toQ.memBits ≤
      p.Ns * Real.logb 2 (Fintype.card ι * 2 ^ (p.Lt + 1) * p.HB + 1) +
        (p.Ns * p.Ns : ℕ) * Real.logb 2 (p.TT + 1) + Real.logb 2 p.Ns := by
  rw [memBits_toQ]
  have h1 := memBits_mach_le (pv p) (n := Fintype.card ι + 1) hps hq
  rw [memBits_toQ] at h1
  have h1' : Real.logb 2 (Fintype.card (St (pv p))) ≤
      p.Ns * Real.logb 2 (Fintype.card ι * 2 ^ (p.Lt + 1) * p.HB + 1) +
        (p.Ns * p.Ns : ℕ) * Real.logb 2 (p.TT + 1) := by
    convert h1 using 3 <;> rfl
  have hcard : Fintype.card (fom p hps hq).S = Fintype.card (St (pv p)) * p.Ns := by
    rw [show Fintype.card (fom p hps hq).S = Fintype.card (St (pv p) × Fin p.Ns) from
      Fintype.card_congr (Equiv.refl _), Fintype.card_prod, Fintype.card_fin]
  have hpos : 0 < Fintype.card (St (pv p)) :=
    Fintype.card_pos_iff.2 ⟨(mach (pv p) hps hq).s0⟩
  have hNs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
  rw [hcard, Nat.cast_mul, Real.logb_mul (by exact_mod_cast hpos.ne') hNs.ne']
  linarith

end Pool.P0128
