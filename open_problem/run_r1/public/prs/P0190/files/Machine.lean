import Pool.P0181.Proc
import Pool.P0104.Basic
import Pool.P0173.StepClass

/-!
# A finite-state homogeneous coin algorithm for P0181's round-level process (P0166's C10, definition + memory)

* `MPar`: P0181's parameters `P` plus integer data weights `mw` (intended `S·Lw = mw`), the stored filter levels
  `Lf`, the capacity `Ns`, caps `TT` (table), `TB` (BASE count), `Tc` (clock), and the coin probabilities `ps`
  (sampling) and `q` (filter bits).
* `pp m`: P0104's parameters with one Hedge level, `NN = 1`, `MM = TB`, so a copy's code decodes (`P0104.decH`) to a
  pair (retired flag `retF : Fin 2`, BASE count at entry `kE : Fin (TB + 1)`). P0104's Hedge is not used.
* State `St m`: P0104's bounded pool state (start pools of the round, pairwise table `c d ↦` data of `c` since the
  entry of `d`, codes), BASE's state, BASE's loss count, ALG's state, the clock (capped at `Tc`).
* Action coin `Yc m` = (position, ALG's draw coin, BASE's action coin): this is the coin `CoinAlg.toMachine` stores,
  so it is small. Update coin `Zc m` = (BASE's update coin, P0104's day bits: filter bits of the merges at the end of
  the round, sampling bits of the copies entering at the next round); it is not stored.
* `playM` (clock `≥ 1`): slot position ⟹ the active occupant's arm, else BASE's action; BASE position ⟹ BASE's action; otherwise
  ALG's draw (`none` ⟹ BASE's action). As P0181's `play`.
* `updM`: data increments `βM` (retired: `1`; the occupant of the drawn position: `mw·b`, `b` the observed bit),
  rule (b″) `rhM` read off the table, the BASE count and the clock, retirement `retN`, P0104-style merges with cover
  data rebuilt from the table (`Cm`) and the round's filter bits, P0065's inheritance and sampling for the next round
  (`poolUpd`), BASE updated on BASE positions, ALG updated on exploitation positions, clock `+1`.
* **`mach m`**: the `P0050.CoinAlg`; **`mach_hom`**: it is homogeneous (P0173's `CoinHom`); `poolUpd_valid`,
  `validate_poolUpd`, `poolUpd_code`.
* **`memBits_mach`** (exact) and **`memBits_mach_le`**: BASE's bits plus
  `Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂(TB+1) + log₂|σA| + log₂(Tc+1) + log₂ S + log₂ N`.

**Time shift.** Machine round `0` (clock `0`) is a dummy round: it plays BASE's action, updates nothing but the pool,
and its update samples the copies entering at process round `0` (`initPool`, as P0104's `initRaw` for day `0`).
Machine round `t ≥ 1` runs P0181's process round `rd s = t − 1` (losses of machine round `t`). So copies entering at
process round `0` are supported; the sampling bit of copy `c` is read from the update coin of machine round `E c`.

**Intended regime (NOT enforced by `MPar`; the definitions and the memory bound hold for all parameters).** The
machine is designed to run P0181's process on a horizon of `T` machine rounds only under all of the following, which
the follow-up correspondence must assume; outside them it saturates, truncates or resets:
* integer data weights `S·Lw u x = mw u x` (the table stores the data `mw·b` and `1` per retired round as naturals);
* caps: `Tc ≥ T` (in particular `Tc ≥ 1`, needed by the time shift itself: with `Tc = 0` the clock stays `0`, so
  every round is the dummy round and nothing is learned; else the clock freezes at `Tc` and the merge schedule
  `Bt r ∣ u+1`, the (b″) schedule `Bmin ∣ u+1`, `mw u`, `Λ x u` read a frozen round), `TB ≥` the number of BASE rounds (`TB ≥ T` suffices; else the
  BASE count saturates), `TT ≥` the largest data since entry (`TT ≥ T·max(1, max mw)` suffices; else table entries
  saturate);
* P0104's regime: `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`, `lev r a ≤ Lf` (else the filter bits of higher levels are
  `false` and such merges cover nobody);
* capacity: at most `Ns` copies present (else P0104's `validate` resets the pool data), i.e. fitting paths only.

No correspondence with P0181's process is proved here (follow-up).
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0065 Pool.P0052

namespace Pool.P0190

/-- Machine parameters on top of P0181's process parameters. -/
structure MPar (n : ℕ) (ι : Type) [LinearOrder ι] [Fintype ι] where
  P : Pool.P0181.Par n ι
  mw : ℕ → ι → ℕ
  Lf : ℕ
  Ns : ℕ
  TT : ℕ
  TB : ℕ
  Tc : ℕ
  ps : ℝ
  q : ℝ
  hps : 0 ≤ ps ∧ ps ≤ 1
  hq : 0 ≤ q ∧ q ≤ 1
  [fA : Fintype P.σA]
  [nS : NeZero P.S]
  [nN : NeZero P.N]

attribute [scoped instance] MPar.fA MPar.nS MPar.nN

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : MPar n ι)

/-- The P0104 parameters used for the pool part (one Hedge level, codes `Fin 2 × Fin (TB+1)`). -/
def pp : Pool.P0104.Prm n ι where
  E := m.P.E
  thr0 := m.P.thr0
  arm := m.P.arm
  D := m.P.D
  Lv := m.P.Lv
  Bt := m.P.Bt
  lev := m.P.lev
  θ := m.P.θ
  R := m.P.R
  K := m.P.K
  Lf := m.Lf
  L := 0
  η := 0
  δ := 1
  Ns := m.Ns
  TT := m.TT
  NN := 1
  MM := m.TB

abbrev Raw := Pool.P0104.Raw (pp m)

/-- Start-pool members stored in the raw data. -/
noncomputable def memb (x : Raw m) : Finset ι := Pool.P0095.members m.P.D m.P.Lv (Pool.P0104.pl (pp m) x)

/-- With `0 < D` and `0 < Lv` every stored sub-pool is some `(r, ℓ)` with `r < D`, `ℓ < Lv`, so the stored members
are exactly the copies present in the raw data. -/
theorem memb_eq_U (hD : 0 < m.P.D) (hLv : 0 < m.P.Lv) (x : Raw m) : memb m x = Pool.P0078.U x := by
  ext c
  simp only [memb, Pool.P0095.members, Finset.mem_biUnion, Finset.mem_range, Pool.P0078.mem_U]
  constructor
  · rintro ⟨r, _, l, _, hc⟩
    unfold Pool.P0104.pl at hc
    split_ifs at hc
    · exact ⟨_, hc⟩
    · simp at hc
  · rintro ⟨k, hk⟩
    have hLt : (pp m).Lt + 1 = m.P.D * m.P.Lv := Pool.P0104.Lt_succ (pp m) hD hLv
    have hkD : k.1 < m.P.D * m.P.Lv := hLt ▸ k.2
    refine ⟨k.1 / m.P.Lv, (Nat.div_lt_iff_lt_mul hLv).2 hkD, k.1 % m.P.Lv, Nat.mod_lt _ hLv, ?_⟩
    have hk' : k.1 / m.P.Lv * m.P.Lv + k.1 % m.P.Lv = k.1 := Nat.div_add_mod' _ _
    unfold Pool.P0104.pl
    have hlt : k.1 / m.P.Lv * (pp m).Lv + k.1 % m.P.Lv < (pp m).Lt + 1 := by
      show k.1 / m.P.Lv * m.P.Lv + k.1 % m.P.Lv < _
      rw [hk']; exact k.2
    rw [dif_pos ⟨Nat.mod_lt _ hLv, hlt⟩]
    have : (⟨k.1 / m.P.Lv * (pp m).Lv + k.1 % m.P.Lv, hlt⟩ : Fin ((pp m).Lt + 1)) = k := Fin.ext hk'
    rw [this]; exact hk

/-- Retired flag of a copy. -/
def retF (x : Raw m) (c : ι) : Fin 2 := (Pool.P0104.decH (pp m) (x.2.2 c) 0).1

/-- BASE count at the entry of a copy. -/
def kE (x : Raw m) (c : ι) : Fin (m.TB + 1) := (Pool.P0104.decH (pp m) (x.2.2 c) 0).2

/-- Retired members. -/
noncomputable def retS (x : Raw m) : Finset ι := (memb m x).filter fun c => retF m x c = 1

/-- Active members. -/
noncomputable def actv (x : Raw m) : Finset ι := memb m x \ retS m x

/-- Machine state. -/
abbrev St := Pool.P0104.St (pp m) × m.P.AB.S × Fin (m.TB + 1) × m.P.σA × Fin (m.Tc + 1)

/-- Action coin. -/
abbrev Yc := Fin m.P.S × Fin m.P.N × m.P.AB.Y

/-- Update coin. -/
abbrev Zc := m.P.AB.Z × (Pool.P0104.Jd (pp m) → Bool)

/-- The process round run by the machine round with clock `c ≥ 1` is `c − 1`; machine round `0` (clock `0`) is a dummy
round that only samples the copies entering at process round `0`. -/
def rd (s : St m) : ℕ := (s.2.2.2.2 : ℕ) - 1

/-- BASE's action. -/
def bA (s : St m) (y : Yc m) : Fin n := m.P.AB.act 0 s.2.1 y.2.2

/-- The arm of an ALG choice (`none` = BASE). -/
def armM (s : St m) (y : Yc m) : Option ι → Fin n
  | some c => m.P.arm c
  | none => bA m s y

/-- The slot outcome: the occupant of the drawn position if it is an active member. -/
noncomputable def occM (s : St m) (y : Yc m) : Option ι :=
  match m.P.occ (memb m s.1.1) y.1 with
  | some c => if c ∈ retS m s.1.1 then none else some c
  | none => none

/-- ALG's choice. -/
noncomputable def chM (s : St m) (y : Yc m) : Option ι := m.P.draw s.2.2.2.1 (actv m s.1.1) y.2.1

/-- **The play.** In the dummy round (clock `0`) BASE's action (BASE is not updated). -/
noncomputable def playM (s : St m) (y : Yc m) : Fin n :=
  if (s.2.2.2.2 : ℕ) = 0 then bA m s y
  else if m.P.isSlot y.1 then armM m s y (occM m s y)
  else if m.P.isBase y.1 then bA m s y
  else armM m s y (chM m s y)

/-- Data increments of the round (observed bit `b`). -/
noncomputable def βM (s : St m) (y : Yc m) (b : Bool) (c : ι) : ℕ :=
  if c ∈ retS m s.1.1 then 1
  else if m.P.occ (memb m s.1.1) y.1 = some c then m.mw (rd m s) c * b.toNat else 0

/-- BASE count after the round. -/
def kBn (s : St m) (y : Yc m) (b : Bool) : ℕ :=
  if m.P.isBase y.1 then (s.2.2.1 : ℕ) + b.toNat else s.2.2.1

/-- Retirement rule (b″) of the round, read off the stored data. -/
noncomputable def rhM (s : St m) (y : Yc m) (b : Bool) (c : ι) : Bool :=
  decide (m.P.Bmin ∣ rd m s + 1) &&
    decide (m.P.Λ c (rd m s) ≤ (((s.1.1.2.1 c c : ℕ) + βM m s y b c : ℕ) : ℝ) -
      (m.P.cB * (kBn m s y b : ℝ) - m.P.cB * ((kE m s.1.1 c : ℕ) : ℝ)))

/-- Retired members after the round. -/
noncomputable def retN (s : St m) (y : Yc m) (b : Bool) : Finset ι :=
  retS m s.1.1 ∪ (memb m s.1.1).filter fun c => rhM m s y b c = true

/-- The pool part of the update (P0104's `unitEnd` with codes = (retired, BASE count at entry)). -/
noncomputable def poolUpd (s : St m) (y : Yc m) (b : Bool) (j : Pool.P0104.Jd (pp m) → Bool) : Raw m :=
  let x := s.1.1
  let u : ℕ := rd m s
  let U := Pool.P0078.U x
  let Dt : ι → ι → ℕ := fun c d => (x.2.1 c d : ℕ) + βM m s y b c
  let P1 : ℕ → ℕ → Finset ι := fun r =>
    if m.P.Bt r ∣ u + 1 then
      mergeUpTo m.P.E (Pool.P0104.Cm (pp m) U Dt u) m.P.θ m.P.R m.P.K (Pool.P0104.φz (pp m) j r) u
        (m.P.lev r u) (Pool.P0104.pl (pp m) x r)
    else Pool.P0104.pl (pp m) x r
  let P2 := startPools m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt (Pool.P0104.ωz (pp m) j) (u + 1) P1
  let Q := Pool.P0104.mkP (pp m) P2
  let U2 := Finset.univ.biUnion Q
  (Q,
   fun c d => if c ∈ U2 ∧ d ∈ U2 ∧ c ∈ U ∧ d ∈ U then Pool.P0104.capF m.TT (Dt c d) else 0,
   fun c => if c ∈ U2 then
      Pool.P0104.encH (pp m) (fun _ => if c ∈ U then
        ((if c ∈ retN m s y b then 1 else 0), kE m x c)
        else (0, Pool.P0104.capF m.TB (kBn m s y b)))
     else 0)

open Classical in
/-- The raw pool update vanishes off its own pool, so it is valid as soon as it fits. -/
theorem poolUpd_valid (s : St m) (y : Yc m) (b : Bool) (j : Pool.P0104.Jd (pp m) → Bool)
    (h : (Pool.P0078.U (poolUpd m s y b j)).card ≤ m.Ns) : Pool.P0078.Valid m.Ns (poolUpd m s y b j) := by
  refine ⟨h, fun c d hcd => ?_, fun c hc => ?_⟩
  · show (if c ∈ Pool.P0078.U (poolUpd m s y b j) ∧ d ∈ Pool.P0078.U (poolUpd m s y b j) ∧ _ then _ else 0) = 0
    refine if_neg ?_
    rintro ⟨h1, h2, -⟩
    rcases hcd with h' | h'
    · exact h' h1
    · exact h' h2
  · show (if c ∈ Pool.P0078.U (poolUpd m s y b j) then _ else 0) = 0
    exact if_neg hc

open Classical in
theorem validate_poolUpd (s : St m) (y : Yc m) (b : Bool) (j : Pool.P0104.Jd (pp m) → Bool)
    (h : (Pool.P0078.U (poolUpd m s y b j)).card ≤ m.Ns) :
    (Pool.P0104.validate (pp m) (poolUpd m s y b j)).1 = poolUpd m s y b j := by
  unfold Pool.P0104.validate
  split
  · rfl
  · next hv => exact absurd (poolUpd_valid m s y b j h) hv

/-- Codes after the round: a continuing member keeps its BASE count at entry and gets the new retired flag; a new
member starts not retired with BASE's count after the round. -/
theorem poolUpd_code (s : St m) (y : Yc m) (b : Bool) (j : Pool.P0104.Jd (pp m) → Bool) {c : ι}
    (hc : c ∈ Pool.P0078.U (poolUpd m s y b j)) :
    Pool.P0104.decH (pp m) ((poolUpd m s y b j).2.2 c) 0 =
      if c ∈ Pool.P0078.U s.1.1 then ((if c ∈ retN m s y b then 1 else 0), kE m s.1.1 c)
      else (0, Pool.P0104.capF m.TB (kBn m s y b)) := by
  show Pool.P0104.decH (pp m) (if c ∈ Pool.P0078.U (poolUpd m s y b j) then Pool.P0104.encH (pp m) _ else 0) 0 = _
  rw [if_pos hc, Pool.P0104.decH_encH]
  congr

/-- The pool after the dummy round: the copies entering at process round `0` that the day bits sample, not retired,
with BASE count `0` at entry, and a zero table (P0104's `initRaw` with these codes). -/
noncomputable def initPool (j : Pool.P0104.Jd (pp m) → Bool) : Raw m :=
  let Q := Pool.P0104.mkP (pp m)
    (startPools m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt (Pool.P0104.ωz (pp m) j) 0 (fun _ _ => ∅))
  (Q, fun _ _ => 0, fun c => if c ∈ Finset.univ.biUnion Q then Pool.P0104.encH (pp m) (fun _ => (0, 0)) else 0)

open Classical in
theorem initPool_valid (j : Pool.P0104.Jd (pp m) → Bool) (h : (Pool.P0078.U (initPool m j)).card ≤ m.Ns) :
    Pool.P0078.Valid m.Ns (initPool m j) :=
  ⟨h, fun _ _ _ => rfl, fun c hc => if_neg hc⟩

open Classical in
theorem validate_initPool (j : Pool.P0104.Jd (pp m) → Bool) (h : (Pool.P0078.U (initPool m j)).card ≤ m.Ns) :
    (Pool.P0104.validate (pp m) (initPool m j)).1 = initPool m j := by
  unfold Pool.P0104.validate
  split
  · rfl
  · next hv => exact absurd (initPool_valid m j h) hv

/-- **The update.** Dummy round (clock `0`): sample the copies entering at process round `0`; nothing else changes.
Otherwise one round of P0181's process (round `rd s = clock − 1`). -/
noncomputable def updM (s : St m) (y : Yc m) (b : Bool) (z : Zc m) : St m :=
  if (s.2.2.2.2 : ℕ) = 0 then
    (Pool.P0104.validate (pp m) (initPool m z.2), s.2.1, s.2.2.1, s.2.2.2.1, Pool.P0104.capF m.Tc 1)
  else
  (Pool.P0104.validate (pp m) (poolUpd m s y b z.2),
   (if m.P.isBase y.1 then m.P.AB.upd 0 s.2.1 y.2.2 b z.1 else s.2.1),
   Pool.P0104.capF m.TB (kBn m s y b),
   (if Pool.P0181.isExp m.P y.1 then
      m.P.updA s.2.2.2.1 (actv m s.1.1) y.2.1 (chM m s y) b else s.2.2.2.1),
   Pool.P0104.capF m.Tc ((s.2.2.2.2 : ℕ) + 1))

/-- Action-coin law: uniform position, uniform draw coin, BASE's action law. -/
noncomputable def μM : PMF (Yc m) :=
  (Pool.P0015.unif m.P.S (NeZero.pos _)).bind fun a =>
    (Pool.P0015.unif m.P.N (NeZero.pos _)).bind fun d => m.P.AB.μ.map fun yb => (a, d, yb)

/-- Update-coin law: BASE's update law and P0104's day bits. -/
noncomputable def νM : PMF (Zc m) :=
  m.P.AB.ν.bind fun zb =>
    (Pool.P0051.bernVec (Pool.P0104.qd (pp m) m.ps m.q) (Pool.P0104.qd_mem (pp m) m.hps m.hq)).map
      fun j => (zb, j)

open Classical in
/-- **The machine** (homogeneous: the rules ignore the round index; the clock is in the state). -/
noncomputable def mach : CoinAlg n where
  S := St m
  Y := Yc m
  Z := Zc m
  μ := μM m
  ν := νM m
  s0 := (⟨Pool.P0104.emptyRaw (pp m), Pool.P0104.valid_empty (pp m)⟩, m.P.AB.s0, 0, m.P.sA0, 0)
  act _ s y := playM m s y
  upd _ s y b z := updM m s y b z

theorem mach_hom : Pool.P0173.CoinHom (mach m) := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-! ### Memory -/



open Classical in
theorem card_state :
    Fintype.card (mach m).toMachine.State =
      (Fintype.card (Pool.P0104.St (pp m)) * (m.TB + 1) * Fintype.card m.P.σA * (m.Tc + 1) * m.P.S * m.P.N) *
        (Fintype.card m.P.AB.S * Fintype.card m.P.AB.Y) := by
  rw [show Fintype.card (mach m).toMachine.State = Fintype.card (St m × Yc m) from
    Fintype.card_congr (Equiv.refl _)]
  simp only [St, Yc, Fintype.card_prod, Fintype.card_fin]
  ring

open Classical in
theorem card_base : Fintype.card m.P.AB.toMachine.State = Fintype.card m.P.AB.S * Fintype.card m.P.AB.Y := by
  rw [show Fintype.card m.P.AB.toMachine.State = Fintype.card (m.P.AB.S × m.P.AB.Y) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_prod]

open Classical in
/-- **Memory**: BASE's bits plus the pool state (P0078's count), BASE's count, ALG's state, the clock and the
position/draw coins. -/
theorem memBits_mach :
    (mach m).toMachine.memBits = m.P.AB.toMachine.memBits +
      (Real.logb 2 (Fintype.card (Pool.P0104.St (pp m))) + Real.logb 2 (m.TB + 1) +
        Real.logb 2 (Fintype.card m.P.σA) + Real.logb 2 (m.Tc + 1) + Real.logb 2 m.P.S + Real.logb 2 m.P.N) := by
  unfold Machine.memBits
  have hA : 0 < Fintype.card m.P.AB.S * Fintype.card m.P.AB.Y :=
    Nat.mul_pos (Fintype.card_pos_iff.2 ⟨m.P.AB.s0⟩)
      (Fintype.card_pos_iff.2 ⟨(m.P.AB.μ.support_nonempty).some⟩)
  have h1 : 0 < Fintype.card (Pool.P0104.St (pp m)) :=
    Fintype.card_pos_iff.2 ⟨⟨Pool.P0104.emptyRaw (pp m), Pool.P0104.valid_empty (pp m)⟩⟩
  have h2 : 0 < Fintype.card m.P.σA := Fintype.card_pos_iff.2 ⟨m.P.sA0⟩
  have hS : 0 < m.P.S := NeZero.pos _
  have hN : 0 < m.P.N := NeZero.pos _
  rw [card_state, card_base]
  have r1 : (0 : ℝ) < Fintype.card (Pool.P0104.St (pp m)) := by exact_mod_cast h1
  have r2 : (0 : ℝ) < Fintype.card m.P.σA := by exact_mod_cast h2
  have rS : (0 : ℝ) < m.P.S := by exact_mod_cast hS
  have rN : (0 : ℝ) < m.P.N := by exact_mod_cast hN
  have rA : (0 : ℝ) < (Fintype.card m.P.AB.S * Fintype.card m.P.AB.Y : ℕ) := by exact_mod_cast hA
  have rB : (0 : ℝ) < (m.TB : ℝ) + 1 := by positivity
  have rC : (0 : ℝ) < (m.Tc : ℝ) + 1 := by positivity
  push_cast at rA ⊢
  rw [Real.logb_mul (by positivity) rA.ne', Real.logb_mul (by positivity) rN.ne',
    Real.logb_mul (by positivity) rS.ne', Real.logb_mul (by positivity) rC.ne',
    Real.logb_mul (by positivity) r2.ne', Real.logb_mul r1.ne' rB.ne']
  ring

open Classical in
theorem memBits_mach_le :
    (mach m).toMachine.memBits ≤ m.P.AB.toMachine.memBits +
      (m.Ns * Real.logb 2 (Fintype.card ι * 2 ^ ((pp m).Lt + 1) * (2 * (m.TB + 1)) + 1) +
        (m.Ns * m.Ns : ℕ) * Real.logb 2 (m.TT + 1) + Real.logb 2 (m.TB + 1) +
        Real.logb 2 (Fintype.card m.P.σA) + Real.logb 2 (m.Tc + 1) + Real.logb 2 m.P.S + Real.logb 2 m.P.N) := by
  rw [memBits_mach]
  have hcard := Pool.P0078.card_PState_le (ι := ι) (Lt := (pp m).Lt) (Ns := m.Ns) (TT := m.TT) (BB := (pp m).BB)
  have hBB : (pp m).BB + 1 = 2 * (m.TB + 1) := by
    rw [(pp m).BB_succ]; simp [Pool.P0104.Prm.HB, pp]
  have hcard' : Fintype.card (Pool.P0104.St (pp m)) ≤
      (Fintype.card ι * 2 ^ ((pp m).Lt + 1) * (2 * (m.TB + 1)) + 1) ^ m.Ns * (m.TT + 1) ^ (m.Ns * m.Ns) :=
    calc _ ≤ _ := hcard
      _ = _ := by rw [hBB]
  have h1 : 0 < Fintype.card (Pool.P0104.St (pp m)) :=
    Fintype.card_pos_iff.2 ⟨⟨Pool.P0104.emptyRaw (pp m), Pool.P0104.valid_empty (pp m)⟩⟩
  have hle : Real.logb 2 (Fintype.card (Pool.P0104.St (pp m))) ≤
      m.Ns * Real.logb 2 (Fintype.card ι * 2 ^ ((pp m).Lt + 1) * (2 * (m.TB + 1)) + 1) +
        (m.Ns * m.Ns : ℕ) * Real.logb 2 (m.TT + 1) := by
    calc Real.logb 2 (Fintype.card (Pool.P0104.St (pp m)))
        ≤ Real.logb 2 (((Fintype.card ι * 2 ^ ((pp m).Lt + 1) * (2 * (m.TB + 1)) + 1) ^ m.Ns *
            (m.TT + 1) ^ (m.Ns * m.Ns) : ℕ)) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1)
          exact_mod_cast hcard'
      _ = _ := by
          push_cast
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
          push_cast; ring
  linarith

end Pool.P0190
