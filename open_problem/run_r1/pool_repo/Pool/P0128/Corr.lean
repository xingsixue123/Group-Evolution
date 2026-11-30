import Pool.P0128.Machine
import Pool.P0113.Corr
import Pool.P0125.Homog
import Pool.P0095.FOProc

/-!
# The wrapper runs the one-free-observation process

* `runW`, `runW_eq_runFin`: the wrapper's run on an infinite coin path is P0064's realized run.
* `zzOf`, **`ℓv`**: the K-query machine's day coins, and the virtual loss sequence of a path (the observed slot's
  virtual arm carries the observed bit).
* **`runW_fst`**: the wrapper's K-query component is P0113's `runZ` of P0104's machine (virtual arms) on `ℓv`. So
  P0113's correspondence applies pathwise to the virtual losses.
* `varm_eq_qry_iff`, `qry_of_occ`: the virtual query of slot `y` is the entry-order occupant of `y`; the real
  query is its real arm.
* `LF`, `yF`, **`FR`**: P0095's one-free-observation process with real losses `LF`, entry-order slots `yF`, margin
  `Ns·θ` and P0113's ideal sampling and filter coins.
* **`ident`**: on paths whose ideal start pools fit, `FR`'s pools are P0113's ideal pools for the virtual losses,
  and its realized estimates are `Ns` times the virtual cumulative losses. The proof uses P0113's `run_inv` for the
  occupant, P0095's `foRun_pools_eq`/`est_eq_Chat`, P0083's `tpools_congr` and P0125's `tpools_sc`.
* **`dayLoss_real`**: on such units, the expected REAL loss of a day's play is `Σ_j p_j·f(arm j)`, where `p` is
  P0089's play distribution computed from the VIRTUAL losses (P0113's `dayLoss_eq` with a general loss).
-/

namespace Pool.P0128

open Finset Pool.P0104 Pool.P0064 Pool.P0113 Pool.P0128

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

section Run

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)

/-- The wrapper's run on an infinite coin path `zw` (day `t` uses `zw t`). -/
noncomputable def runW (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p) : ℕ → (fom p hps hq).S
  | 0 => (fom p hps hq).s0
  | t + 1 => (fom p hps hq).upd t (runW ℓ zw t) ((fom p hps hq).bits ℓ t (runW ℓ zw t)) (zw t)

theorem runW_eq_runFin (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p) :
    ∀ t, runW p hps hq ℓ zw t = (fom p hps hq).runFin ℓ t (fun j => zw j)
  | 0 => rfl
  | t + 1 => by
    rw [runW, runW_eq_runFin ℓ zw t]
    rfl

/-- The day coins of the K-query machine. -/
def zzOf (zw : ℕ → Zw p) : ℕ → Jd (pv p) → Bool := fun u => (zw u).1

/-- **The virtual loss sequence** of a path: on day `u` the virtual arm of the observed slot carries the observed
bit; all other virtual arms carry `false`. It is PATH-DEPENDENT (it reads the machine's own run and the slot coins):
probability bounds proved for fixed loss/cover data cannot be applied with `ℓs := ℓv` without an adapted-data
argument. -/
noncomputable def ℓv (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p) : Pool.P0001.LossSeq (Fintype.card ι + 1) :=
  fun u i => if i = qry (pv p) (runW p hps hq ℓ zw u).1.1 (runW p hps hq ℓ zw u).2 then
    ℓ u (qry p (runW p hps hq ℓ zw u).1.1 (runW p hps hq ℓ zw u).2) else false

/-- **The wrapper runs P0104's machine on the virtual loss sequence.** -/
theorem runW_fst (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p) :
    ∀ t, (runW p hps hq ℓ zw t).1 = runZ (pv p) (ℓv p hps hq ℓ zw) (zzOf p zw) hps hq t
  | 0 => rfl
  | t + 1 => by
    rw [runZ, ← runW_fst ℓ zw t]
    show (mach (pv p) hps hq).upd t (runW p hps hq ℓ zw t).1 _ (zw t).1 = _
    congr 1

/-- The slot used on day `t + 1` was drawn by day `t`'s coin. -/
theorem runW_snd (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p) (t : ℕ) :
    (runW p hps hq ℓ zw (t + 1)).2 = (zw t).2 := rfl

end Run

section Occ

variable {p}

/-- Reading the virtual query of slot `y` identifies the occupant of slot `y` in entry order. -/
theorem varm_eq_qry_iff (x : Raw (pv p)) (y : Fin p.Ns) (c : ι) :
    varm c = qry (pv p) x y ↔ Pool.P0095.occSort p.Ns (Pool.P0078.U x) y = some c := by
  unfold qry Pool.P0095.occSort lst
  by_cases h : y.1 < ((Pool.P0078.U x).sort (· ≤ ·)).length
  · rw [dif_pos h, dif_pos h]
    simp only [Option.some.injEq]
    constructor
    · intro hc; exact (varm_inj hc).symm
    · intro hc; rw [hc]; rfl
  · rw [dif_neg h, dif_neg h]
    simp only [reduceCtorEq, iff_false]
    intro hc
    exact varm_ne_zero c hc

/-- The real query of slot `y` is the real arm of its occupant. -/
theorem qry_of_occ [NeZero n] (x : Raw (pv p)) (y : Fin p.Ns) {c : ι}
    (h : Pool.P0095.occSort p.Ns (Pool.P0078.U x) y = some c) : qry p x y = p.arm c := by
  unfold Pool.P0095.occSort at h
  unfold qry lst
  split_ifs at h with hy
  simp only [Option.some.injEq] at h
  split
  · congr 1
  · contradiction

end Occ

section Ident

open Pool.P0095 Pool.P0065

variable [NeZero n] [NeZero p.Ns] {ps q : ℝ} (hps : 0 ≤ ps ∧ ps ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
  (ℓ : Pool.P0001.LossSeq n) (zw : ℕ → Zw p)

/-- Real unit losses: copy `x` in unit `a` (day `a + 1`). -/
def LF (a : ℕ) (x : ι) : ℝ := ((ℓ (a + 1) (p.arm x)).toNat : ℝ)

/-- The slot of unit `a` (drawn by day `a`'s coin, used on day `a + 1`). -/
def yF (a : ℕ) : Fin p.Ns := (zw a).2

/-- **The one-free-observation process** (P0095) that the wrapper runs: entry-order slots `yF`, real losses `LF`,
margin `Ns·θ`, the sampling and filter coins of P0113's ideal process. -/
noncomputable def FR (a : ℕ) : FOSt ι :=
  foRun (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns)
    (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) a

/-- The fit condition of P0113's `run_inv` for the virtual sequence. -/
def Fit (a : ℕ) : Prop :=
  ∀ a' ≤ a, (Finset.univ.biUnion (mkP (pv p) (SP (pv p) (ℓv p hps hq ℓ zw) (zzOf p zw) a'))).card ≤ p.Ns

/-- **Identification.** Under P0113's regime, on a path whose ideal start pools fit before unit `a`, the
one-free-observation process `FR` has P0113's ideal pools for the virtual losses, and its realized estimates are
`Ns` times the virtual cumulative losses. -/
theorem ident {NE : ℕ} (h : Hyp (pv p) NE) : ∀ a, a ≤ NE → (∀ a' < a, Fit p hps hq ℓ zw a') →
    (FR p ℓ zw a).pools = TP (pv p) (ℓv p hps hq ℓ zw) (zzOf p zw) a ∧
    ∀ x, ∀ t ≤ a, (FR p ℓ zw a).est x t = p.Ns * Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) x t := by
  intro a
  induction a with
  | zero =>
    intro _ _
    refine ⟨rfl, fun x t ht => ?_⟩
    rw [Nat.le_zero.mp ht]
    simp [FR, foRun, Pool.P0061.cumL]
  | succ a ih =>
    intro haNE hfit
    obtain ⟨ihP, ihE⟩ := ih (by omega) (fun a' ha' => hfit a' (by omega))
    have hs : (0 : ℝ) < p.Ns := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p.Ns))
    -- the machine's data at unit `a`
    have hinv := run_inv (p := pv p) (ℓs := ℓv p hps hq ℓ zw) (zz := zzOf p zw) hps hq h a (by omega)
      (hfit a (by omega))
    rw [← runW_fst p hps hq ℓ zw (a + 1)] at hinv
    set x := (runW p hps hq ℓ zw (a + 1)).1.1 with hx
    have hU : Pool.P0078.U x = members (pv p).D (pv p).Lv (startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt (ωsT (pv p) (zzOf p zw)) a
        (FR p ℓ zw a).pools) := by
      ext c
      rw [Pool.P0078.U, hinv.1, mem_U_mkP (pv p) h.hD h.hLv (SP_inRange _ _ h.hD h.hLv h.hlev a)]
      simp only [members, Finset.mem_biUnion, Finset.mem_range, ihP]
      constructor
      · rintro ⟨r, ℓ', hc⟩
        have hr := (SP_ok _ _ h.hD h.hLv h.hlev a c r ℓ' hc)
        exact ⟨r, hr.2.2.2, ℓ', hr.2.2.1, hc⟩
      · rintro ⟨r, -, ℓ', -, hc⟩; exact ⟨r, ℓ', hc⟩
    -- the observation of unit `a`
    have hobs : ∀ c, (if obsAt (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns)
        (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) a = some c then (p.Ns : ℝ) * LF p ℓ a c else 0) =
        p.Ns * cuT (pv p) (ℓv p hps hq ℓ zw) a c := by
      intro c
      have hocc : obsAt (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns)
          (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw) a =
          occSort p.Ns (Pool.P0078.U x) (yF p zw a) := by
        unfold obsAt; rw [hU]; rfl
      rw [hocc]
      unfold cuT lvU ℓv
      have hy : (runW p hps hq ℓ zw (a + 1)).2 = yF p zw a := rfl
      simp only [hy, ← hx]
      by_cases ho : occSort p.Ns (Pool.P0078.U x) (yF p zw a) = some c
      · rw [if_pos ho]
        have h1 : (pv p).arm c = qry (pv p) x (yF p zw a) := (varm_eq_qry_iff x (yF p zw a) c).2 ho
        rw [if_pos h1, qry_of_occ x (yF p zw a) ho]
        rfl
      · rw [if_neg ho]
        have h1 : ¬ (pv p).arm c = qry (pv p) x (yF p zw a) := fun h' => ho ((varm_eq_qry_iff x (yF p zw a) c).1 h')
        rw [if_neg h1]
        simp
    -- estimates
    have hE : ∀ c, ∀ t ≤ a + 1, (FR p ℓ zw (a + 1)).est c t =
        p.Ns * Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c t := by
      intro c t ht
      unfold FR
      rw [foRun_succ_est]
      unfold estStep
      by_cases h1 : t ≤ a
      · rw [if_pos h1]; exact ihE c t h1
      · rw [if_neg h1]
        have ht' : t = a + 1 := by omega
        subst ht'
        have := ihE c a le_rfl
        unfold FR at this
        rw [this]
        have h2 := hobs c
        have h3 : Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c (a + 1) =
            Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)) c a + cuT (pv p) (ℓv p hps hq ℓ zw) a c := by
          simp only [Pool.P0061.cumL, Finset.sum_range_succ]
        rw [h3, mul_add]
        congr 1
        convert h2 using 2
    refine ⟨?_, hE⟩
    -- pools
    rw [show (FR p ℓ zw (a + 1)).pools = tpools (pv p).E (pv p).thr0
        (Chat (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev p.Ns (LF p ℓ) (occSort p.Ns)
          (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (yF p zw)) (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev
        (ωsT (pv p) (zzOf p zw)) (φT (pv p) (zzOf p zw)) (a + 1) from foRun_pools_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 1)]
    rw [Pool.P0083.tpools_congr (pv p).E (pv p).thr0 (p.Ns * (pv p).θ) (pv p).R (pv p).K (pv p).D (pv p).Lv (pv p).Bt (pv p).lev _
      (Pool.P0125.sc (p.Ns : ℝ) (Pool.P0061.cumL (cuT (pv p) (ℓv p hps hq ℓ zw)))) _ _ (a + 1)
      (fun c _ u hu => by
        rw [← est_eq_Chat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 1) c u hu]
        exact hE c u hu)]
    rw [Pool.P0125.tpools_sc (pv p).E _ hs]
    rfl

/-- `Hyp` transfers to the virtual-arm parameters: its fields do not involve `arm`. -/
theorem hyp_pv {NE : ℕ} (h : Hyp p NE) : Hyp (pv p) NE :=
  ⟨h.hD, h.hLv, h.hlev, h.hL, h.hTT, h.hNN, h.hMM, h.hη, h.hδ⟩

/-- **Identification of the machine's own state** (`ident` composed with P0113's `run_inv` through `runW_fst`).
Under P0113's regime, if the ideal start pools fit up to unit `a < NE`, then after day `a + 1`:
* the machine's raw K-query data satisfy P0113's invariant `Inv` for the virtual losses `ℓv` (stored sub-pools =
  ideal start pools; stored table counts = virtual cumulative losses; Hedge data = ideal Hedge state);
* `FR`'s boundary pools at `a` are P0113's ideal pools `TP`;
* the machine's stored copies are exactly the members of the START pools of unit `a` (after inheritance and sampling)
  built from `FR`'s boundary pools at `a`. -/
theorem ident_machine {NE : ℕ} (h : Hyp (pv p) NE) (a : ℕ) (ha : a < NE) (hfit : Fit p hps hq ℓ zw a) :
    Inv (pv p) (ℓv p hps hq ℓ zw) (zzOf p zw) a (runW p hps hq ℓ zw (a + 1)).1.1 ∧
    (FR p ℓ zw a).pools = TP (pv p) (ℓv p hps hq ℓ zw) (zzOf p zw) a ∧
    Pool.P0078.U (runW p hps hq ℓ zw (a + 1)).1.1 = members (pv p).D (pv p).Lv
      (startPools (pv p).E (pv p).thr0 (pv p).D (pv p).Lv (pv p).Bt (ωsT (pv p) (zzOf p zw)) a
        (FR p ℓ zw a).pools) := by
  have hinv := run_inv (p := pv p) (ℓs := ℓv p hps hq ℓ zw) (zz := zzOf p zw) hps hq h a ha hfit
  rw [← runW_fst p hps hq ℓ zw (a + 1)] at hinv
  have ihP := (ident p hps hq ℓ zw h a ha.le
    (fun a' ha' a'' ha'' => hfit a'' (le_trans ha'' ha'.le))).1
  refine ⟨hinv, ihP, ?_⟩
  ext c
  rw [Pool.P0078.U, hinv.1, mem_U_mkP (pv p) h.hD h.hLv (SP_inRange _ _ h.hD h.hLv h.hlev a)]
  simp only [members, Finset.mem_biUnion, Finset.mem_range, ihP]
  constructor
  · rintro ⟨r, ℓ', hc⟩
    have hr := (SP_ok _ _ h.hD h.hLv h.hlev a c r ℓ' hc)
    exact ⟨r, hr.2.2.2, ℓ', hr.2.2.1, hc⟩
  · rintro ⟨r, -, ℓ', -, hc⟩; exact ⟨r, ℓ', hc⟩

end Ident

section DayLoss

open Pool.P0095 Pool.P0065

variable [NeZero n] {NE : ℕ}

/-- **One day's expected REAL loss**: on a unit where P0113's invariant holds for the virtual losses and the pool is
nonempty, the wrapper's play (P0104's Hedge over the pool, real arms) has expected loss `Σ_j p_j · f(arm j)`, where
`p` is P0089's play distribution at round `a` computed from the VIRTUAL losses. -/
theorem dayLoss_real (ℓs : Pool.P0001.LossSeq (Fintype.card ι + 1)) (zz : ℕ → Jd (pv p) → Bool)
    (h : Hyp (pv p) NE) {a : ℕ} (ha : a < NE) {x : Raw (pv p)} (hx : Inv (pv p) ℓs zz a x)
    (hne : (Pool.P0078.U x).Nonempty) (f : Fin n → ℝ) :
    Pool.P0015.E (playL p x) f =
      ∑ j, Pool.P0089.pprob (fun _ => (1 : ℝ)) (pv p).η (awT (pv p) ℓs zz)
        (Pool.P0089.specLoss (L := (pv p).L) (cuT (pv p) ℓs))
        (Pool.P0096.ρM (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (awT (pv p) ℓs zz) (bT (pv p) ℓs)) a j * f (p.arm j.1) := by
  have haL : a < 2 ^ (pv p).L := lt_of_lt_of_le ha h.hL
  have hU : ∀ c, c ∈ Pool.P0078.U x ↔ presentT (pv p) ℓs zz a c := fun c => mem_U_of_inv h hx
  have hw : ∀ c ∈ Pool.P0078.U x, ∀ l, Pool.P0096.wOf (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (stH (pv p) ℓs zz a)
      (spec (pv p) c l a) = wM (pv p) x c l := by
    intro c hc l
    obtain ⟨h1, h2⟩ := hx.2.2 c hc l
    unfold Pool.P0096.wOf wM
    rw [one_mul, ← h1, ← h2]
    push_cast; ring_nf
  have hc : Pool.P0089.specLoss (L := (pv p).L) (cuT (pv p) ℓs) = fun s j => (bT (pv p) ℓs s j : ℝ) := rfl
  rw [E_playL (p := p) x hne, hc]
  have hp : ∀ j, Pool.P0089.pprob (fun _ => (1 : ℝ)) (pv p).η (awT (pv p) ℓs zz) (fun s j => (bT (pv p) ℓs s j : ℝ))
      (Pool.P0096.ρM (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (awT (pv p) ℓs zz) (bT (pv p) ℓs)) a j * f (p.arm j.1) =
      if awT (pv p) ℓs zz a j = true then
        Pool.P0096.wOf (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (stH (pv p) ℓs zz a) j * f (p.arm j.1) /
          Pool.P0019.awakeMass (Pool.P0096.wOf (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (stH (pv p) ℓs zz a))
            (awT (pv p) ℓs zz a)
      else 0 := by
    intro j
    rw [Pool.P0096.pprob_eq (fun _ => one_pos)]
    split_ifs <;> simp [stH, div_mul_eq_mul_div]
  rw [Finset.sum_congr rfl fun j _ => hp j, sum_awake ℓs zz haL _ hU]
  have hM : Pool.P0019.awakeMass (Pool.P0096.wOf (fun _ => (1 : ℝ)) (pv p).η (pv p).δ (stH (pv p) ℓs zz a))
      (awT (pv p) ℓs zz a) = totW (pv p) x := by
    unfold Pool.P0019.awakeMass totW
    rw [sum_awake ℓs zz haL _ hU]
    exact Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun l _ => hw c hc l
  rw [hM, Finset.sum_div]
  have htot : totW p x = totW (pv p) x := rfl
  rw [htot]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hw c hc l]
  rfl

end DayLoss

end Pool.P0128
