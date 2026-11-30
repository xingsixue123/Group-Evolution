import Pool.P0190.Machine

/-!
# P0190's machine runs P0181's process (P0166's C10, part 2: the pathwise correspondence)

Machine round `0` is P0190's dummy round; machine round `u + 1` runs process round `u`. On a machine coin path
`ω : ℕ → Yc × Zc`, the process is driven by
* `ωR u` = the round coin of machine round `u + 1` (position, draw coin, BASE's action and update coins);
* `ωsM c` = the sampling bit of copy `c` in the update coin of machine round `E c` (the dummy round for `E c = 0`);
* `φM r a` = the filter bits (P0104's `φz`) in the update coin of machine round `a + 1`;
* the losses `sh ℓ u = ℓ (u + 1)`.

* `kBc` (BASE's loss count, `Bh_eq`: `Bh = cB·kBc`), `Hyp` (the regime: `0 < D`, `0 < Lv`, `lev + 1 < Lv`,
  `S·Lw = mw`).
* **`Inv u s`**: the stored sub-pools are P0181's start pools `sp u`, the table holds the process data since the later
  entry, the codes hold the retirement set and BASE's count at entry, BASE's state, BASE's count, ALG's state agree,
  and the clock is `u + 1`.
* Unfolding and identification lemmas (`U_of_inv`, `memb_of_inv`, `retS_of_inv`, `actv_of_inv`, `occM_of_inv`,
  `chM_of_inv`), **`playM_of_inv`** (the machine plays the process's arm), the increments `βM_eq`, the merge data
  `agree_Cm`, the pool step `pools_step`, the retirement step `retN_iff`.
* **`inv_zero`** (after the dummy round), **`inv_step`** (one round, caps large enough, next start pools fit),
  **`run_inv`** (induction), **`act_run`** (the machine's arm at machine round `u + 1` is P0181's `play` at round `u`).
-/

open Finset Pool.P0001 Pool.P0050 Pool.P0065 Pool.P0052 Pool.P0181 Pool.P0190

namespace Pool.P0199

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : MPar n ι)
  (ℓ : LossSeq n) (ω : ℕ → Yc m × Zc m)

/-- P0181's round coins read off the machine's coins (process round `u` = machine round `u + 1`). -/
def ωR (u : ℕ) : RC m.P := ((ω (u + 1)).1.1, (ω (u + 1)).1.2.1, (ω (u + 1)).1.2.2, (ω (u + 1)).2.1)

/-- The process's losses: process round `u` is machine round `u + 1`. -/
def sh (ℓ : LossSeq n) : LossSeq n := fun u => ℓ (u + 1)

/-- Sampling coins: copy `c` is sampled by the update coin of machine round `E c` (the dummy round `0` for `E c = 0`). -/
def ωsM (c : ι) : Bool := (ω (m.P.E c)).2.2 (Sum.inr c)

/-- Filter coins: merges at the end of process round `a` read the update coin of machine round `a + 1`. -/
def φM (r a : ℕ) : ℕ → Fin m.P.K → ι → Bool := Pool.P0104.φz (pp m) (ω (a + 1)).2.2 r a

/-- The process state at boundary `u`. -/
noncomputable abbrev Zr (u : ℕ) := pool m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u

/-- The process start pools of round `u`. -/
noncomputable abbrev SPu (u : ℕ) := sp m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u

/-- BASE's loss count before round `u`. -/
def kBc : ℕ → ℕ
  | 0 => 0
  | u + 1 => kBc u + if m.P.isBase (ωR m ω u).1 then (sh ℓ u (bAct m.P (sh ℓ) (ωR m ω) u)).toNat else 0

theorem Bh_eq : ∀ u, Bh m.P (sh ℓ) (ωR m ω) u = m.P.cB * (kBc m ℓ ω u : ℝ)
  | 0 => by simp [Bh, kBc]
  | u + 1 => by
    rw [Bh, Bh_eq u, kBc]
    split_ifs <;> push_cast <;> ring

theorem kBc_le : ∀ u, kBc m ℓ ω u ≤ u
  | 0 => le_rfl
  | u + 1 => by
    have := kBc_le u
    rw [kBc]
    split_ifs
    · have : (sh ℓ u (bAct m.P (sh ℓ) (ωR m ω) u)).toNat ≤ 1 := by cases sh ℓ u (bAct m.P (sh ℓ) (ωR m ω) u) <;> simp
      omega
    · omega

/-- Regime of the correspondence. -/
structure Hyp : Prop where
  hD : 0 < m.P.D
  hLv : 0 < m.P.Lv
  hlev : ∀ r a, m.P.lev r a + 1 < m.P.Lv
  hmw : ∀ u c, (m.P.S : ℝ) * m.P.Lw u c = m.mw u c

variable {m}

theorem pools_eq_tpools (u : ℕ) :
    (Zr m ℓ ω u).pools = tpools m.P.E m.P.thr0
      (Pool.P0156.gChat m.P.E m.P.thr0 m.P.θ m.P.R m.P.K m.P.D m.P.Lv m.P.Bt m.P.lev
        (Pool.P0156.zUpd m.P.D m.P.Lv m.P.S (Lz m.P (sh ℓ)) m.P.occ (fun v => (ωR m ω v).1) (rhZ m.P (sh ℓ) (ωR m ω))) ∅
        (ωsM m ω) (φM m ω))
      m.P.θ m.P.R m.P.K m.P.D m.P.Lv m.P.Bt m.P.lev (ωsM m ω) (φM m ω) u :=
  Pool.P0156.gRun_pools_eq _ _ _ _ _ _ _ _ _ _ _ _ _ u

theorem SPu_ok (h : Hyp m) (u : ℕ) :
    StartOK m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt u (SPu m ℓ ω u) := by
  show StartOK _ _ _ _ _ u (startPools _ _ _ _ _ _ u (Zr m ℓ ω u).pools)
  rw [pools_eq_tpools]
  exact start_ok h.hD h.hLv (tpools_ok h.hD h.hLv h.hlev _ _ u) _

theorem SPu_inRange (h : Hyp m) (u : ℕ) : Pool.P0104.InRange (pp m) (SPu m ℓ ω u) := by
  intro r l hr
  ext c
  simp only [Finset.notMem_empty, iff_false]
  intro hc
  have := SPu_ok ℓ ω h u c r l hc
  change m.P.D ≤ r ∨ m.P.Lv ≤ l at hr
  omega

theorem SPu_E_le (h : Hyp m) {u r l : ℕ} {c : ι} (hc : c ∈ SPu m ℓ ω u r l) : m.P.E c ≤ u :=
  (SPu_ok ℓ ω h u c r l hc).1

theorem mem_members_SPu (h : Hyp m) {u : ℕ} {c : ι} :
    c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u) ↔ ∃ r l, c ∈ SPu m ℓ ω u r l := by
  simp only [Pool.P0095.members, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r, _, l, _, hc⟩; exact ⟨r, l, hc⟩
  · rintro ⟨r, l, hc⟩
    have := SPu_ok ℓ ω h u c r l hc
    exact ⟨r, this.2.2.2, l, this.2.2.1, hc⟩

/-- The invariant: the machine's state at round `u` holds the process's start pools, the data since entry, the
retired flags and BASE counts at entry, BASE's state and count, ALG's state and the clock. -/
def Inv (u : ℕ) (s : St m) : Prop :=
  s.1.1.1 = Pool.P0104.mkP (pp m) (SPu m ℓ ω u) ∧
  (∀ c ∈ Pool.P0078.U s.1.1, ∀ d ∈ Pool.P0078.U s.1.1, m.P.E c ≤ m.P.E d →
    ((s.1.1.2.1 c d : ℕ) : ℝ) = (Zr m ℓ ω u).est c u - (Zr m ℓ ω u).est c (m.P.E d)) ∧
  (∀ c ∈ Pool.P0078.U s.1.1, retF m s.1.1 c = (if c ∈ (Zr m ℓ ω u).aux then 1 else 0) ∧
    (kE m s.1.1 c : ℕ) = kBc m ℓ ω (m.P.E c)) ∧
  s.2.1 = sB m.P (sh ℓ) (ωR m ω) u ∧ (s.2.2.1 : ℕ) = kBc m ℓ ω u ∧
  s.2.2.2.1 = sA m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u ∧ (s.2.2.2.2 : ℕ) = u + 1

section InvLemmas

variable {ℓ ω} {u : ℕ} {s : St m}

theorem clock_ne (hs : Inv ℓ ω u s) : (s.2.2.2.2 : ℕ) ≠ 0 := by rw [hs.2.2.2.2.2.2]; omega

theorem rd_of_inv (hs : Inv ℓ ω u s) : rd m s = u := by unfold rd; rw [hs.2.2.2.2.2.2]; omega

theorem playM_of_ne {s : St m} (h : (s.2.2.2.2 : ℕ) ≠ 0) (y : Yc m) :
    playM m s y = if m.P.isSlot y.1 then armM m s y (occM m s y)
      else if m.P.isBase y.1 then bA m s y else armM m s y (chM m s y) := by
  unfold playM; rw [if_neg h]

theorem updM_of_ne {s : St m} (h : (s.2.2.2.2 : ℕ) ≠ 0) (y : Yc m) (b : Bool) (z : Zc m) :
    updM m s y b z =
      (Pool.P0104.validate (pp m) (poolUpd m s y b z.2),
       (if m.P.isBase y.1 then m.P.AB.upd 0 s.2.1 y.2.2 b z.1 else s.2.1),
       Pool.P0104.capF m.TB (kBn m s y b),
       (if isExp m.P y.1 then
          m.P.updA s.2.2.2.1 (actv m s.1.1) y.2.1 (chM m s y) b else s.2.2.2.1),
       Pool.P0104.capF m.Tc ((s.2.2.2.2 : ℕ) + 1)) := by
  unfold updM; rw [if_neg h]

theorem U_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) (c : ι) :
    c ∈ Pool.P0078.U s.1.1 ↔ c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u) := by
  rw [Pool.P0078.U, hs.1, Pool.P0104.mem_U_mkP (pp m) h.hD h.hLv (SPu_inRange ℓ ω h u),
    mem_members_SPu ℓ ω h]

theorem memb_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) :
    memb m s.1.1 = Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u) := by
  unfold memb
  congr 1
  funext r l
  exact Pool.P0104.pl_eq_of (pp m) h.hD h.hLv (SPu_inRange ℓ ω h u) s.1.1 hs.1 r l

theorem retS_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) (c : ι) :
    c ∈ retS m s.1.1 ↔ c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u) ∧ c ∈ (Zr m ℓ ω u).aux := by
  unfold retS
  rw [Finset.mem_filter, memb_of_inv h hs]
  constructor
  · rintro ⟨hm, hr⟩
    refine ⟨hm, ?_⟩
    have := (hs.2.2.1 c ((U_of_inv h hs c).2 hm)).1
    rw [hr] at this
    by_contra hx
    rw [if_neg hx] at this
    exact absurd this (by decide)
  · rintro ⟨hm, hx⟩
    refine ⟨hm, ?_⟩
    rw [(hs.2.2.1 c ((U_of_inv h hs c).2 hm)).1, if_pos hx]

theorem actv_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) :
    actv m s.1.1 = active m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u := by
  ext c
  unfold actv active
  simp only [Finset.mem_sdiff]
  rw [memb_of_inv h hs, retS_of_inv h hs]
  constructor
  · rintro ⟨hm, hr⟩; exact ⟨hm, fun hx => hr ⟨hm, hx⟩⟩
  · rintro ⟨hm, hx⟩; exact ⟨hm, fun hr => hx hr.2⟩

theorem bA_of_inv (hs : Inv ℓ ω u s) : bA m s (ω (u + 1)).1 = bAct m.P (sh ℓ) (ωR m ω) u := by
  unfold bA bAct; rw [hs.2.2.2.1]; rfl

theorem occM_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) :
    occM m s (ω (u + 1)).1 = slotOcc m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u := by
  unfold occM slotOcc
  rw [memb_of_inv h hs]
  show (match m.P.occ _ (ω (u + 1)).1.1 with | some c => _ | none => none) = (match m.P.occ _ (ω (u + 1)).1.1 with | some x => _ | none => none)
  rcases ho : m.P.occ (Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u)) (ω (u + 1)).1.1 with _ | c
  · rfl
  · simp only
    have hm := m.P.occ_mem _ _ _ ho
    by_cases hx : c ∈ (Zr m ℓ ω u).aux
    · rw [if_pos ((retS_of_inv h hs c).2 ⟨hm, hx⟩), if_pos hx]
    · rw [if_neg (fun hr => hx ((retS_of_inv h hs c).1 hr).2), if_neg hx]

theorem chM_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) :
    chM m s (ω (u + 1)).1 = algCh m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u := by
  unfold chM algCh; rw [actv_of_inv h hs, hs.2.2.2.2.2.1]; rfl

/-- **The machine plays the process's arm.** -/
theorem playM_of_inv (h : Hyp m) (hs : Inv ℓ ω u s) :
    playM m s (ω (u + 1)).1 = play m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u := by
  have harm : ∀ o, armM m s (ω (u + 1)).1 o = armOf m.P (sh ℓ) (ωR m ω) u o := by
    intro o; cases o with
    | none => exact bA_of_inv hs
    | some c => rfl
  rw [playM_of_ne (clock_ne hs)]
  unfold play
  rw [occM_of_inv h hs, chM_of_inv h hs, harm, harm, bA_of_inv hs]
  rfl

end InvLemmas

section ProcStep

variable {ℓ ω}

/-- The process increment of round `u`. -/
noncomputable def incZ (u : ℕ) (c : ι) : ℝ :=
  Pool.P0156.zIncr m.P.D m.P.Lv m.P.S (Lz m.P (sh ℓ)) m.P.occ (fun v => (ωR m ω v).1) u (SPu m ℓ ω u)
    (Zr m ℓ ω u).aux c

theorem Zr_succ_est (u : ℕ) : (Zr m ℓ ω (u + 1)).est = Pool.P0156.gStep u (incZ (ℓ := ℓ) (ω := ω) u)
    (Zr m ℓ ω u).est := rfl

theorem Zr_succ_pools (u r : ℕ) : (Zr m ℓ ω (u + 1)).pools r =
    if m.P.Bt r ∣ u + 1 then
      mergeUpTo m.P.E (Zr m ℓ ω (u + 1)).est m.P.θ m.P.R m.P.K (φM m ω r) u (m.P.lev r u) (SPu m ℓ ω u r)
    else SPu m ℓ ω u r := rfl

theorem est_succ_top (u : ℕ) (c : ι) :
    (Zr m ℓ ω (u + 1)).est c (u + 1) = (Zr m ℓ ω u).est c u + incZ (ℓ := ℓ) (ω := ω) u c := by
  rw [Zr_succ_est]; simp [Pool.P0156.gStep]

theorem est_succ_le {u t : ℕ} (ht : t ≤ u) (c : ι) :
    (Zr m ℓ ω (u + 1)).est c t = (Zr m ℓ ω u).est c t := by
  rw [Zr_succ_est]; simp [Pool.P0156.gStep, ht]

theorem mem_aux_succ' (u : ℕ) (c : ι) :
    c ∈ (Zr m ℓ ω (u + 1)).aux ↔ c ∈ (Zr m ℓ ω u).aux ∨
      (c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u) ∧
        rhZ m.P (sh ℓ) (ωR m ω) u c ((Zr m ℓ ω (u + 1)).est c) = true) :=
  Pool.P0156.mem_aux_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u c

/-- Retired copies were members before. -/
theorem E_lt_of_aux (h : Hyp m) : ∀ {u : ℕ} {c : ι}, c ∈ (Zr m ℓ ω u).aux → m.P.E c < u
  | 0, c, hc => by simp [Zr, pool, Pool.P0156.gRun] at hc
  | u + 1, c, hc => by
    rcases (mem_aux_succ' u c).1 hc with hc | ⟨hm, _⟩
    · have := E_lt_of_aux h hc; omega
    · obtain ⟨r, l, hrl⟩ := (mem_members_SPu ℓ ω h).1 hm
      have := SPu_E_le ℓ ω h hrl; omega

/-- A copy in the start pools of round `u + 1` but not of round `u` entered at `u + 1`. -/
theorem E_of_new (h : Hyp m) {u : ℕ} {c : ι}
    (h1 : c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω (u + 1)))
    (h0 : c ∉ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u)) : m.P.E c = u + 1 := by
  obtain ⟨r, l, hc⟩ := (mem_members_SPu ℓ ω h).1 h1
  have hle := SPu_E_le ℓ ω h hc
  by_contra hne
  have hnot : ∀ r l, c ∉ (Zr m ℓ ω (u + 1)).pools r l := by
    intro r' l' hc'
    apply h0
    rw [mem_members_SPu ℓ ω h]
    rw [Zr_succ_pools] at hc'
    split_ifs at hc'
    · obtain ⟨i, hi⟩ := Pool.P0063.mem_mergeUpTo _ _ _ _ _ _ _ _ _ _ c hc'
      exact ⟨r', i, hi⟩
    · exact ⟨r', l', hc'⟩
  exact not_mem_startPools_of_not_alive h.hD hnot hne r l hc

theorem est_eq_sum (c : ι) : ∀ u, ∀ t ≤ u, (Zr m ℓ ω u).est c t = ∑ w ∈ range t, incZ (ℓ := ℓ) (ω := ω) w c
  | 0, t, ht => by
    rw [Nat.le_zero.mp ht]; simp [Zr, pool, Pool.P0156.gRun]
  | u + 1, t, ht => by
    rcases Nat.lt_or_eq_of_le ht with ht | ht
    · rw [est_succ_le (by omega)]; exact est_eq_sum c u t (by omega)
    · subst ht; rw [est_succ_top, est_eq_sum c u u le_rfl, Finset.sum_range_succ]

end ProcStep

section Step

variable {ℓ ω} {u : ℕ} {s : St m}

/-- The observed bit of round `u`. -/
noncomputable abbrev bU (s : St m) : Bool := ℓ (u + 1) (playM m s (ω (u + 1)).1)

/-- **The machine's increments are the process's** on the start-pool members. -/
theorem βM_eq (h : Hyp m) (hs : Inv ℓ ω u s) {c : ι}
    (hc : c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u)) :
    ((βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c : ℕ) : ℝ) = incZ (ℓ := ℓ) (ω := ω) u c := by
  unfold βM incZ Pool.P0156.zIncr
  rw [memb_of_inv h hs, rd_of_inv hs]
  by_cases hx : c ∈ (Zr m ℓ ω u).aux
  · rw [if_pos ((retS_of_inv h hs c).2 ⟨hc, hx⟩), if_pos hx]; simp
  · rw [if_neg (fun hr => hx ((retS_of_inv h hs c).1 hr).2), if_neg hx]
    simp only [show ((fun v => (ωR m ω v).1) u) = (ω (u + 1)).1.1 from rfl]
    by_cases ho : m.P.occ (Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u)) (ω (u + 1)).1.1 = some c
    · rw [if_pos ho, if_pos ho]
      have hslot := m.P.occ_slot _ _ _ ho
      have hplay : playM m s (ω (u + 1)).1 = m.P.arm c := by
        rw [playM_of_inv h hs]
        unfold play
        rw [if_pos (show m.P.isSlot (ωR m ω u).1 = true from hslot)]
        unfold slotOcc
        show armOf m.P (sh ℓ) (ωR m ω) u (match m.P.occ _ (ω (u + 1)).1.1 with | some x => _ | none => none) = _
        rw [ho]
        simp only [if_neg hx]
        rfl
      unfold bU Lz
      rw [hplay]
      push_cast
      rw [← mul_assoc, h.hmw]
      rfl
    · rw [if_neg ho, if_neg ho]; simp

theorem bp_le (hU : ∀ d ∈ Pool.P0078.U s.1.1, m.P.E d ≤ u) {e : ℕ}
    (he : e ∈ Pool.P0068.bp m.P.E (u + 1) (Pool.P0078.U s.1.1)) : e ≤ u + 1 := by
  rcases he with rfl | ⟨g, hg, rfl⟩
  · exact le_rfl
  · have := hU g hg; omega

/-- The rebuilt cover data agree with the process data on every interval a merge reads. -/
theorem agree_Cm (h : Hyp m) (hs : Inv ℓ ω u s) :
    Pool.P0068.AgreeOn m.P.E
      (Pool.P0104.Cm (pp m) (Pool.P0078.U s.1.1)
        (fun c d => (s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c) u)
      (Zr m ℓ ω (u + 1)).est (Pool.P0078.U s.1.1) (Pool.P0068.bp m.P.E (u + 1) (Pool.P0078.U s.1.1)) := by
  have hUE : ∀ d ∈ Pool.P0078.U s.1.1, m.P.E d ≤ u := fun d hd => by
    obtain ⟨r, l, hrl⟩ := (mem_members_SPu ℓ ω h).1 ((U_of_inv h hs d).1 hd)
    exact SPu_E_le ℓ ω h hrl
  have hDt : ∀ c ∈ Pool.P0078.U s.1.1, ∀ d ∈ Pool.P0078.U s.1.1, (pp m).E c ≤ (pp m).E d →
      ((((s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c : ℕ)) : ℝ) =
        ∑ w ∈ Ico ((pp m).E d) (u + 1), incZ (ℓ := ℓ) (ω := ω) w c := by
    intro c hc d hd hcd
    push_cast
    rw [hs.2.1 c hc d hd hcd, βM_eq h hs ((U_of_inv h hs c).1 hc),
      est_eq_sum c u u le_rfl, est_eq_sum c u _ (hUE d hd)]
    show _ = ∑ w ∈ Ico (m.P.E d) (u + 1), incZ (ℓ := ℓ) (ω := ω) w c
    rw [Finset.sum_Ico_succ_top (hUE d hd), Finset.sum_Ico_eq_sub _ (hUE d hd)]
  have hag := Pool.P0104.agreeOn_Cm (p := pp m) hUE hDt
  intro f hf e₁ he₁ e₂ he₂ h1 h2
  rw [hag f hf e₁ he₁ e₂ he₂ h1 h2]
  unfold Pool.P0030.Lint Pool.P0061.cumL
  rw [est_eq_sum f (u + 1) e₂ (bp_le hUE he₂), est_eq_sum f (u + 1) e₁ (bp_le hUE he₁)]

/-- Sampling for round `u + 1` reads only the update coin of round `u` of copies entering at `u + 1`. -/
theorem startPools_ωz' (h : Hyp m) (P : ℕ → ℕ → Finset ι) :
    startPools m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt (Pool.P0104.ωz (pp m) (ω (u + 1)).2.2) (u + 1) P =
      startPools m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt (ωsM m ω) (u + 1) P := by
  have : newAtT m.P.E m.P.thr0 (Pool.P0104.ωz (pp m) (ω (u + 1)).2.2) (u + 1) =
      newAtT m.P.E m.P.thr0 (ωsM m ω) (u + 1) := by
    funext r
    unfold newAtT
    refine Finset.filter_congr fun c _ => ?_
    simp only [Pool.P0104.ωz, ωsM]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h1]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h1] at h3; exact h3⟩
  unfold startPools sample
  rw [this]

/-- **Pool step**: the machine's merges (cover data rebuilt from the table) and the inheritance/sampling with the
round's update coin give the process's start pools of round `u + 1`. -/
theorem pools_step (h : Hyp m) (hs : Inv ℓ ω u s) :
    startPools m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt (Pool.P0104.ωz (pp m) (ω (u + 1)).2.2) (u + 1) (fun r =>
      if m.P.Bt r ∣ u + 1 then
        mergeUpTo m.P.E (Pool.P0104.Cm (pp m) (Pool.P0078.U s.1.1)
          (fun c d => (s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c) u)
          m.P.θ m.P.R m.P.K (Pool.P0104.φz (pp m) (ω (u + 1)).2.2 r) u (m.P.lev r u) (Pool.P0104.pl (pp m) s.1.1 r)
      else Pool.P0104.pl (pp m) s.1.1 r) = SPu m ℓ ω (u + 1) := by
  rw [startPools_ωz' h]
  show _ = startPools _ _ _ _ _ _ (u + 1) (Zr m ℓ ω (u + 1)).pools
  congr 1
  funext r
  rw [Zr_succ_pools]
  have hpl : Pool.P0104.pl (pp m) s.1.1 r = SPu m ℓ ω u r := funext fun l =>
    Pool.P0104.pl_eq_of (pp m) h.hD h.hLv (SPu_inRange ℓ ω h u) s.1.1 hs.1 r l
  rw [hpl]
  split_ifs
  · refine (Pool.P0078.mergeUpTo_congrC (pp m).E _ _ (pp m).θ (pp m).R (pp m).K
      (Pool.P0104.φz (pp m) (ω (u + 1)).2.2 r) u _ (agree_Cm h hs) (m.P.lev r u)
      (SPu m ℓ ω u r) (fun l c hc => (U_of_inv h hs c).2 ((mem_members_SPu ℓ ω h).2 ⟨r, l, hc⟩))).trans ?_
    exact Pool.P0104.mergeUpTo_congr_time (pp m) (φ := Pool.P0104.φz (pp m) (ω (u + 1)).2.2 r) (φ' := φM m ω r) u
      rfl _ _
  · rfl

theorem incZ_bounds (h : Hyp m) {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ v c, m.mw v c ≤ W) (v : ℕ) (c : ι) :
    0 ≤ incZ (ℓ := ℓ) (ω := ω) v c ∧ incZ (ℓ := ℓ) (ω := ω) v c ≤ W := by
  unfold incZ Pool.P0156.zIncr Lz
  split_ifs
  · exact ⟨zero_le_one, by exact_mod_cast hW1⟩
  · rw [← mul_assoc, h.hmw]
    have hb : ((sh ℓ v (m.P.arm c)).toNat : ℝ) ≤ 1 := by cases sh ℓ v (m.P.arm c) <;> simp
    have hw : (m.mw v c : ℝ) ≤ W := by exact_mod_cast hW v c
    constructor
    · positivity
    · calc (m.mw v c : ℝ) * ((sh ℓ v (m.P.arm c)).toNat : ℝ) ≤ (m.mw v c : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ W := by rw [mul_one]; exact hw
  · exact ⟨le_rfl, by positivity⟩

theorem kBn_eq (h : Hyp m) (hs : Inv ℓ ω u s) :
    kBn m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) = kBc m ℓ ω (u + 1) := by
  unfold kBn
  rw [kBc, ← hs.2.2.2.2.1]
  show (if m.P.isBase (ω (u + 1)).1.1 = true then _ else _) = _ + if m.P.isBase (ω (u + 1)).1.1 = true then _ else 0
  by_cases hb : m.P.isBase (ω (u + 1)).1.1 = true
  · rw [if_pos hb, if_pos hb]
    have hns : m.P.isSlot (ω (u + 1)).1.1 = false := by
      cases hsl : m.P.isSlot (ω (u + 1)).1.1
      · rfl
      · rw [m.P.slot_base _ hsl] at hb; exact absurd hb (by decide)
    have : playM m s (ω (u + 1)).1 = bAct m.P (sh ℓ) (ωR m ω) u := by
      rw [playM_of_inv h hs]; unfold play
      rw [if_neg (show ¬ m.P.isSlot (ωR m ω u).1 = true by rw [show (ωR m ω u).1 = (ω (u + 1)).1.1 from rfl, hns]; decide),
        if_pos (show m.P.isBase (ωR m ω u).1 = true from hb)]
    unfold bU; rw [this]; rfl
  · rw [if_neg hb, if_neg hb]; simp

/-- The raw pool data after round `u`. -/
noncomputable abbrev rawN (s : St m) : Raw m := poolUpd m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) (ω (u + 1)).2.2

theorem rawN_fst (h : Hyp m) (hs : Inv ℓ ω u s) :
    (rawN (ℓ := ℓ) (ω := ω) (u := u) s).1 = Pool.P0104.mkP (pp m) (SPu m ℓ ω (u + 1)) := by
  have hc : rd m s = u := rd_of_inv hs
  simp only [rawN, poolUpd, hc]
  rw [pools_step h hs]

theorem mem_U_rawN (h : Hyp m) (hs : Inv ℓ ω u s) (c : ι) :
    c ∈ Pool.P0078.U (rawN (ℓ := ℓ) (ω := ω) (u := u) s) ↔
      c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω (u + 1)) := by
  rw [Pool.P0078.U, rawN_fst h hs, Pool.P0104.mem_U_mkP (pp m) h.hD h.hLv (SPu_inRange ℓ ω h (u + 1)),
    mem_members_SPu ℓ ω h]

theorem rawN_table (h : Hyp m) (hs : Inv ℓ ω u s) (c d : ι) :
    (rawN (ℓ := ℓ) (ω := ω) (u := u) s).2.1 c d =
      if c ∈ Pool.P0078.U (rawN (ℓ := ℓ) (ω := ω) (u := u) s) ∧ d ∈ Pool.P0078.U (rawN (ℓ := ℓ) (ω := ω) (u := u) s) ∧
          c ∈ Pool.P0078.U s.1.1 ∧ d ∈ Pool.P0078.U s.1.1 then
        Pool.P0104.capF m.TT ((s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c) else 0 := by
  have hc : rd m s = u := rd_of_inv hs
  have hU := rawN_fst h hs
  simp only [rawN, poolUpd, hc]
  congr

theorem rawN_code (h : Hyp m) (hs : Inv ℓ ω u s) (c : ι) :
    (rawN (ℓ := ℓ) (ω := ω) (u := u) s).2.2 c =
      if c ∈ Pool.P0078.U (rawN (ℓ := ℓ) (ω := ω) (u := u) s) then
        Pool.P0104.encH (pp m) (fun _ => if c ∈ Pool.P0078.U s.1.1 then
          ((if c ∈ retN m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) then 1 else 0), kE m s.1.1 c)
          else (0, Pool.P0104.capF m.TB (kBn m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s))))
      else 0 := by
  have hc : rd m s = u := rd_of_inv hs
  have hU := rawN_fst h hs
  simp only [rawN, poolUpd, hc]
  congr

theorem E_le_of_U (h : Hyp m) (hs : Inv ℓ ω u s) {d : ι} (hd : d ∈ Pool.P0078.U s.1.1) : m.P.E d ≤ u := by
  obtain ⟨r, l, hrl⟩ := (mem_members_SPu ℓ ω h).1 ((U_of_inv h hs d).1 hd)
  exact SPu_E_le ℓ ω h hrl

/-- The updated table entry is the process data since the later entry. -/
theorem tab_step (h : Hyp m) (hs : Inv ℓ ω u s) {c d : ι} (hc : c ∈ Pool.P0078.U s.1.1)
    (hd : d ∈ Pool.P0078.U s.1.1) (hcd : m.P.E c ≤ m.P.E d) :
    ((((s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c : ℕ)) : ℝ) =
      (Zr m ℓ ω (u + 1)).est c (u + 1) - (Zr m ℓ ω (u + 1)).est c (m.P.E d) := by
  push_cast
  rw [hs.2.1 c hc d hd hcd, βM_eq h hs ((U_of_inv h hs c).1 hc), est_succ_top,
    est_succ_le (E_le_of_U h hs hd)]
  ring

theorem data_le (h : Hyp m) {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ v c, m.mw v c ≤ W) (c : ι) {e : ℕ}
    (he : e ≤ u + 1) :
    0 ≤ (Zr m ℓ ω (u + 1)).est c (u + 1) - (Zr m ℓ ω (u + 1)).est c e ∧
      (Zr m ℓ ω (u + 1)).est c (u + 1) - (Zr m ℓ ω (u + 1)).est c e ≤ (u + 1) * W := by
  rw [est_eq_sum c (u + 1) (u + 1) le_rfl, est_eq_sum c (u + 1) e he, ← Finset.sum_Ico_eq_sub _ he]
  constructor
  · exact Finset.sum_nonneg fun w _ => (incZ_bounds h hW1 hW w c).1
  · calc ∑ w ∈ Ico e (u + 1), incZ (ℓ := ℓ) (ω := ω) w c ≤ ∑ w ∈ Ico e (u + 1), (W : ℝ) :=
          Finset.sum_le_sum fun w _ => (incZ_bounds h hW1 hW w c).2
      _ = ((u + 1 - e : ℕ) : ℝ) * W := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (u + 1) * W := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (u + 1 - e : ℕ) ≤ u + 1 := Nat.sub_le _ _
          exact_mod_cast this

theorem capF_val {M v : ℕ} (hv : v ≤ M) : (Pool.P0104.capF M v : ℕ) = v := by
  simp [Pool.P0104.capF, hv]

/-- The machine's retirement rule is the process's rule (b″). -/
theorem retN_iff (h : Hyp m) (hs : Inv ℓ ω u s) {c : ι}
    (hc : c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω u)) :
    c ∈ retN m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) ↔ c ∈ (Zr m ℓ ω (u + 1)).aux := by
  have hcU := (U_of_inv h hs c).2 hc
  have hE : m.P.E c ≤ u := E_le_of_U h hs hcU
  have hrh : rhM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c =
      rhZ m.P (sh ℓ) (ωR m ω) u c ((Zr m ℓ ω (u + 1)).est c) := by
    unfold rhM rhZ
    rw [rd_of_inv hs, tab_step h hs hcU hcU le_rfl, Bh_eq, Bh_eq, kBn_eq h hs, (hs.2.2.1 c hcU).2]
    simp [hE]
  unfold retN
  rw [Finset.mem_union, Finset.mem_filter, retS_of_inv h hs, memb_of_inv h hs, hrh, mem_aux_succ']
  constructor
  · rintro (⟨_, hx⟩ | hx)
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl ⟨hc, hx⟩
    · exact Or.inr hx

/-- **One round of the machine preserves the invariant** (caps large enough, the next start pools fit). -/
theorem inv_step (h : Hyp m) {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ v c, m.mw v c ≤ W) (hTT : (u + 1) * W ≤ m.TT)
    (hTB : u + 1 ≤ m.TB) (hTc : u + 1 + 1 ≤ m.Tc)
    (hfit : (Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω (u + 1))).card ≤ m.Ns) (hs : Inv ℓ ω u s) :
    Inv ℓ ω (u + 1) (updM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) (ω (u + 1)).2) := by
  set x := rawN (ℓ := ℓ) (ω := ω) (u := u) s with hxdef
  have hUx : ∀ c, c ∈ Pool.P0078.U x ↔ c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω (u + 1)) :=
    mem_U_rawN h hs
  have hvalid : Pool.P0078.Valid m.Ns x := by
    unfold Pool.P0078.Valid
    refine ⟨?_, ?_, ?_⟩
    · have : Pool.P0078.U x = Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω (u + 1)) := Finset.ext hUx
      show (Pool.P0078.U x).card ≤ m.Ns
      rw [this]; exact hfit
    · intro c d hcd
      rw [hxdef, rawN_table h hs]
      refine if_neg ?_
      rintro ⟨hc, hd, -⟩
      rcases hcd with hcd | hcd
      · exact hcd hc
      · exact hcd hd
    · intro c hc
      rw [hxdef, rawN_code h hs, if_neg hc]
  have hval : (Pool.P0104.validate (pp m) x).1 = x := by
    unfold Pool.P0104.validate; rw [dif_pos (show Pool.P0078.Valid (pp m).Ns x from hvalid)]
  rw [updM_of_ne (clock_ne hs)]
  have hs1 : (Pool.P0104.validate (pp m) (poolUpd m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s)
      (ω (u + 1)).2.2)).1 = x := hval
  have hkB : (kBn m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s)) = kBc m ℓ ω (u + 1) := kBn_eq h hs
  have hkBle : kBc m ℓ ω (u + 1) ≤ m.TB := (kBc_le m ℓ ω (u + 1)).trans hTB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1]; exact rawN_fst h hs
  · intro c hc d hd hcd
    rw [hs1] at hc hd ⊢
    rw [hxdef, rawN_table h hs]
    have hcN := (hUx c).1 hc
    have hdN := (hUx d).1 hd
    by_cases hold : c ∈ Pool.P0078.U s.1.1 ∧ d ∈ Pool.P0078.U s.1.1
    · rw [if_pos ⟨hc, hd, hold.1, hold.2⟩]
      have hreal := tab_step h hs hold.1 hold.2 hcd
      have hb := data_le (ℓ := ℓ) (ω := ω) h hW1 hW c (e := m.P.E d) (Nat.le_succ_of_le (E_le_of_U h hs hold.2))
      have hle : (s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c ≤ m.TT := by
        have h1 : ((((s.1.1.2.1 c d : ℕ) + βM m s (ω (u + 1)).1 (bU (ℓ := ℓ) (ω := ω) (u := u) s) c : ℕ)) : ℝ) ≤
            ((m.TT : ℕ) : ℝ) := by
          rw [hreal]
          calc _ ≤ ((u : ℝ) + 1) * W := hb.2
            _ ≤ _ := by exact_mod_cast hTT
        exact_mod_cast h1
      rw [capF_val hle, hreal]
    · rw [if_neg (fun h' => hold ⟨h'.2.2.1, h'.2.2.2⟩)]
      have hEd : m.P.E d ≤ u + 1 := by
        obtain ⟨r, l, hrl⟩ := (mem_members_SPu ℓ ω h).1 hdN
        exact SPu_E_le ℓ ω h hrl
      have hEeq : m.P.E d = u + 1 := by
        by_cases hc0 : c ∈ Pool.P0078.U s.1.1
        · have hd0 : d ∉ Pool.P0078.U s.1.1 := fun hd0 => hold ⟨hc0, hd0⟩
          exact E_of_new h hdN (fun hm => hd0 ((U_of_inv h hs d).2 hm))
        · have := E_of_new h hcN (fun hm => hc0 ((U_of_inv h hs c).2 hm))
          omega
      rw [hEeq]; simp
  · intro c hc
    rw [hs1] at hc ⊢
    unfold retF kE
    rw [hxdef, rawN_code h hs, if_pos hc, Pool.P0104.decH_encH]
    by_cases hold : c ∈ Pool.P0078.U s.1.1
    · simp only [if_pos hold]
      refine ⟨?_, (hs.2.2.1 c hold).2⟩
      by_cases hr : c ∈ (Zr m ℓ ω (u + 1)).aux
      · rw [if_pos ((retN_iff h hs ((U_of_inv h hs c).1 hold)).2 hr), if_pos hr]; exact rfl
      · rw [if_neg (fun h' => hr ((retN_iff h hs ((U_of_inv h hs c).1 hold)).1 h')), if_neg hr]; exact rfl
    · simp only [if_neg hold]
      have hEc := E_of_new h ((hUx c).1 hc) (fun hm => hold ((U_of_inv h hs c).2 hm))
      have hna : c ∉ (Zr m ℓ ω (u + 1)).aux := fun ha => by have := E_lt_of_aux h ha; omega
      rw [if_neg hna, hEc, hkB]
      exact ⟨rfl, capF_val hkBle⟩
  · show (if m.P.isBase (ω (u + 1)).1.1 then _ else _) = sB m.P (sh ℓ) (ωR m ω) (u + 1)
    rw [sB, ← hs.2.2.2.1]
    show _ = if m.P.isBase (ω (u + 1)).1.1 then _ else _
    by_cases hb : m.P.isBase (ω (u + 1)).1.1 = true
    · rw [if_pos hb, if_pos hb]
      have hns : m.P.isSlot (ω (u + 1)).1.1 = false := by
        cases hsl : m.P.isSlot (ω (u + 1)).1.1
        · rfl
        · rw [m.P.slot_base _ hsl] at hb; exact absurd hb (by decide)
      have : playM m s (ω (u + 1)).1 = m.P.AB.act 0 s.2.1 (ω (u + 1)).1.2.2 := by
        rw [playM_of_ne (clock_ne hs), if_neg (by rw [hns]; decide), if_pos hb]; rfl
      unfold bU; rw [this]; rfl
    · rw [if_neg hb, if_neg hb]
  · show (Pool.P0104.capF m.TB _ : ℕ) = _
    rw [hkB, capF_val hkBle]
  · show (if isExp m.P (ω (u + 1)).1.1 then _ else _) = sA m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) (u + 1)
    rw [sA, ← hs.2.2.2.2.2.1, actv_of_inv h hs]
    show _ = if isExp m.P (ω (u + 1)).1.1 then _ else _
    by_cases he : isExp m.P (ω (u + 1)).1.1 = true
    · rw [if_pos he, if_pos he]
      have hns : m.P.isSlot (ω (u + 1)).1.1 = false ∧ m.P.isBase (ω (u + 1)).1.1 = false := by
        unfold isExp at he
        cases h1 : m.P.isSlot (ω (u + 1)).1.1 <;> cases h2 : m.P.isBase (ω (u + 1)).1.1 <;> simp_all
      have hp : playM m s (ω (u + 1)).1 = armM m s (ω (u + 1)).1 (chM m s (ω (u + 1)).1) := by
        rw [playM_of_ne (clock_ne hs), if_neg (by rw [hns.1]; decide), if_neg (by rw [hns.2]; decide)]
      have hch := chM_of_inv h hs
      have harm : ∀ o, armM m s (ω (u + 1)).1 o = armOf m.P (sh ℓ) (ωR m ω) u o := by
        intro o; cases o with
        | none => exact bA_of_inv hs
        | some c => rfl
      unfold bU
      rw [hp, harm, hch]
      unfold algCh
      rw [← hs.2.2.2.2.2.1]
      rfl
    · rw [if_neg he, if_neg he]
  · show (Pool.P0104.capF m.Tc ((s.2.2.2.2 : ℕ) + 1) : ℕ) = u + 1 + 1
    rw [hs.2.2.2.2.2.2, capF_val hTc]

end Step

end Pool.P0199

namespace Pool.P0199

open Finset Pool.P0001 Pool.P0050 Pool.P0065 Pool.P0052 Pool.P0181 Pool.P0190

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {m : MPar n ι}
  {ℓ : LossSeq n} {ω : ℕ → Yc m × Zc m}

/-- The machine state after the dummy round `0` (the copies of process round `0` sampled with round `0`'s update coin). -/
theorem inv_zero (h : Hyp m) (hTc : 1 ≤ m.Tc)
    (hfit : (Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω 0)).card ≤ m.Ns) :
    Inv ℓ ω 0 ((mach m).upd 0 (mach m).s0 (ω 0).1 (ℓ 0 ((mach m).act 0 (mach m).s0 (ω 0).1)) (ω 0).2) := by
  have hc0 : ((mach m).s0.2.2.2.2 : ℕ) = 0 := rfl
  have hupd : (mach m).upd 0 (mach m).s0 (ω 0).1 (ℓ 0 ((mach m).act 0 (mach m).s0 (ω 0).1)) (ω 0).2 =
      (Pool.P0104.validate (pp m) (initPool m (ω 0).2.2), m.P.AB.s0, 0, m.P.sA0, Pool.P0104.capF m.Tc 1) := by
    simp only [mach]
    unfold updM
    rw [if_pos (show ((0 : Fin (m.Tc + 1)) : ℕ) = 0 from rfl)]
  rw [hupd]
  -- the sampled pools are the process's round-0 start pools
  have hsp : Pool.P0065.startPools m.P.E m.P.thr0 m.P.D m.P.Lv m.P.Bt (Pool.P0104.ωz (pp m) (ω 0).2.2) 0
      (fun _ _ => ∅) = SPu m ℓ ω 0 := by
    show _ = Pool.P0065.startPools _ _ _ _ _ _ 0 (Zr m ℓ ω 0).pools
    have hp0 : (Zr m ℓ ω 0).pools = fun _ _ => ∅ := rfl
    rw [hp0]
    have : newAtT m.P.E m.P.thr0 (Pool.P0104.ωz (pp m) (ω 0).2.2) 0 = newAtT m.P.E m.P.thr0 (ωsM m ω) 0 := by
      funext r
      unfold newAtT
      refine Finset.filter_congr fun c _ => ?_
      simp only [Pool.P0104.ωz, ωsM]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h1]; exact h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h1] at h3; exact h3⟩
    unfold startPools sample
    rw [this]
  have hI1 : (initPool m (ω 0).2.2).1 = Pool.P0104.mkP (pp m) (SPu m ℓ ω 0) := by
    simp only [initPool]; rw [hsp]
  have hU : ∀ c, c ∈ Pool.P0078.U (initPool m (ω 0).2.2) ↔ c ∈ Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω 0) := by
    intro c
    rw [Pool.P0078.U, hI1, Pool.P0104.mem_U_mkP (pp m) h.hD h.hLv (SPu_inRange ℓ ω h 0), mem_members_SPu ℓ ω h]
  have hvalid : Pool.P0078.Valid m.Ns (initPool m (ω 0).2.2) := by
    unfold Pool.P0078.Valid
    refine ⟨?_, fun _ _ _ => rfl, fun c hc => ?_⟩
    · rw [show Pool.P0078.U (initPool m (ω 0).2.2) = Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω 0) from
        Finset.ext hU]
      exact hfit
    · show (if c ∈ Finset.univ.biUnion (initPool m (ω 0).2.2).1 then _ else 0) = 0
      exact if_neg hc
  have hval : (Pool.P0104.validate (pp m) (initPool m (ω 0).2.2)).1 = initPool m (ω 0).2.2 := by
    unfold Pool.P0104.validate
    split
    · rfl
    · next hv => exact absurd hvalid hv
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · show (Pool.P0104.validate (pp m) (initPool m (ω 0).2.2)).1.1 = _
    rw [hval, hI1]
  · intro c _ d _ _
    show (((Pool.P0104.validate (pp m) (initPool m (ω 0).2.2)).1.2.1 c d : ℕ) : ℝ) = _
    rw [hval]
    show ((0 : ℕ) : ℝ) = (Zr m ℓ ω 0).est c 0 - (Zr m ℓ ω 0).est c (m.P.E d)
    have he : (Zr m ℓ ω 0).est = fun _ _ => 0 := rfl
    rw [he]; simp
  · intro c hc
    show retF m (Pool.P0104.validate (pp m) (initPool m (ω 0).2.2)).1 c = _ ∧
      (kE m (Pool.P0104.validate (pp m) (initPool m (ω 0).2.2)).1 c : ℕ) = _
    rw [hval] at hc ⊢
    unfold retF kE
    have hcode : (initPool m (ω 0).2.2).2.2 c = Pool.P0104.encH (pp m) (fun _ => (0, 0)) := by
      show (if c ∈ Finset.univ.biUnion (initPool m (ω 0).2.2).1 then _ else 0) = _
      exact if_pos hc
    rw [hcode, Pool.P0104.decH_encH]
    have haux : (Zr m ℓ ω 0).aux = ∅ := rfl
    have hE0 : m.P.E c = 0 := by
      obtain ⟨r, l, hrl⟩ := (mem_members_SPu ℓ ω h).1 ((hU c).1 hc)
      have := SPu_E_le ℓ ω h hrl; omega
    rw [haux, hE0]
    exact ⟨rfl, rfl⟩
  · show (Pool.P0104.capF m.Tc 1 : ℕ) = 0 + 1
    exact capF_val hTc

/-- **The machine runs P0181's process** (process round `u` = machine round `u + 1`, process losses `ℓ(u+1)`) on every
coin path whose start pools fit, while the caps hold: before machine round `u + 1` its state satisfies `Inv u`. -/
theorem run_inv (h : Hyp m) {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ v c, m.mw v c ≤ W) :
    ∀ u, u * W ≤ m.TT → u ≤ m.TB → u + 1 ≤ m.Tc →
      (∀ v ≤ u, (Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω v)).card ≤ m.Ns) →
      Inv ℓ ω u ((mach m).run ℓ ω (u + 1))
  | 0, _, _, hTc, hfit => inv_zero h hTc (hfit 0 le_rfl)
  | u + 1, hTT, hTB, hTc, hfit => by
    have ih := run_inv h hW1 hW u
      (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ u)) hTT) (by omega) (by omega)
      (fun v hv => hfit v (by omega))
    exact inv_step h hW1 hW hTT hTB hTc (hfit (u + 1) le_rfl) ih

/-- On such paths the machine's arm at machine round `u + 1` is the process's arm at process round `u`. -/
theorem act_run (h : Hyp m) {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ v c, m.mw v c ≤ W) (u : ℕ)
    (hTT : u * W ≤ m.TT) (hTB : u ≤ m.TB) (hTc : u + 1 ≤ m.Tc)
    (hfit : ∀ v ≤ u, (Pool.P0095.members m.P.D m.P.Lv (SPu m ℓ ω v)).card ≤ m.Ns) :
    (mach m).act (u + 1) ((mach m).run ℓ ω (u + 1)) (ω (u + 1)).1 = play m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u :=
  playM_of_inv h (run_inv h hW1 hW u hTT hTB hTc hfit)

end Pool.P0199
