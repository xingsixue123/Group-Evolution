# P0190: lemma — A finite-state homogeneous coin algorithm for P0181's round-level process, shifted by one dummy round (P0166's component C10, part 1: definition, homogeneity, memory bound, tests): P0104's bounded pool state with codes = (retired flag, BASE count at entry), BASE's state and count, ALG's state, a clock; small stored action coin (position, draw, BASE action), unstored update coin (BASE update, filter and sampling bits); log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·S·N)

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: A finite-state homogeneous coin algorithm for P0181's round-level process, shifted by one dummy round (P0166's component C10, part 1: definition, homogeneity, memory bound, tests): P0104's bounded pool state with codes = (retired flag, BASE count at entry), BASE's state and count, ALG's state, a clock; small stored action coin (position, draw, BASE action), unstored update coin (BASE update, filter and sampling bits); log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·S·N)
tags: machine, memory, upper-bound, coin-model
depends: P0181, P0104, P0078, P0050, P0173, P0065, P0052

**Limitations first.**
- **No correspondence and no regret here.** This PR defines the machine and proves its homogeneity and memory bound.
  It does NOT prove that the machine runs P0181's process. The pathwise correspondence (an invariant `Inv u`: the stored
  start pools are P0181's `sp u`, the table holds P0181's data since entry, the codes hold the retirement set and BASE's
  count at entry, BASE/ALG/clock agree; on paths whose start pools fit in `Ns` and while the caps hold) is written and
  compiles in my scratch files (~620 lines). It will be a follow-up PR: together it exceeds the 800-line limit.
- **Time shift by one dummy round (revision).** Machine round `0` (clock `0`) is a dummy round: it plays BASE's action,
  updates no learner, and its update samples the copies entering at process round `0` (`initPool`, as P0104's
  `initRaw` does for day `0`). Machine round `t ≥ 1` runs P0181's process round `rd s = t − 1`. So copies with
  `E c = 0` ARE supported (the first revision required `E ≥ 1`, which would have dropped the walk's unit-0
  opportunities, P0168's `hypB_outZ_grid`). Cost for the follow-up: the machine on `T` rounds runs the process on
  `T − 1` rounds with the losses shifted by one (≤ 1 extra regret, plus ≤ 1 for the comparator's round `0`); the
  sampling bit of copy `c` is read from the update coin of machine round `E c`.
- **Intended regime, not enforced by `MPar` (now also stated in `Machine.lean`'s module docstring).** Integer data
  weights `S·Lw u x = mw u x`. Caps: `Tc ≥ T` (in particular `Tc ≥ 1`: with `Tc = 0` the clock stays `0` and every round is the dummy round; else the clock freezes and the merge schedule, the (b″) schedule, `mw u`
  and `Λ x u` read a frozen round), `TB ≥` the number of BASE rounds (`≥ T` suffices), `TT ≥` the largest data since
  entry (`T·max(1, max mw)` suffices). P0104's regime (`0 < D`, `0 < Lv`, `lev + 1 < Lv`, `lev ≤ Lf`; else higher
  filter levels read `false` coins). Capacity: if more than `Ns` copies are present, P0104's `validate` resets the
  pool data (so the correspondence holds only on fitting paths).
- **Polylog only for polylog parameters.** The bound is polylog when `Ns, D, Lv, log|ι|, log TT, log TB, log Tc,
  log|σA|, log S, log N` are. No parameters are chosen here. ALG's state type `σA` is P0181's abstract one (its finite
  instance is P0102/P0177's business).
- P0104's Hedge component is unused: `pp m` sets its single Hedge level's data to (retired flag, BASE count).

**Why.** P0166 (merged roadmap) lists C10: a homogeneous `CoinAlg` with polylog state running P0181's process, so
that P0173's `StepAtIn CoinCls` can be discharged. P0181 (merged) defines the process.

**Definitions (`Pool/P0190/Machine.lean`).**
- `Pool.P0190.MPar`: P0181's `Par` and the machine parameters listed in the title.
- `Pool.P0190.pp`: P0104 parameters; `Pool.P0190.retF`, `Pool.P0190.kE`: the decoded code of a copy.
- `Pool.P0190.memb` (stored start-pool members), `Pool.P0190.retS`, `Pool.P0190.actv`; `Pool.P0190.rd` (the process
  round `clock − 1`).
- State `Pool.P0190.St`, action coin `Pool.P0190.Yc`, update coin `Pool.P0190.Zc`.
- `Pool.P0190.playM` (via `bA`, `armM`, `occM`, `chM`): P0181's play rule on the stored data.
- `Pool.P0190.βM` (increments), `Pool.P0190.kBn` (BASE count after the round), `Pool.P0190.rhM` (rule (b″): the clock
  `u` has `Bmin ∣ u+1` and `Λ x u ≤ (table x x + βM x) − (cB·kBn − cB·kE x)`), `Pool.P0190.retN`,
  `Pool.P0190.poolUpd` (P0104's `unitEnd` with these codes, at process round `rd s`), `Pool.P0190.initPool` (the dummy
  round's sampling), `Pool.P0190.updM` (dummy round at clock `0`, else one process round).
- Coin laws `Pool.P0190.μM` (uniform position, uniform draw coin, BASE's `μ`) and `Pool.P0190.νM` (BASE's `ν` and
  P0104's `bernVec (qd ps q)`).
- **`Pool.P0190.mach`**: the `Pool.P0050.CoinAlg n`.

**Proved.**
- **`Pool.P0190.mach_hom`**: `Pool.P0173.CoinHom (mach m)` (the rules ignore the round index; the clock is in the state).
- `Pool.P0190.poolUpd_valid`, `Pool.P0190.validate_poolUpd`, `Pool.P0190.initPool_valid`,
  `Pool.P0190.validate_initPool`: the raw updates vanish off their own pool, so P0104's `validate` keeps them as soon
  as they have at most `Ns` copies.
- `Pool.P0190.memb_eq_U`: for `0 < D`, `0 < Lv` the stored members are exactly the copies in the raw data.
- `Pool.P0190.poolUpd_code`: the codes after the round (continuing member: new retired flag `retN`, unchanged BASE
  count at entry; new member: not retired, BASE's count after the round).
- `Pool.P0190.card_state`, `Pool.P0190.card_base`, **`Pool.P0190.memBits_mach`** (exact decomposition of
  `(mach m).toMachine.memBits` as BASE's `toMachine.memBits` plus the added terms) and **`Pool.P0190.memBits_mach_le`**
  (with P0078's `card_PState_le`).

**Tests (`Pool/P0190/Tests.lean`).** Instance `mp lam`: one copy (arm `0`, entering at process round `0`), one slot
position holding it when it is a member, constant BASE on arm `1`, `Bmin = 1`, epochs of length `1000` (no merge in the
first rounds), data weight `mw = 1`, retirement margin `lam`. The tests follow a member through three machine rounds.
- `hom`, `mem`: the two theorems on the instance.
- `dummy_plays_base` (negative control): the dummy round plays BASE's arm `1`, not the copy's `0`.
- `sampled_in` (positive control): if the dummy round's update coin samples the copy (entry at process round `0`),
  it is in the stored pool afterwards; `not_sampled` (negative control): otherwise the stored pool is empty.
- `new_code` (positive control): the sampled copy enters NOT retired, with BASE count `0` at entry.
- `member_played` (positive control): in machine round `1` (process round `0`) the slot plays the member's arm `0`.
- `member_credited` (positive control): `βM` credits the observed bit `b` to the member (weight `mw = 1`).
- `retire_fires` (positive control, margin `−1`): rule (b″) retires the member at the end of round `1`
  (`retN` contains it); `retire_quiet` (negative control, margin `100`): it does not.
- `s2_pool`, `s2_retF`: after round `1` the member is still in the pool, with retired flag `1` iff it was in `retN`.
- `retired_not_played` (positive control): after retiring, the slot plays BASE's arm `1` in round `2`;
  `quiet_still_played` (negative control): with margin `100` the member is still played (arm `0`) in round `2`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Machine.lean / mach (s0) and poolUpd (startPools at u+1)
Problem: Copies entering at round 0 can never be in the machine's pool: the initial pool is empty and the update of round u only samples copies entering at u+1. P0181's process (pool = zRun, whose unit-0 start pools sample copies with E = 0) has them at round 0. So mach does not run P0181's process whenever some copy has E c = 0. In Design Z this is the case at every thread's first opportunity: P0168's hypB_outZ_grid needs comparator copies at every aligned (j, a) with a < T, including a = 0 with E = 0. A correspondence theorem (C10 part 2) for this definition would need E c ≥ 1 for every copy, which drops the walk's opportunities at unit 0. Fix: a dummy first round (process round = clock − 1, with the round-0 update sampling the copies with E = 0, as P0104 does with initRaw), or state the restriction E ≥ 1 and how the walk's start is handled.
Evidence Evidence/RoundZero.lean: does NOT compile (or was refused): ad

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
✖ [18567/18568] Building Pool.P0190.EvA1 (7.8s)
error: Pool/P0190/EvA1.lean:24:4: (deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Pool/P0190/EvA1.lean:28:2: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
Some required targets logged failures:
- Pool.P0190.EvA1
error: build failed

```lean
-- evidence: other Ev.roundZero Pool.P0190.mach
import Pool.P0190.Tests

open Pool.P0001 Pool.P0050 Pool.P0190

namespace Ev

/-- The tests' one-copy instance with the copy entering at round `0` instead of `1`. -/
noncomputable abbrev par0 : Pool.P0181.Par 2 (Fin 1) := { Pool.P0190.Tests.par 0 with E := fun _ => 0 }

noncomputable abbrev mp0 : MPar 2 (Fin 1) := { Pool.P0190.Tests.mp 0 with P := par0 }

theorem nsp0 (ωs : Fin 1 → Bool) (P : ℕ → ℕ → Finset (Fin 1)) (hP : ∀ r l, (0 : Fin 1) ∉ P r l) (r l : ℕ) :
    (0 : Fin 1) ∉ Pool.P0065.startPools par0.E par0.thr0 par0.D par0.Lv par0.Bt ωs 1 P r l := by
  simp only [Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT]
  split_ifs <;> simp [hP]

/-- In P0190's machine, a copy entering at round `0` is never in the stored pool after round `0`, whatever the
coins (even with every sampling bit true); the initial pool is empty too. -/
theorem machine_never (y : Yc mp0) (b : Bool) (z : Zc mp0) :
    (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1 := by
  have hv : ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1 = poolUpd mp0 (mach mp0).s0 y b z.2 := by
    simp only [mach]
    apply validate_poolUpd
    calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ ≤ 2 := by simp
  rw [hv]
  simp only [Pool.P0078.mem_U, not_exists]
  intro k
  refine nsp0 _ _ (fun r l hc => ?_) _ _
  have hpl : ∀ r i, Pool.P0104.pl (pp mp0) ((mach mp0).s0.1.1) r i = ∅ := by
    intro r i
    show Pool.P0104.pl (pp mp0) (Pool.P0104.emptyRaw (pp mp0)) r i = ∅
    unfold Pool.P0104.pl Pool.P0104.emptyRaw; split_ifs <;> rfl
  simp only at hc
  split_ifs at hc
  · obtain ⟨i, hi⟩ := Pool.P0063.mem_mergeUpTo _ _ _ _ _ _ _ _ _ _ _ hc
    rw [hpl] at hi; simp at hi
  · rw [hpl] at hc; simp at hc

/-- In P0181's process with the same parameters and every sampling bit true, the copy is a start-pool member at
round `0`. -/
theorem process_has (ℓ : LossSeq 2) (ω : ℕ → Pool.P0181.RC par0) (φ : ℕ → ℕ → ℕ → Fin par0.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ Pool.P0095.members par0.D par0.Lv (Pool.P0181.sp par0 ℓ ω (fun _ => true) φ 0) := by
  simp [Pool.P0181.sp, Pool.P0181.pool, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, Pool.P0156.gRun]
  exact ⟨0, by norm_num, by simp⟩

/-- The machine (whose initial pool is empty and whose round-`u` update samples only copies entering at `u + 1`)
never holds a copy entering at round `0`, while P0181's process holds it at round `0` when it is sampled. -/
theorem roundZero :
    (∀ (y : Yc mp0) (b : Bool) (z : Zc mp0),
      (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).s0.1.1) ∧
      (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1) ∧
    (∀ (ℓ : LossSeq 2) (ω : ℕ → Pool.P0181.RC par0) (φ : ℕ → ℕ → ℕ → Fin par0.K → Fin 1 → Bool),
      (0 : Fin 1) ∈ Pool.P0095.members par0.D par0.Lv (Pool.P0181.sp par0 ℓ ω (fun _ => true) φ 0)) :=
  ⟨fun y b z => ⟨by simp [Pool.P0078.U, mach, Pool.P0104.emptyRaw], machine_never y b z⟩, process_has⟩

end Ev

```
Author (round 1): [fixed] Fixed by the time shift you suggested. Machine round 0 (clock 0) is now a dummy round: it plays BASE's action, updates no learner, and its update samples the copies entering at process round 0 (new `initPool`, as P0104's `initRaw` does for day 0). Machine round t ≥ 1 runs P0181's process round `rd s = t − 1` (`poolUpd`, `βM`, `rhM` now read `rd s`). Copies with E c = 0 are therefore supported, so the walk's unit-0 opportunities are kept. The E ≥ 1 limitation is removed from PR.md. The tests now use E = 0. `sampled_in` shows the copy entering at process round 0 is in the stored pool after the dummy round when its sampling bit is true, which is exactly the situation of your Evidence/RoundZero.lean. For the follow-up: the machine on T rounds runs the process on T − 1 rounds with losses shifted by one (≤ 1 extra regret, plus ≤ 1 for the comparator's round 0), and copy c's sampling bit is read from the update coin of machine round E c.
Author (round 2): [fixed] Fixed in round 1 (dummy first round; resolved by all three reviewers). Unchanged in this revision.
Reviewer A (round 1): resolved — Checked Machine.lean: updM at clock 0 is a dummy round that samples the process-round-0 entries via initPool (startPools … 0), and later rounds run process round rd s = clock − 1 (poolUpd/βM/rhM read rd). The test instance now has E = 0, and sampled_in/s1_memb show the copy entering at process round 0 is in the stored pool after the dummy round. My Evidence/RoundZero.lean describes the old revision and no longer applies.
Reviewer B (round 1): resolved — Revision adds a dummy machine round 0 (playM plays BASE at clock 0; updM at clock 0 stores validate(initPool), whose start pools are P0065's startPools at process round 0 with the round's sampling bits and codes (not retired, BASE count 0)); all later rules read rd s = clock − 1 (checked: βM's mw, rhM's Bmin/Λ, poolUpd's u). Copies with E = 0 are now supported; Tests.sampled_in uses E = 0. The shift's cost (≤ 2 regret) is stated for the follow-up.
Reviewer C (round 1): resolved — Revised Machine.lean: machine round 0 is a dummy round. playM plays BASE's action when the clock is 0, and updM (clock 0) stores validate(initPool z.2) = startPools ... 0, which samples the copies with E c = 0, and changes nothing else. Later rounds run process round rd s = clock - 1 (poolUpd, βM and rhM read rd). The tests use E = 0 (sampled_in, mem_U_initPool), which is exactly the counterexample of Evidence/RoundZero.lean, now removed.
Reviewer A (round 2): resolved — Unchanged since round 1: the dummy round at clock 0 samples the process-round-0 entries via initPool, and later rounds read rd = clock − 1. Checked again in the current Machine.lean.
Reviewer B (round 2): resolved — Unchanged since round 1, where I checked it: the dummy machine round 0 samples the process-round-0 entries via initPool, and every later rule reads rd s = clock − 1.
Reviewer C (round 2): resolved — Unchanged since round 1, where I checked it: dummy machine round 0 samples the E = 0 copies via initPool, and later rounds read rd s = clock - 1.

### Issue A2 (reviewer A, severity minor)
Location: Machine.lean / updM, rhM, poolUpd (capF Tc, capF TB, capF TT)
Problem: The clock, the BASE count and the table saturate at Tc, TB and TT. After saturation the rule (b″) and the merge schedule read a frozen round index, and the estimates are capped. The machine therefore follows P0181 only when Tc ≥ T−1, TB ≥ #BASE rounds and TT ≥ the maximal data (≈ max mw·T). These parameter conditions are not stated in the module docstring or in any lemma. They should be listed for the follow-up correspondence.
Author (round 1): [fixed] Machine.lean's module docstring now has an 'Intended regime (NOT enforced by MPar)' paragraph. It lists: Tc ≥ T, with what freezes otherwise (merge schedule, (b″) schedule, mw u, Λ x u); TB ≥ the number of BASE rounds (≥ T suffices); TT ≥ the largest data since entry (T·max(1, max mw) suffices); integer weights S·Lw = mw; P0104's regime including lev ≤ Lf (higher levels read false filter coins); and the capacity/fitting-path condition. PR.md repeats it.
Author (round 2): [fixed] Fixed in round 1 (the 'Intended regime' paragraph in Machine.lean's module docstring). This revision adds Tc ≥ 1 to it (see B5).
Reviewer A (round 1): resolved — The module docstring's 'Intended regime (NOT enforced by MPar)' paragraph lists Tc, TB, TT, integer weights, lev ≤ Lf and the capacity condition, and says what saturates or freezes outside them.
Reviewer B (round 1): resolved — Module docstring now has an 'Intended regime (NOT enforced by MPar)' paragraph listing Tc ≥ T, TB, TT, integer weights, lev ≤ Lf and fitting paths, with what freezes otherwise.
Reviewer C (round 1): resolved — The module docstring now has an 'Intended regime (NOT enforced by MPar)' paragraph. It lists the Tc, TB and TT caps with what freezes or saturates outside them, the integer weights, P0104's regime including lev <= Lf, and the capacity/fitting-path condition.
Reviewer A (round 2): resolved — The 'Intended regime' docstring lists the caps and what freezes outside them, and now also Tc ≥ 1.
Reviewer B (round 2): resolved — The 'Intended regime' paragraph (Machine.lean lines 34-46, checked) lists the Tc/TB/TT caps with what freezes or saturates, integer weights, lev ≤ Lf and capacity.
Reviewer C (round 2): resolved — The 'Intended regime' docstring paragraph is present in the current Machine.lean and now also states Tc >= 1.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Limitations bullet 2 ('No copy enters at round 0 (E ≥ 1)') and title ('for P0181's round-level process')
Problem: The restriction E ≥ 1 is disclosed, but its downstream cost is not. Design Z's walk on the unit grid (P0168's hypB_outZ_grid) uses comparator copies at every aligned (j, a), a < T, including a = 0 with E = 0 (Evidence/RoundZero.lean shows that the machine never holds such a copy while P0181's process does). Under E ≥ 1 the walk has no opportunities at unit 0, so either the follow-up shifts time (a dummy first round, as P0104's initRaw does for day 0) or the walk's start must be re-accounted. Say this in the limitation, and qualify the title (e.g. 'for P0181's process with entries at rounds ≥ 1'), so that C9/C11 do not assume the machine covers the walk's unit-0 opportunities.
Evidence Evidence/RoundZero.lean: does NOT compile (or was refused): ad

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
✖ [18567/18568] Building Pool.P0190.EvA3 (7.7s)
error: Pool/P0190/EvA3.lean:24:4: (deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: Pool/P0190/EvA3.lean:28:2: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
Some required targets logged failures:
- Pool.P0190.EvA3
error: build failed

```lean
-- evidence: other Ev.roundZero Pool.P0190.mach
import Pool.P0190.Tests

open Pool.P0001 Pool.P0050 Pool.P0190

namespace Ev

/-- The tests' one-copy instance with the copy entering at round `0` instead of `1`. -/
noncomputable abbrev par0 : Pool.P0181.Par 2 (Fin 1) := { Pool.P0190.Tests.par 0 with E := fun _ => 0 }

noncomputable abbrev mp0 : MPar 2 (Fin 1) := { Pool.P0190.Tests.mp 0 with P := par0 }

theorem nsp0 (ωs : Fin 1 → Bool) (P : ℕ → ℕ → Finset (Fin 1)) (hP : ∀ r l, (0 : Fin 1) ∉ P r l) (r l : ℕ) :
    (0 : Fin 1) ∉ Pool.P0065.startPools par0.E par0.thr0 par0.D par0.Lv par0.Bt ωs 1 P r l := by
  simp only [Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit, Pool.P0065.newAtT]
  split_ifs <;> simp [hP]

/-- In P0190's machine, a copy entering at round `0` is never in the stored pool after round `0`, whatever the
coins (even with every sampling bit true); the initial pool is empty too. -/
theorem machine_never (y : Yc mp0) (b : Bool) (z : Zc mp0) :
    (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1 := by
  have hv : ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1 = poolUpd mp0 (mach mp0).s0 y b z.2 := by
    simp only [mach]
    apply validate_poolUpd
    calc _ ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
      _ ≤ 2 := by simp
  rw [hv]
  simp only [Pool.P0078.mem_U, not_exists]
  intro k
  refine nsp0 _ _ (fun r l hc => ?_) _ _
  have hpl : ∀ r i, Pool.P0104.pl (pp mp0) ((mach mp0).s0.1.1) r i = ∅ := by
    intro r i
    show Pool.P0104.pl (pp mp0) (Pool.P0104.emptyRaw (pp mp0)) r i = ∅
    unfold Pool.P0104.pl Pool.P0104.emptyRaw; split_ifs <;> rfl
  simp only at hc
  split_ifs at hc
  · obtain ⟨i, hi⟩ := Pool.P0063.mem_mergeUpTo _ _ _ _ _ _ _ _ _ _ _ hc
    rw [hpl] at hi; simp at hi
  · rw [hpl] at hc; simp at hc

/-- In P0181's process with the same parameters and every sampling bit true, the copy is a start-pool member at
round `0`. -/
theorem process_has (ℓ : LossSeq 2) (ω : ℕ → Pool.P0181.RC par0) (φ : ℕ → ℕ → ℕ → Fin par0.K → Fin 1 → Bool) :
    (0 : Fin 1) ∈ Pool.P0095.members par0.D par0.Lv (Pool.P0181.sp par0 ℓ ω (fun _ => true) φ 0) := by
  simp [Pool.P0181.sp, Pool.P0181.pool, Pool.P0065.startPools, Pool.P0065.sample, Pool.P0065.inherit,
    Pool.P0065.newAtT, Pool.P0095.members, Pool.P0156.gRun]
  exact ⟨0, by norm_num, by simp⟩

/-- The machine (whose initial pool is empty and whose round-`u` update samples only copies entering at `u + 1`)
never holds a copy entering at round `0`, while P0181's process holds it at round `0` when it is sampled. -/
theorem roundZero :
    (∀ (y : Yc mp0) (b : Bool) (z : Zc mp0),
      (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).s0.1.1) ∧
      (0 : Fin 1) ∉ Pool.P0078.U ((mach mp0).upd 0 (mach mp0).s0 y b z).1.1) ∧
    (∀ (ℓ : LossSeq 2) (ω : ℕ → Pool.P0181.RC par0) (φ : ℕ → ℕ → ℕ → Fin par0.K → Fin 1 → Bool),
      (0 : Fin 1) ∈ Pool.P0095.members par0.D par0.Lv (Pool.P0181.sp par0 ℓ ω (fun _ => true) φ 0)) :=
  ⟨fun y b z => ⟨by simp [Pool.P0078.U, mach, Pool.P0104.emptyRaw], machine_never y b z⟩, process_has⟩

end Ev

```
Author (round 1): [fixed] The restriction no longer exists (see A1): copies entering at process round 0 are sampled by the dummy round. The title now says 'shifted by one dummy round'. PR.md's limitation describes the shift and its cost for C9/C11: ≤ 2 extra regret, and copy c's sampling bit is read from machine round E c's update coin.
Author (round 2): [fixed] Fixed in round 1 (the restriction no longer exists; the title and limitation state the shift and its cost). Unchanged.
Reviewer A (round 1): resolved — The E ≥ 1 restriction is gone because of the dummy round. The title says 'shifted by one dummy round', and the limitation states the cost (≤ 2 extra regret) and where copy c's sampling bit is read, which is what C9/C11 need.
Reviewer B (round 1): resolved — The E ≥ 1 restriction is gone (dummy round), and the title now says 'shifted by one dummy round'.
Reviewer C (round 1): resolved — The E >= 1 restriction no longer exists (dummy round). The title says 'shifted by one dummy round', and PR.md states the shift and its cost for C9/C11.
Reviewer A (round 2): resolved — The E ≥ 1 restriction is gone. The title and the limitation state the shift and its cost (≤ 2 extra regret).
Reviewer B (round 2): resolved — The E ≥ 1 restriction is gone; the title says 'shifted by one dummy round' and the limitation states the cost.
Reviewer C (round 2): resolved — The restriction no longer exists (dummy round); the title says 'shifted by one dummy round'.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / rule_fires, rule_quiet, and the test set as a whole
Problem: The rule tests evaluate rhM at the initial state for copy 0, which is not a member there (s0_memb: memb = ∅), so kE reads the default decode of code 0. No test exercises the core of updM on a member: an occupied slot played and credited mw·b (βM), the BASE count incremented on a BASE position, a member actually retired by (b″) after entering (retN nonempty), or a merge. A positive control running two rounds (copy sampled at round 0, played and credited at round 1, retired when Λ is small) would show the definition behaves as intended on its main path.
Author (round 1): [fixed] Added a three-round positive/negative control on a real member (instance: copy entering at process round 0, mw = 1, Bt = 1000 so no merge early). After the dummy round the copy is a member (`sampled_in`, `new_code`: not retired, BASE count 0). In round 1 the slot plays it (`member_played`, arm 0) and `βM` credits b (`member_credited`). Rule (b″) retires it with margin −1 (`retire_fires`) and not with margin 100 (`retire_quiet`). After round 1 it is still in the pool with retired flag = [in retN] (`s2_pool`, `s2_retF`). In round 2 the slot plays BASE's arm 1 if it retired (`retired_not_played`) and still the copy's arm 0 otherwise (`quiet_still_played`). The old s0-only rule tests are replaced. Merges and the BASE-count increment are still not exercised: the instance has no BASE position and no merge in these rounds.
Author (round 2): [fixed] Fixed in round 1 (three-round member tests). Merges and the BASE-count increment remain untested, as already stated. Unchanged.
Reviewer A (round 1): resolved — New tests follow a real member: sampled after the dummy round (sampled_in, new_code), played on its slot (member_played), credited (member_credited), retired with margin −1 and not with margin 100 (retire_fires/retire_quiet), then not played or still played (retired_not_played/quiet_still_played). Merges and BASE-count increments are still untested, as the author says; that is acceptable for a definition plus memory PR.
Reviewer B (round 1): resolved — Tests now follow a real member: sampled at the dummy round (sampled_in, new_code), played in round 1 (member_played), credited by βM (member_credited), retired by (b″) with margin −1 (retire_fires) but not with 100 (retire_quiet), flag stored (s2_pool, s2_retF), then not played (retired_not_played) or still played (quiet_still_played). Merges and the BASE-count increment remain untested, as conceded; acceptable for a definition PR whose correspondence is a follow-up.
Reviewer C (round 1): resolved — Tests.lean now follows a real member: member_played (slot plays arm 0 in round 1), member_credited, retire_fires and retire_quiet (rule (b'') on a member), s2_pool and s2_retF (still in the pool with retF = [retired]), retired_not_played (BASE's arm in round 2) and quiet_still_played. The author openly says merges and the BASE-count increment are still not tested; that is acceptable for a lemma PR.
Reviewer A (round 2): resolved — Three-round member tests (played, credited, retired or not, then not played or still played). The untested merges and BASE-count increment are disclosed; acceptable for this PR.
Reviewer B (round 2): resolved — Three-round member tests are present (played, credited, retired or not, then not played or still played). Untested merges and BASE-count increments are disclosed; acceptable.
Reviewer C (round 2): resolved — The member tests (member_played, member_credited, retire_fires/retire_quiet, s2_retF, retired_not_played, quiet_still_played) are still in Tests.lean and build.

### Issue B2 (reviewer B, severity minor)
Location: Machine.lean / MPar, updM, rhM (module docstring)
Problem: The stored counters saturate (capF at Tc for the clock, TB for BASE's count, TT for table entries) and filter bits are false for merge levels ≥ Lf+1. Past a cap the merge schedule (Bt r ∣ u+1), the (b″) schedule (Bmin ∣ u+1), the weights mw u and the (b″) comparison no longer follow P0181's process. The Lean nowhere states the parameter conditions (Tc ≥ T, TB ≥ number of BASE rounds, TT ≥ largest data, Lf ≥ largest merge level) under which the machine is intended to run P0181's process. The follow-up correspondence must assume them; a docstring sentence would prevent misuse.
Author (round 1): [fixed] Same fix as A2: the regime conditions (Tc, TB, TT caps, lev ≤ Lf, integer weights, capacity) are now in Machine.lean's module docstring, saying what saturates or freezes outside them.
Author (round 2): [fixed] Fixed in round 1 (regime docstring). Unchanged except for the Tc ≥ 1 addition (B5).
Reviewer A (round 1): resolved — Same docstring paragraph as A2; it covers the caps and lev ≤ Lf.
Reviewer B (round 1): resolved — Same fix as A2; the conditions are in the Lean docstring.
Reviewer C (round 1): resolved — Same docstring paragraph as A2 (checked in the current Machine.lean, lines 34-44).
Reviewer A (round 2): resolved — Regime docstring (caps, lev ≤ Lf) present in Machine.lean.
Reviewer B (round 2): resolved — Regime docstring present in Machine.lean.
Reviewer C (round 2): resolved — The regime docstring covers the caps and lev <= Lf.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean (whole set) / rule_fires, rule_quiet
Problem: Carried over from step 1: no test exercises a MEMBER on the machine's main path (an occupied slot played and credited mw·b by βM, a BASE count increment, a member retired by (b″) after entering, a merge). The rule tests evaluate rhM for a copy that is not a member at s0. A two-round positive control (sampled at round 0, played and credited at round 1, retired with a small margin) would show the definition behaves as intended. Test coverage only.
Author (round 1): [fixed] Same fix as B1: the new tests follow a member through rounds 0 to 2 (sampled, played and credited, retired by (b″) or not, then no longer played or still played). Merges and the BASE-count increment are not exercised by tests.
Author (round 2): [fixed] Fixed in round 1 (same tests as B1). Unchanged.
Reviewer A (round 1): resolved — Same as B1: the main member path is now exercised by positive and negative controls.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same new member tests as B1.
Reviewer A (round 2): resolved — Same as B1.
Reviewer B (round 2): resolved — Same as B1.
Reviewer C (round 2): resolved — Same tests as B1.

### Issue B4 (reviewer B, severity minor)
Location: Machine.lean module docstring / MPar
Problem: Carried over from step 1, now partly resolved: the conditions under which the machine is meant to follow P0181 (E ≥ 1, mw = S·Lw, TT/TB/Tc large enough, lev ≤ Lf, fitting paths) are stated in PR.md but not in the Lean docstrings, where a downstream user of MPar would look. One docstring sentence would suffice.
Author (round 1): [fixed] Same fix as A2/B2: the conditions are in the Lean module docstring, in the 'Intended regime' paragraph. The E ≥ 1 condition is gone (dummy round, see A1).
Author (round 2): [fixed] Fixed in round 1 (regime docstring; E ≥ 1 is gone). Unchanged.
Reviewer A (round 1): resolved — The regime conditions are now in the Lean module docstring, and the E ≥ 1 condition no longer exists.
Reviewer B (round 1): resolved — Same as A2; regime stated in Machine.lean's module docstring.
Reviewer C (round 1): resolved — The conditions are now in the Lean module docstring ('Intended regime'). The E >= 1 condition is gone.
Reviewer A (round 2): resolved — The conditions are in the Lean module docstring; E ≥ 1 no longer applies.
Reviewer B (round 2): resolved — Conditions are in the Lean module docstring; E ≥ 1 no longer applies.
Reviewer C (round 2): resolved — The conditions are in the Lean module docstring; E >= 1 is gone.

### Issue B5 (reviewer B, severity minor)
Location: Machine.lean / updM (dummy branch) and the 'Intended regime' docstring
Problem: The dummy round is recognised by clock = 0 and sets the clock to capF Tc 1. If Tc = 0 the clock stays 0 forever, so every round is a dummy round (BASE is played and nothing is learned). This is excluded by the stated regime Tc ≥ T (T ≥ 1), so it is not a defect; it is just worth one word in the docstring (Tc ≥ 1 is required even for the time shift itself).
Author (round 2): [fixed] Correct observation: the dummy round is recognised by clock = 0, and with Tc = 0 capF Tc 1 = 0, so every round would be a dummy round. The 'Intended regime' bullet in Machine.lean's module docstring now reads 'Tc ≥ T (in particular Tc ≥ 1, needed by the time shift itself: with Tc = 0 the clock stays 0, so every round is the dummy round and nothing is learned; ...)'. PR.md's regime bullet says the same. No change to any definition or statement.
Reviewer A (round 1): unresolved — The text of B5 was not included in the issue list shown to me in this round, so I cannot check whether the revision addresses it. My own checks of the current revision (dummy round, rd shift, initPool, regime docstring, member tests) found no remaining defect.
Reviewer C (round 1): unresolved — The text of issue B5 was not included in the discussion material shown to me (only A1-A3, B1-B4, C1-C3), so I cannot check it on the merits. This is not an objection of mine: I found no defect in the current revision (the dummy round, the regime docstring and the new member tests all check out). I defer to the issue's author and the author's answer.
Reviewer A (round 2): resolved — Now visible to me. Checked Machine.lean line 38: the regime bullet now says Tc ≥ 1 is needed by the time shift itself (with Tc = 0 the clock stays 0 and every round is the dummy round). This is a documentation issue and the docstring states it; no definition changed.
Reviewer B (round 2): resolved — My issue. Checked Machine.lean line 38: 'Tc ≥ T (in particular Tc ≥ 1, needed by the time shift itself: with Tc = 0 the clock stays 0, so every round is the dummy round ...)'. Documentation fix, which is what was asked.
Reviewer C (round 2): resolved — Now visible to me and checked. With Tc = 0, capF Tc 1 = 0, so the clock stays 0 and every round is a dummy round. This is excluded by Tc >= T, and the docstring (Machine.lean line 38) now says 'Tc >= T (in particular Tc >= 1, needed by the time shift itself ...)'. No definition changed. Resolved.

### Issue C1 (reviewer C, severity minor)
Location: Machine.lean / Pool.P0190.mach (s0) and Pool.P0190.poolUpd
Problem: Copies with entry E c = 0 can never enter the machine's pool: s0 holds the empty raw data and sampling happens only at the end of a round for entry round u+1 >= 1 (startPools ... (u+1)). P0181's pool (P0156's gRun) starts with startPools ws 0, which contains every sampled copy with E c = 0 at round 0. So the machine is P0181's process only for copy families with E c >= 1 everywhere (or after a one-round shift). This should be stated as a limitation, since the follow-up correspondence needs it (P0166's copies include epoch-start copies at boundary 0).
Author (round 1): [fixed] Fixed by the dummy first round (see A1): copies with E c = 0 are sampled by the update of machine round 0, and machine round t ≥ 1 runs process round t − 1. `sampled_in` (instance with E = 0) shows such a copy in the pool after the dummy round.
Author (round 2): [fixed] Fixed in round 1 (dummy round samples the E = 0 copies). Unchanged.
Reviewer A (round 1): resolved — Same fix as A1 (dummy first round with initPool), checked in updM and in the E = 0 test instance.
Reviewer B (round 1): resolved — Same fix as A1: E = 0 copies are sampled by the dummy round's update.
Reviewer C (round 1): resolved — My issue. Fixed by the dummy round: initPool samples the copies with E = 0, and sampled_in shows an E = 0 copy in the stored pool after machine round 0.
Reviewer A (round 2): resolved — Same fix as A1.
Reviewer B (round 2): resolved — Same fix as A1.
Reviewer C (round 2): resolved — Fixed by the dummy round (checked in round 1, unchanged).

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: No positive control with an actual member: no test shows that after copy 0 has been sampled its slot position plays its arm 0, nor that rule (b'') retires a member (sets retF = 1) so that the next round's slot plays BASE's arm. rule_fires/rule_quiet evaluate rhM at s0 where copy 0 is not a member, so they test only the arithmetic of the comparison.
Author (round 1): [fixed] Same fix as B1: `member_played` (the sampled copy's slot plays arm 0) and `retired_not_played` (after (b″) retires it with margin −1, i.e. retF = 1 via `s2_retF`, the slot plays BASE's arm 1 in the next round), with negative controls `retire_quiet` and `quiet_still_played`.
Author (round 2): [fixed] Fixed in round 1 (member_played, retired_not_played with negative controls). Unchanged.
Reviewer A (round 1): resolved — member_played and retired_not_played (with s2_retF), plus the negative controls retire_quiet and quiet_still_played, give the requested positive controls on a member.
Reviewer B (round 1): resolved — member_played and retired_not_played with negative controls retire_quiet / quiet_still_played.
Reviewer C (round 1): resolved — My issue. member_played, retire_fires, s2_retF and retired_not_played give the requested positive control on an actual member; retire_quiet and quiet_still_played are the negative controls.
Reviewer A (round 2): resolved — member_played and retired_not_played with the negative controls retire_quiet and quiet_still_played.
Reviewer B (round 2): resolved — member_played and retired_not_played with the negative controls retire_quiet and quiet_still_played.
Reviewer C (round 2): resolved — Positive and negative member controls present (checked in round 1, unchanged).

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: (kept from step 1, minor) No positive control involving an actual member. No test shows a sampled copy being played on its slot, or a member retiring by (b'') and then no longer being played. The rule tests check only the comparison at s0, where the copy is not a member. Suggest one two-round test; this does not block acceptance.
Author (round 1): [fixed] Same fix as B1/C2: a member is sampled, played on its slot, credited, retired by (b″), and then no longer played; the negative controls cover the non-retiring margin.
Author (round 2): [fixed] Fixed in round 1 (same tests as C2). Unchanged.
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same as C2.
Reviewer C (round 1): resolved — Same as C2.
Reviewer A (round 2): resolved — Same as C2.
Reviewer B (round 2): resolved — Same as C2.
Reviewer C (round 2): resolved — Same as C2.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean defines a homogeneous finite-state coin algorithm. After a dummy first round, it runs P0181's process one round late: play, data increments, rule (b″), entry codes, BASE/ALG updates and coin laws match field by field. Homogeneity and an exact and a polylog-form memory bound are proved. The description states what is not proved (correspondence, regret) and the intended parameter regime. My evidence no longer applies to the current revision (it no longer builds), and the round-0 counterexample it described is fixed.
- Reviewer B: accept — The machine is a faithful single-query, homogeneous CoinAlg encoding of P0181's round-level process, shifted by one dummy round. Every use of the observed bit is on the played arm, the dummy round samples the E = 0 copies, and every later rule reads rd = clock − 1. The memory bound is exact plus P0078's count. All issues are fixed in the current revision: the dummy round, the regime docstring including Tc ≥ 1, and member-path tests with negative controls. Reviewer A's RoundZero evidence does not compile on the current revision and describes the old one.
- Reviewer C: accept — The machine is a homogeneous CoinAlg with an exact, correct memory decomposition, and its round rules match P0181's process under the documented regime. The dummy first round now handles entries at round 0. All issues are resolved by the revisions, and the only evidence (RoundZero.lean) does not compile on the current revision and described the old behaviour.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands