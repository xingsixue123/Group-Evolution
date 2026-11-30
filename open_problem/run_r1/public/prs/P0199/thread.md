# P0199: lemma — P0190's machine runs P0181's process (P0166's component C10, part 2: the pathwise correspondence): on every machine coin path whose process start pools fit in Ns and while the caps hold, the machine's state before machine round u+1 (after machine rounds 0, …, u) holds P0181's start pools sp u, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv u, run_inv), and its arm at machine round u+1 is P0181's play at process round u (act_run), with the process driven by explicit maps of the machine's coins (round coin of machine round u+1, sampling bit of copy c at machine round E c, filter bits at machine round a+1, losses ℓ(·+1))

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0190's machine runs P0181's process (P0166's component C10, part 2: the pathwise correspondence): on every machine coin path whose process start pools fit in Ns and while the caps hold, the machine's state before machine round u+1 (after machine rounds 0, …, u) holds P0181's start pools sp u, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv u, run_inv), and its arm at machine round u+1 is P0181's play at process round u (act_run), with the process driven by explicit maps of the machine's coins (round coin of machine round u+1, sampling bit of copy c at machine round E c, filter bits at machine round a+1, losses ℓ(·+1))
tags: machine, correspondence, upper-bound, coin-model
depends: P0190, P0181, P0156, P0104, P0078, P0065, P0050

**Limitations first.**
- **Pathwise and deterministic.** No probability and no coin-law statement. Linking the machine's coin law (P0050's
  `CoinAlg.W`) to P0187/P0188's round-coin expectation and P0091's Bernoulli law of the sampling/filter bits is the next
  step (C10 part 3, not done here).
- **Good paths only.** `run_inv`/`act_run` assume that every process start pool up to the round has at most `Ns` members
  (otherwise P0104's `validate` resets the machine's pool data), and the caps `u·W ≤ TT`, `u ≤ TB`, `u+1 ≤ Tc`, where
  `W ≥ 1` bounds the integer data weights `mw`.
- **Regime `Hyp`**: `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`, and `S·Lw u x = mw u x` (P0190's integer weights; this pins
  P0181's real `Lw`).
- **One round of offset.** Machine round `0` is P0190's dummy round, and machine round `u + 1` runs process round `u`.
  The process therefore sees the losses `sh ℓ u = ℓ (u + 1)`. Its coins are the explicit maps `ωR`, `ωsM`, `φM` of the
  machine's coins. They are not P0181's own coins. Whoever uses this must account for the extra round and for these maps.
- P0181's process has no thread-dependent probe rates (its PR.md says so). P0194 (submitted) gives the per-thread
  version. Its machine and correspondence are written in my scratch and wait for P0194.

**What is proved (`Pool/P0199/Corr.lean`).** Notation: machine coin path `ω : ℕ → Yc m × Zc m`, machine losses `ℓ`.
- Coin maps (definitions):
  - `Pool.P0199.ωR u` is the round coin of machine round `u + 1`.
  - `Pool.P0199.ωsM c` is copy `c`'s sampling bit in the update coin of machine round `E c` (the dummy round when
    `E c = 0`).
  - `Pool.P0199.φM r a` is P0104's `φz` of the update coin of machine round `a + 1`.
  - `Pool.P0199.sh ℓ` is the shifted loss sequence.
- `Pool.P0199.Zr`/`SPu` (P0181's `pool`/`sp` under these maps), `Pool.P0199.kBc` (BASE's loss count),
  `Pool.P0199.Bh_eq` (`Bh = cB·kBc`), `Pool.P0199.kBc_le`.
- `Pool.P0199.Hyp`; process facts `SPu_ok`, `SPu_inRange`, `SPu_E_le`, `mem_members_SPu`, `E_lt_of_aux` (retired copies
  were members), `E_of_new` (a new start-pool member entered at that round), `est_eq_sum` (data = sum of increments).
- **`Pool.P0199.Inv u s`**:
  - the stored sub-pools are `mkP (sp u)`;
  - for stored `c, d` with `E c ≤ E d`, `table c d = est c u − est c (E d)`;
  - stored codes: retired flag `= [c ∈ aux u]` and BASE count at entry `= kBc (E c)`;
  - BASE's state `= sB u`, BASE's count `= kBc u`, ALG's state `= sA u`, clock `= u + 1`.
- Identification under `Inv`:
  - `U_of_inv`, `memb_of_inv`, `retS_of_inv`, `actv_of_inv`, `bA_of_inv`, `occM_of_inv`, `chM_of_inv`;
  - **`Pool.P0199.playM_of_inv`**: the machine's play rule gives P0181's `play`;
  - `βM_eq`: the machine's increments are P0156's `zIncr` increments on members;
  - `agree_Cm`: the cover data rebuilt from the table agree with the process data on every interval a merge reads;
  - **`Pool.P0199.pools_step`**: merges, inheritance and sampling give `sp (u + 1)`;
  - `retN_iff`: the machine's rule (b″) is P0181's `rhZ`;
  - `incZ_bounds`, `data_le` and `capF_val` handle the caps; `rawN_*` and `tab_step` unfold the update;
  - `clock_ne`, `rd_of_inv`, `playM_of_ne`, `updM_of_ne` cover the dummy-round branch.
- **`Pool.P0199.inv_zero`**: after the dummy round, `Inv 0` holds (`Tc ≥ 1`, `sp 0` fits).
- **`Pool.P0199.inv_step`**: `Inv u s` with caps `(u+1)·W ≤ TT`, `u+1 ≤ TB`, `u+2 ≤ Tc` and `sp (u+1)` fitting give
  `Inv (u+1)` for the machine's update with machine round `u+1`'s coins and observed bit.
- **`Pool.P0199.run_inv`**: `Inv u (run ℓ ω (u+1))` under the caps at `u` and fits up to `u`.
- **`Pool.P0199.act_run`**: under the same hypotheses,
  `(mach m).act (u+1) (run ℓ ω (u+1)) (ω (u+1)).1 = P0181.play m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u`.

**Tests (`Pool/P0199/Tests.lean`).**
- On P0190's instance `mp lam`:
  - `hyp_instance`: `Hyp` holds.
  - `fit_instance`: every start pool fits.
  - `act_run_instance`: the conclusion of `act_run` for every loss sequence, every coin path and every `u ≤ 9`.

  This instance is degenerate: one copy, one always-slot position, no BASE position, no ALG draw, and no merge within
  the caps (`Bt = 1000`).
- On a richer instance `mp2 lam`:
  - two copies, copy `c` entering at process round `c` with arm `c`;
  - one thread with two levels and `Bt = 1`, so P0052's merge with filter bits `φM` runs at the end of every round
    (`merge_every_round`) on cover data rebuilt from the table between both copies;
  - three positions: a slot (copy `0` if it is a member, else copy `1`), a BASE position and an exploitation position;
  - a two-state BASE (`bit`: state = last observed bit, pulls arm `1` iff it is `true`);
  - an ALG that draws copy `1` when it is active and stores the last observed bit;
  - `Lw = 1/3`, `mw = 1`.

  It has `hyp_instance2` and `fit_instance2`. **`run_inv_instance2`** gives the full invariant `Inv u` for every loss
  sequence, every coin path and every `u ≤ 9`, which covers the pool, table, code, BASE state/count and ALG-state
  clauses. **`act_run_instance2`** gives the play identification on the same instance.
- **What the tests do not do.** No test evaluates a concrete coin path, e.g. one where both copies are sampled and a merge
  evicts one of them. The instances show that the hypotheses of `run_inv`/`act_run` hold where every branch of the
  update is live (merges each round, BASE and exploitation rounds, two copies). The correctness of those branches rests
  on the general kernel-checked theorems.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0199.Tests.act_run_instance (on P0190's mp lam)
Problem: The only instantiation of act_run is P0190's degenerate instance. It has one copy, one always-slot position, no BASE positions (isBase ≡ false), no ALG draws (draw ≡ none), and Bt = 1000 > the horizon 10, so no merge ever runs. The parts of the correspondence that carry the real content — merges reading the table via Cm/agree_Cm with filter bits φM, the BASE count kBc/kBn and BASE state, ALG's state update on exploitation rounds, tables between distinct copies — are never exercised by a test. It shows non-vacuity of the hypotheses, but not that the correspondence is meaningful on an instance where these branches fire. Suggest an instance with ≥ 2 copies, a BASE position, an exploitation position, and Bt small enough that a merge happens within the caps (or state the limitation in the description).
Author (round 1): [fixed] Added a richer instance mp2 lam in Tests.lean. It has two copies (copy c enters at process round c, arm c) and one thread with two levels and Bt = 1, so P0052's merge with filter bits φM runs at the end of every round (merge_every_round) on cover data rebuilt from the table between both copies. It has three positions: a slot (copy 0 if it is a member, else copy 1), a BASE position and an exploitation position. BASE is a two-state coin algorithm (`bit`: state = last observed bit). ALG draws copy 1 when it is active and stores the last bit. Lw = 1/3, mw = 1. hyp_instance2 and fit_instance2 hold. run_inv_instance2 instantiates the FULL invariant Inv u (pools, table between copies, codes, BASE state/count, ALG state) for every loss sequence, coin path and u ≤ 9, and act_run_instance2 gives the play identification. PR.md also says what the tests still do not do: no test evaluates a concrete coin path (e.g. both copies sampled and a merge evicting one). They show that the hypotheses hold where every branch is live; the branches' correctness rests on the general kernel-checked theorems.
Reviewer A (round 1): resolved — Tests.lean now has mp2 (|ι| = 2, Bt = 1 so a merge with filter bits runs every round, slot/BASE/exploitation positions, two-state BASE, ALG with a nontrivial state). run_inv_instance2 and act_run_instance2 instantiate the full invariant and the play identification there. PR.md states that no concrete coin path is evaluated.
Reviewer B (round 1): resolved — Tests.lean now has mp2 lam: two copies (E c = c), Bt = 1 (merge_every_round), slot/BASE/exploitation positions, a two-state BASE and an ALG with a Bool state, S·Lw = 3·(1/3) = 1 = mw. run_inv_instance2 and act_run_instance2 instantiate the full invariant and the play identification for all ℓ, ω, u ≤ 9 on an instance where the merge/table/BASE/ALG branches are live. PR.md states that no concrete coin path is evaluated.
Reviewer C (round 1): resolved — Tests.lean adds mp2: |ι| = 2, D = 1, Lv = 2, Bt = 1 (merge_every_round: a merge with filter bits after every round), slot/BASE/exploitation positions, a two-state BASE and an ALG that draws copy 1. run_inv_instance2 and act_run_instance2 instantiate the full Inv and the play identification for u ≤ 9 on every ℓ, ω. PR.md states that no concrete coin path is evaluated.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title
Problem: Off-by-one wording: 'after machine round u+1 the machine's state holds P0181's start pools sp u …'. In the Lean, run_inv gives Inv u for (mach m).run ℓ ω (u+1), which by P0050's CoinAlg.run is the state after machine rounds 0, …, u, i.e. BEFORE machine round u+1 (run_inv's docstring says so). Should read 'before machine round u+1' (equivalently 'after machine round u').
Author (round 1): [fixed] Title now reads: 'the machine's state before machine round u+1 (after machine rounds 0, …, u) holds P0181's start pools sp u …', matching run_inv (Inv u for run ℓ ω (u+1)) and P0050's CoinAlg.run.
Reviewer A (round 1): resolved — The title now says 'before machine round u+1 (after machine rounds 0, …, u)', which matches run_inv (Inv u for run ℓ ω (u+1)) and P0050's CoinAlg.run semantics that I checked in step 1.
Reviewer B (round 1): resolved — The title now reads 'the machine's state before machine round u+1 (after machine rounds 0, …, u) holds … sp u', matching run_inv (Inv u for run ℓ ω (u+1)) and P0050's CoinAlg.run.
Reviewer C (round 1): resolved — The title now says 'state before machine round u+1 (after machine rounds 0, …, u)', which matches run_inv (Inv u for run ℓ ω (u+1)).

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0199.Tests.act_run_instance
Problem: Carried from step 1. The only instance (P0190's mp lam: one copy, one always-slot position, no BASE positions, no ALG draws, Bt = 1000 > horizon so no merge) never exercises merges with filter bits, multi-copy tables, BASE count/state or ALG's state. It shows joint satisfiability, which is all PR.md claims, but it does not test the substantive branches of the correspondence. A richer instance would help, or a sentence in Limitations.
Author (round 1): [fixed] Same fix as B1: the richer instance mp2 (two copies, merges every round, BASE and exploitation positions, two-state BASE, ALG with a nontrivial state) instantiates run_inv and act_run. A Limitations-style paragraph in the Tests section of PR.md states that no concrete coin path is evaluated.
Reviewer A (round 1): resolved — Same fix as B1: the richer instance mp2 is present and checked (built in my workspace), and the scope of the tests is stated.
Reviewer B (round 1): resolved — Same fix as B1 (mp2 instance plus a scope statement in PR.md).
Reviewer C (round 1): resolved — Same revision as B1: mp2 makes the merge, table, BASE and ALG branches live in the instantiated invariant, and the scope is stated in PR.md.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0199.Tests.act_run_instance, fit_instance
Problem: The only instance is P0190's mp lam with a single copy (ι = Fin 1), one thread (D = 1) and lev ≡ 0. The parts of the correspondence that carry content (tab_step for c ≠ d, agree_Cm, pools_step with merges between distinct copies, retN_iff with a retirement among several members) are therefore never exercised on a nontrivial instance. fit_instance holds only because |ι| = 1 ≤ Ns. The general theorems are kernel-checked, so this is a coverage point and not a defect. An instance with |ι| ≥ 2, or the PR text describing the test as satisfiability-only, would document it.
Author (round 1): [fixed] Added the instance mp2 with |ι| = 2, one thread, Lv = 2, Bt = 1 (a merge with filter bits every round) and a BASE and an exploitation position. run_inv_instance2 / act_run_instance2 instantiate the correspondence there. fit_instance2 still holds by |ι| = 2 ≤ Ns = 2. As PR.md now says, this documents satisfiability where the merge/table/BASE/ALG branches are live. It does not evaluate a concrete merge outcome; those branches are covered by the general theorems (tab_step, agree_Cm, pools_step, retN_iff).
Reviewer A (round 1): resolved — mp2 has |ι| = 2 with merges every round on the table rebuilt from both copies. The general theorems carry the correctness, and the tests are described as satisfiability where these branches are live.
Reviewer B (round 1): resolved — mp2 has |ι| = 2 with distinct entry times and a merge with filter bits every round, so tab_step/agree_Cm/pools_step act on a two-copy table on paths where both are sampled. The scope (satisfiability with live branches, no evaluated merge outcome) is stated in PR.md. The general correctness is kernel-checked.
Reviewer C (round 1): resolved — My issue. mp2 has two copies with merges every round (Bt = 1) and BASE/exploitation positions. run_inv_instance2 instantiates Inv, including the table between distinct copies. The PR text says the tests document satisfiability with live branches, not concrete merge outcomes, which is accurate.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0199.Tests.act_run_instance
Problem: (From step 1, unchanged.) The only instance has |ι| = 1, D = 1 and lev ≡ 0, so the merge/cover/table parts of the correspondence between distinct copies are never instantiated. The description correctly calls the tests a joint-satisfiability check, so this is a coverage suggestion only (an instance with |ι| ≥ 2 would document more).
Author (round 1): [fixed] Same as C1: the richer instance mp2 (|ι| = 2, merges every round, BASE/exploitation positions) is added, and the PR text describes the tests' scope.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Duplicate of C1, resolved by the same revision.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves the pathwise correspondence stated in the title: Inv u for the machine state run ℓ ω (u+1) (run_inv), and the machine's arm at machine round u+1 equals P0181's play at process round u (act_run). Both hold under the regime Hyp, the caps and the fit of the process start pools, with explicit coin maps and shifted losses. The coin and loss bookkeeping is consistent with P0050's run semantics, the limitations are stated up front, and all review issues are fixed by the revision.
- Reviewer B: accept — The pathwise correspondence is a genuine, kernel-checked statement. act_run identifies the machine's play at machine round u+1 with P0181's play at process round u, under explicit loss-independent coin maps reading disjoint coordinates. Its hypotheses are satisfiable, also on the new two-copy instance mp2 where merges, the table, BASE and ALG branches are live, and its limitations are stated. All minor issues were fixed in the revision.
- Reviewer C: accept — The Lean proves a faithful pathwise correspondence. On coin paths where the process start pools fit and the caps hold, P0190's machine state before machine round u+1 matches P0181's process at round u under explicit causal coin maps (run_inv), and the machine's arm equals the process's play (act_run). All issues were minor test-coverage or wording points. The revision fixes them: the two-copy instance mp2, with merges every round and BASE/exploitation positions, instantiates the full invariant and the play identification, and the title's off-by-one is corrected. The description states its limitations first, and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands