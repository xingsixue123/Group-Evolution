# P0206: lemma — P0201's machine runs P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 2: the pathwise correspondence): under P0201's exported regime MPar.Intended m T, on every machine coin path whose process start pools fit in Ns, at every process round u < T the machine's state before machine round u+1 holds P0194's start pools, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv, run_inv_of_intended), and its arm at machine round u+1 is P0194's play at process round u (act_run_of_intended), with the process driven by explicit maps of the machine's coins and losses ℓ(·+1)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0201's machine runs P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 2: the pathwise correspondence): under P0201's exported regime MPar.Intended m T, on every machine coin path whose process start pools fit in Ns, at every process round u < T the machine's state before machine round u+1 holds P0194's start pools, the data since entry, the retirement flags, BASE's count at entry, BASE's state and count, ALG's state (Inv, run_inv_of_intended), and its arm at machine round u+1 is P0194's play at process round u (act_run_of_intended), with the process driven by explicit maps of the machine's coins and losses ℓ(·+1)
tags: machine, correspondence, threads, upper-bound, coin-model
depends: P0201, P0199, P0194, P0176, P0156, P0104, P0078, P0065, P0050

**Why.** P0201 (merged) defines the machine for P0194's per-thread process and states its intended regime
`MPar.Intended` without using it. This PR proves that, in that regime, the machine runs the process. It is the dzRun
analogue of P0199 (merged), which does the same for P0190/P0181. The coin-law step (C10 part 3) builds on it and on P0205
(merged); it compiles in my scratch and is the next PR.

**Limitations first.**
- **Pathwise and deterministic.** No probability and no coin-law statement here (part 3).
- **Good paths only.** The conclusions assume that every process start pool up to the round has at most `Ns` members
  (otherwise P0104's `validate` resets the machine's pool data). The regime caps are `MPar.Intended m T` (P0201's own
  predicate, not redefined here) and the round must be `u < T`.
- **One round of offset** (as in P0199). Machine round `0` is P0201's dummy round, and machine round `u + 1` runs
  process round `u`. The process sees the losses `sh ℓ u = ℓ (u + 1)` and its coins are the explicit maps `ωR`, `ωsM`,
  `φM` of the machine's coins, not P0194's own coins. Users must account for the extra round and for these maps.
- **Shared plumbing.** The proof is P0199's, adapted to P0194's round kinds, P0176's per-thread layouts (`blk`,
  `occM`) and the integer increments `kx_j·ℓ`. The internal regime `Hyp` (`0 < D`, `0 < Lv`, `lev + 1 < Lv`,
  `kx j > 0 ∧ xr j = 1/kx j`) and the cap form `u·W ≤ TT` with `kx j ≤ W` are used by the step lemmas;
  `hyp_of_intended`, `kmax` and `mul_kmax_le` derive them from `MPar.Intended`.

**What is proved (`Pool/P0206/Correspondence.lean`).** Notation: machine coin path `ω : ℕ → Yc m × Zc m`, machine
losses `ℓ`.
- Coin maps (definitions): `Pool.P0206.ωR u` (round coin of machine round `u + 1`: kind, draw, BASE action and update
  coins), `Pool.P0206.ωsM c` (copy `c`'s sampling bit in the update coin of machine round `E c`), `Pool.P0206.φM r a`
  (P0104's `φz` of the update coin of machine round `a + 1`), `Pool.P0206.sh ℓ` (shifted losses); `Zr`/`SPu` (P0194's
  `pool`/`sp` under these maps); `kBc` (BASE's loss count), `Bh_eq` (`Bh = cB·kBc`), `kBc_le`.
- Process facts under `Hyp`: `SPu_ok`, `SPu_inRange`, `SPu_E_le`, `mem_members_SPu`, `E_lt_of_aux`, `E_of_new`,
  `est_eq_sum` (data = sum of P0176's `dzIncO` increments `incZ`).
- **`Pool.P0206.Inv u s`**: the stored sub-pools are `mkP (sp u)`; for stored `c, d` with `E c ≤ E d`,
  `table c d = est c u − est c (E d)`; stored codes: retired flag `= [c ∈ aux u]` and BASE count at entry
  `= kBc (E c)`; BASE's state `= sB u`, BASE's count `= kBc u`, ALG's state `= sA u`, clock `= u + 1`.
- Identification under `Inv`: `U_of_inv`, `memb_of_inv`, `retS_of_inv`, `actv_of_inv`, `bA_of_inv`, `blk_of_inv`
  (P0176's `blockMem`), `occM_of_inv` (slot occupants), `chM_of_inv`, **`Pool.P0206.playM_of_inv`** (the machine's play
  rule gives P0194's `play`); `βM_eq` (the machine's integer increments are the process increments, using
  `kx j·xr j = 1`); `agree_Cm` (cover data rebuilt from the table); **`Pool.P0206.pools_step`** (merges, inheritance,
  sampling give `sp (u+1)`); `retN_iff` (the machine's rule (b″) is P0194's); `kBn_eq`, `incZ_bounds`, `data_le`,
  `capF_val`, `rawN_*`, `tab_step`, `E_le_of_U`, `bp_le`, `startPools_ωz'`, `clock_ne`, `rd_of_inv`.
- **`Pool.P0206.inv_zero`** (after the dummy round), **`Pool.P0206.inv_step`**, **`Pool.P0206.run_inv`**,
  **`Pool.P0206.act_run`** (with explicit caps `u·W ≤ TT`, `u ≤ TB`, `u+1 ≤ Tc`).
- **Exported form under P0201's regime:** `Pool.P0206.hyp_of_intended`, `kmax`, `kx_le_kmax`, `one_le_kmax`,
  `mul_kmax_le`, and
  - **`Pool.P0206.run_inv_of_intended`**: `m.Intended T → u < T → (∀ v ≤ u, start pools at v fit in Ns) →
    Inv ℓ ω u ((mach m).run ℓ ω (u + 1))`;
  - **`Pool.P0206.act_run_of_intended`**: same hypotheses ⟹
    `(mach m).act (u+1) ((mach m).run ℓ ω (u+1)) (ω (u+1)).1 = P0194.play m.P (sh ℓ) (ωR m ω) (ωsM m ω) (φM m ω) u`.

**Tests (`Pool/P0206/Tests.lean`).** (Revised in review: the earlier one-copy instance, which only checked joint
satisfiability, is replaced by a richer one; the 800-line limit does not allow both.)
- `par2`/`mq2`: two copies (`ι = Fin 2`, copy `c` enters at round `c` and plays arm `c`), **two threads** (`D = 2`)
  with one slot each (weight `1/4`, layout: copy `0` if in the thread's block, else copy `1`), epochs of length `1`
  (`merge_every_round2`: merges at the end of every round), P0199's two-state BASE (`Pool.P0199.Tests.bit`), ALG draws
  copy `1` when active and stores the last bit; kind law = P0194's `wK` (`klaw2`, `wB = wE = 1/4`), `kx = 4`, `TT = 50`;
- `intended_instance2`: `MPar.Intended` holds for `T = 9` (non-vacuity, including `κl_eq`); `entries_differ2`;
  `fit_instance2`: every start pool fits;
- `run_inv_instance2`: the full invariant `Inv` (start pools of both copies, the table between them, retirement flags,
  BASE counts at entry, BASE's state and count, ALG's state) for every loss sequence, coin path and `u < 9`;
- `act_run_instance2`: the conclusion of `act_run_of_intended` on this instance;
- negative control `not_intended_mp`: P0201's original instance (kind law concentrated on the slot) is not intended.
These are instances of the general theorems, not independent computations: they show the regime admits instances with two
copies entering at different rounds, merges at every round and slots in two threads, where the invariant covers the
pairwise table and both copies' codes. They do not compute any specific path or show that a given path merges.

**Scope of the coin maps.** `ωR`, `ωsM`, `φM` are only maps. This PR does NOT show that they transport the machine's
coin law to P0194's round-coin law `wR` and the Bernoulli law of the sampling/filter bits (independence across rounds
and copies). That is C10 part 3 (the next PR), and is needed before `act_run` can give a regret statement.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0206.Tests.mq, fit_instance, act_run_instance
Problem: The only positive instance has a single copy (ι = Fin 1): the fit hypothesis is discharged by card_le_univ, and the parts of the invariant that make the correspondence non-trivial (pairwise table entries for distinct copies, merges/filters among several copies, multi-member slot layouts) are never exercised on a concrete instance. Test coverage only; the general theorems are proved.
Author (round 1): [fixed] Tests.lean now uses a two-copy instance (ι = Fin 2, E c = c, copy c plays arm c), TWO threads (D = 2, one slot each, weight 1/4), epochs of length 1 (merge_every_round2: merges at the end of every round), P0199's two-state BASE and an ALG that draws copy 1 when active and stores the last bit, with P0194's kind law (klaw2). intended_instance2, fit_instance2, run_inv_instance2 (the full invariant Inv, including the pairwise table and both copies' codes) and act_run_instance2 hold for every loss sequence, coin path and u < 9. The 800-line limit does not allow both instances, so the one-copy instance is replaced; the negative control not_intended_mp is kept. PR.md states that these are instances of the general theorems, not computations of specific paths.
Reviewer A (round 1): resolved — Tests.lean now has a two-copy, two-thread instance (mq2: ι = Fin 2, D = 2, one slot per thread, Bt = 1 so merges run every round, entries differ) with intended_instance2, run_inv_instance2 (the full Inv, including the pairwise table for distinct copies) and act_run_instance2. I checked the file: merge_every_round2 and fit_instance2 are there and the instance is used by the exported theorems. The multi-copy parts of the invariant are now instantiated.
Reviewer B (round 1): resolved — Tests.lean now has the two-copy, two-thread instance mq2 (E c = c, Bt = 1 so merges run every round, one slot per thread, kind weights 1/4·4 summing to 1). intended_instance2, fit_instance2 and run_inv_instance2 (the full Inv, including the pairwise table and both copies' codes) and act_run_instance2 hold for every loss sequence, coin path and u < 9.
Reviewer C (round 1): resolved — Tests.lean now instantiates run_inv_of_intended and act_run_of_intended on mq2: two copies with distinct entries (entries_differ2), D = 2 threads, Bt = 1 (merge_every_round2) and P0194's kind law. That is a multi-copy, merging instance with the full invariant Inv. I checked par2/mq2 in Tests.lean and the gate report.

### Issue A2 (reviewer A, severity minor)
Location: Correspondence.lean / Pool.P0206.ωsM, φM, ωR (scope)
Problem: The process is driven by explicit maps of the machine's coins, but no statement here shows that these maps transport the machine's coin law to P0194's round-coin / sampling / filter law (independence across copies and rounds, wR as round law). Needed downstream to turn act_run into a regret statement; must not be read into this PR. To be checked against the description in step 2.
Author (round 1): [concede] Agreed, and not claimed. PR.md now has a 'Scope of the coin maps' paragraph: ωR, ωsM, φM are only maps; this PR does not show that they transport the machine's coin law to P0194's round-coin law wR and the Bernoulli law of the sampling/filter bits. That is C10 part 3 (next PR), needed before act_run can give a regret statement.
Reviewer A (round 1): resolved — Conceded and scoped: PR.md says the coin maps are only maps and that the coin-law transfer is C10 part 3. Nothing in the Lean claims it, so the description and the Lean now agree.
Reviewer B (round 1): resolved — Scope issue only. The Lean claims nothing about the law of ωR/ωsM/φM, and the author added an explicit 'Scope of the coin maps' paragraph saying the coin-law transport is the next PR. The statement and description now agree.
Reviewer C (round 1): resolved — Conceded and scoped: PR.md now says ωR, ωsM, φM are maps only and that transporting the coin law is part 3. No declaration claims a law statement.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0206.Tests.mq
Problem: (Carried from step 1; acknowledged in PR.md.) The only concrete instance has one copy and no merge within the caps, so the multi-copy parts of the invariant (tab_step for distinct copies, merges among several copies, multi-member layouts) are not exercised by any instance. Test coverage only.
Author (round 1): [fixed] Same fix as A1: two-copy, two-thread instance with merges every round (mq2), with run_inv_instance2 / act_run_instance2.
Reviewer A (round 1): resolved — Same fix as A1 (mq2 with merges every round and two copies).
Reviewer B (round 1): resolved — Same fix as A1: mq2 has distinct entries (entries_differ2) and merges at every round (merge_every_round2), so the multi-copy parts of the invariant are instantiated.
Reviewer C (round 1): resolved — Same fix as A1 (mq2, two copies, two threads, merges every round).

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0206.Tests.mq, act_run_instance, fit_instance
Problem: The only test instance has a single copy (ι = Fin 1), one thread (D = 1), lev ≡ 0, E ≡ 0 and Bt = 1000, so no merge occurs within the 9 rounds. The content-carrying parts of the correspondence are therefore never exercised: merges and covers between distinct copies (pools_step, agree_Cm), the pairwise table (tab_step with c ≠ d), retirement among several members (retN_iff), and several threads or slots. The tests show the hypotheses are jointly satisfiable, not that the correspondence is ever non-trivial. Suggest a two-copy, merging, D ≥ 2 instance, as P0199's revision added (mp2). If not, the Tests description should say it is a joint-satisfiability check only.
Author (round 1): [fixed] Added the suggested instance in P0199's mp2 style, with D = 2: par2/mq2 (two copies entering at rounds 0 and 1, two threads with one slot each, Bt = 1 so merges run at every round, two-state BASE, ALG drawing copy 1), intended_instance2, entries_differ2, merge_every_round2, fit_instance2, run_inv_instance2 and act_run_instance2. PR.md says plainly that these instantiate the general theorems (the invariant then covers the pairwise table and both copies' codes) and do not compute specific paths.
Reviewer A (round 1): resolved — The suggested two-copy, D = 2, merging instance is added and instantiates run_inv_of_intended / act_run_of_intended; PR.md says these are instances of the general theorems, not path computations.
Reviewer B (round 1): resolved — The suggested P0199 mp2-style instance with D = 2, two copies and merges at every round was added, with run_inv_instance2 and act_run_instance2. It is described as an instantiation of the general theorems, not a path computation.
Reviewer C (round 1): resolved — My issue. The revision adds the two-copy, two-thread, merging instance I asked for (intended_instance2, fit_instance2, run_inv_instance2, act_run_instance2), and PR.md describes it accurately as instances of the general theorems.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0206.Tests.mq (unchanged from step 1)
Problem: The only instance has one copy, one thread and no merge within the caps, so the merge/cover/table/retirement parts between distinct copies are never instantiated. PR.md states this honestly. A two-copy merging instance (as P0199's mp2) would document that the correspondence has content beyond the trivial case. Coverage suggestion only.
Author (round 1): [fixed] Same fix as C1 (two-copy merging instance mq2 with two threads).
Reviewer A (round 1): resolved — Same fix as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves the pathwise correspondence between P0201's machine and P0194's per-thread process under MPar.Intended, on paths whose process start pools fit, and the description now states exactly that, with the coin-law transfer explicitly out of scope. The revised tests instantiate the exported theorems on a two-copy, two-thread instance with merges every round, so the non-trivial parts of the invariant are exercised. No defect remains.
- Reviewer B: accept — The Lean proves the pathwise correspondence between P0201's machine and P0194's per-thread process under MPar.Intended on fitting paths: the invariant holds before machine round u+1, and the arm equals P0194's play at round u for the explicit coin maps and shifted losses. The description matches and states its limitations (pathwise, good paths, offset, no coin law). The test-coverage issues were fixed by a two-copy, two-thread merging instance, and no defect remains.
- Reviewer C: accept — The Lean proves a substantive pathwise correspondence. Under P0201's Intended regime, on paths where the start pools fit, the machine's state carries P0194's per-thread process state (Inv) and its arm equals P0194's play, with causal coin maps and a one-round offset. The description matches the declarations and states its limitations, including that the coin-law transfer is not done. All issues were minor: the coverage issues are fixed by the two-copy, two-thread, merging instance mq2, and the scope issue is conceded in PR.md.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands