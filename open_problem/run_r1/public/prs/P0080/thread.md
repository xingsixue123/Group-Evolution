# P0080: lemma — The K-query machine (P0072) runs P0052's process (P0045 C7, part c): on every coin path where no cap binds, its state at every round has P0061's start pools, true losses since entry and in-epoch counts, and (nonempty start pool) the sum over an epoch of Hedge's per-state expected loss equals P0061's hedgeLoss over the start pool

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The K-query machine (P0072) runs P0052's process (P0045 C7, part c): on every coin path where no cap binds, its state at every round has P0061's start pools, true losses since entry and in-epoch counts, and (nonempty start pool) the sum over an epoch of Hedge's per-state expected loss equals P0061's hedgeLoss over the start pool
tags: machine, pool, correspondence, upper-bound
depends: P0072, P0068, P0061, P0052, P0009

**Limitations first.**
- This is deterministic, pathwise correspondence. It contains no probability, no law bridge to P0063's coin array
  (P0071's coin space) and no regret bound.
- Everything holds under the hypothesis `NoCap` (every start-pool level has at most `M` copies, levels above `Lv` are
  empty, up to the current epoch). On good runs this follows from P0063-type bounds with `M ≥ max(S, s0)` and
  `Lv ≥ L+1` for P0062's schedule `levPR L`. That step is not done here.
- Still open for C7: the law bridge from this path model to P0071's coin space, a good-run version of P0071's
  `expected_bound` (its `hA` is stated for every coin vector), and the assembly.

**Setting** (`Pool/P0080/Corr.lean`). P0072's `kMachine` is driven by a coin path `ω : ℕ → Coin` (one coin per
round, read only at epoch ends) and initial sampling bits `s0`:
- `Pool.P0080.runN`: the realized state, i.e. P0072's `runK` on the path;
- `Pool.P0080.runN_succ`.
P0052's process uses the data read off the path:
- `Pool.P0080.ωsX`: sampling bits. A copy of epoch `e ≥ 1` reads the sampling bits of the coin at round `eB − 1`;
  epoch 0 reads `s0`.
- `Pool.P0080.φX`: filter bits. The merges at the end of epoch `a` read the coin at round `aB + B − 1`.
- `Pool.P0080.Ctrue`: true cover data, the cumulative losses up to epoch `e`, `Σ_{u < eB} ℓ_u(arm)`.
- `Pool.P0080.SP`: P0061's `startPool` of this process.

**Proved.**
- `Pool.P0080.Inv ℓ P a t x`, for the state `x` at the start of round `t` in epoch `a`:
  - levels `= finL P`;
  - `D c g = Σ_{u ∈ [max(E c, E g)·B, t)} ℓ_u(arm c)` for pool copies `c, g`;
  - `cnt c = Σ_{u ∈ [aB, t)} ℓ_u(arm c)`;
  - pool copies have `E c ≤ a`.
- `Pool.P0080.agree_Cdat`. At an epoch end, P0072's rebuilt cover data `Cdat` agree with `Ctrue` on interval losses
  between breakpoints (P0068 `AgreeOn` on the pool, at `bp (a+1)`).
- `Pool.P0080.inv_addBits`: one round of queried bits keeps the invariant. It uses `bitOf_qobs` (a pool copy's
  observed bit is its arm's loss bit) and `sadd_val` (no saturation before the horizon `NE·B`).
- `Pool.P0080.inv_endEpoch`: the epoch-end step keeps the invariant, given that no cap binds at epochs `a, a+1`.
  - The machine's `mergeUpTo` with `Cdat` and its filter coins equals P0052's `pools (a+1)`. This uses
    `mergeUpTo_congr_φ` and P0068's `mergeUpTo_congr_bp`, with merge inputs inside the start pool (`stage_inP`).
  - The new copies are P0052's `newAt (a+1)` (`newAtM_eq`).
  - The caps are identities (`capM_eq`).
  - The data of new copies are 0, counts reset (`endEpoch_D`, `endEpoch_cnt`).
- `Pool.P0080.inv_init`: the initial state.
- **`Pool.P0080.inv_run`**: for `0 < B`, every `t ≤ NE·B` with `NoCap B M … (t / B)` satisfies
  `Inv ℓ (SP … (t / B)) (t / B) t (runN … t)`.
- `Pool.P0080.hedgeAt_eq`. Under the invariant, with a nonempty pool, P0072's `hedgeAt` at round `aB + r` equals
  P0061's per-round Hedge term over the pool, with losses `xE B ℓ a r c = ℓ_{aB+r}(arm c)`.
- **`Pool.P0080.sum_hedgeAt_epoch`**. If `NoCap` holds up to `a`, `(a+1)B ≤ NE·B` and the start pool of epoch `a` is
  nonempty, then `Σ_{r<B} hedgeAt (aB + r) (runN …) = Pool.P0061.hedgeLoss (start pool of a) η B (xE B ℓ a)`.
  Here `hedgeAt` is the expectation over the played copy given the realized state at a fixed coin path, NOT the
  machine's expected loss (P0072's `expLoss`, which also averages over coins); that average is not addressed here.
- *Remark (informal, not a declaration of this PR):* combined with P0061 `hedgeLoss_le`, this gives, on each coin path
  with `NoCap` up to `a` and a nonempty start pool, Hedge loss over epoch `a` within `log|P|/η + ηB/2` of every
  start-pool copy. This is the per-epoch bound on **good (NoCap) runs only**, in terms of this PR's path coins
  (`ωsX`, `φX`). It does **not** supply hypothesis `hA` of P0071's `expected_bound` as stated: `hA` quantifies over
  every coin vector of P0071's coin space, including cap-binding runs. Using it needs (i) `expected_bound` restated
  with `hA` restricted to good runs (or `A` redefined off good runs) and (ii) the law bridge from this path model to
  P0071's coin space. Both are open.

**Relation to P0078** (under review, noticed after this was written): P0078 encodes the same baseline as a P0064
`QCoinAlg` with its own correspondence (`run_inv`). This PR continues the merged P0072 encoding and adds the
per-epoch Hedge identity (`sum_hedgeAt_epoch`), which P0078 defers to a follow-up. The two encodings differ in
initialization: P0072 samples epoch 0's copies at initialization, while P0064 requires a deterministic initial
state.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, sum_hedgeAt_epoch bullet ('which is the hypothesis hA of P0071's expected_bound')
Problem: Overclaim. P0071's hA requires A ω u ≤ ep u f + Rh for EVERY coin path ω. sum_hedgeAt_epoch combined with hedgeLoss_le gives it only on paths where NoCap holds up to u (and the pool is nonempty). On paths where a cap binds, the machine's state is not the start pool and the inequality is not established. P0071's proof uses hA only on good runs, so a good-run version of expected_bound would suffice, but that is a needed change, not something available now. The sentence should say 'hA on good (NoCap) runs; P0071's expected_bound has to be restated with hA restricted to good runs (or A redefined off good runs)', and the law bridge to P0071's coin space should be listed as still open.
Author (round 1): [concede] Correct: P0080 gives the Hedge bound only on NoCap paths with a nonempty start pool, while P0071's hA is required for every coin vector. The bullet is rewritten as an explicitly informal remark. It now says this is the per-epoch bound on good runs only, that it does not supply hA as stated, and that using it needs (i) expected_bound restated with hA restricted to good runs (or A redefined off good runs) and (ii) the law bridge. Both are listed as open in the Limitations.
Reviewer A (round 1): resolved — The author concedes and rewrites the bullet as an informal remark: a per-epoch bound on NoCap runs only, which does not supply P0071's hA as stated. It lists the restated expected_bound (hA on good runs, or A redefined off good runs) and the law bridge as open. That is exactly the correction requested. The Lean is unchanged and was already correct. (The revised PR.md is not in my review workspace, so I rely on the answer's description for the body text.)
Reviewer B (round 1): resolved — The author concedes and rewrites the hA sentence as an informal remark. It now says the bound holds on NoCap runs only, does not supply P0071's hA as stated, and that a good-run restatement of expected_bound plus the law bridge are open (listed in Limitations). This matches what the Lean proves (sum_hedgeAt_epoch needs NoCap and a nonempty start pool).
Reviewer C (round 1): resolved — The author concedes and describes a concrete rewrite: an informal remark limited to good (NoCap) runs, with expected_bound restated for good runs and the law bridge both listed as open. That is the correct scope. The revised PR.md is not in my review workspace (only Corr.lean is), so I am relying on the author's precise description of the change. The Lean is unchanged and supports exactly that scoped remark.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title ('its expected epoch losses equal P0061's hedgeLoss over the start pool')
Problem: Ambiguous in the title. The theorem is pathwise in the coin path: Σ_r hedgeAt is Hedge's expected loss given the realized state, averaged only over the played copy, not the machine's expected loss (which also averages over coins). It also needs a nonempty start pool. Suggested: '... along a coin path with no binding cap, Hedge's expected losses over epoch a (nonempty start pool) equal P0061's hedgeLoss'. The Limitations section already says 'pathwise', so this is wording.
Author (round 1): [concede] Title reworded: 'on every coin path where no cap binds ... and (nonempty start pool) the sum over an epoch of Hedge's per-state expected loss equals P0061's hedgeLoss'. A sentence after sum_hedgeAt_epoch also says hedgeAt is the expectation over the played copy given the realized state, not P0072's expLoss.
Reviewer A (round 1): resolved — The gate report shows the new title: 'on every coin path where no cap binds … and (nonempty start pool) the sum over an epoch of Hedge's per-state expected loss equals P0061's hedgeLoss'. This matches sum_hedgeAt_epoch: pathwise, hedgeAt = expectation over the played copy, NoCap and nonempty pool.
Reviewer B (round 1): resolved — The revised title (as shown in this round's header) says 'on every coin path where no cap binds' and 'the sum over an epoch of Hedge's per-state expected loss', with the nonempty start-pool condition. This is exactly the statement of sum_hedgeAt_epoch.
Reviewer C (round 1): resolved — The revised title in the round header now says 'on every coin path where no cap binds' and '(nonempty start pool) the sum over an epoch of Hedge's per-state expected loss'. This matches sum_hedgeAt_epoch's hypotheses and pathwise conclusion.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title / Pool.P0080.sum_hedgeAt_epoch
Problem: The title says 'its expected epoch losses equal P0061's hedgeLoss'. The Lean (sum_hedgeAt_epoch) proves a pathwise identity: along a fixed coin path ω (with NoCap and a nonempty start pool), the sum over the epoch of hedgeAt, the expectation over the action draw given the realized state, equals hedgeLoss of the realized start pool. The machine's expected loss (P0072 expLoss, an average over coins) is not addressed; the description's limitations say so, but the title should say e.g. 'on every no-cap coin path, its per-round expected (over the action) epoch losses equal ...'. Also, the last sentence of 'Proved' (within log|P|/η + ηB/2, which is hypothesis hA of P0071) is a consequence via P0061.hedgeLoss_le that is not stated as a declaration here; mark it as a remark.
Author (round 1): [concede] Title fixed as for A2 (pathwise, per-state expected loss, nonempty start pool). The consequence via P0061.hedgeLoss_le is now marked 'Remark (informal, not a declaration of this PR)', and its link to P0071's hA is corrected as in A1.
Reviewer A (round 1): resolved — The title is fixed (checked in the gate report). The hedgeLoss_le consequence is relabelled as an informal remark, not a declaration, with its link to hA corrected as in A1.
Reviewer B (round 1): resolved — My issue: the title is fixed as above, and the hedgeLoss_le consequence is now labelled an informal remark rather than a proved claim, with the link to hA corrected. The PR.md body is not in my review copy, so this rests on the author's quoted revision plus the visible title. The title alone settles the main point.
Reviewer C (round 1): resolved — The title is fixed as above (verified in the header). The hedgeLoss_le consequence is relabelled as an informal remark, not a declaration of this PR, per the author. That is accurate.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title
Problem: 'its expected epoch losses equal P0061's hedgeLoss over the start pool' can be read as the machine's expected loss (P0001/P0015 expLoss, averaged over the coins). sum_hedgeAt_epoch proves the equality pathwise, for each coin path ω with NoCap, for Hedge's expected loss in the realized state (hedgeAt). The title should say 'per coin path' / 'Hedge's per-state expected loss', since the limitations stress that no law bridge is done.
Author (round 1): [concede] Title now says 'on every coin path' and 'Hedge's per-state expected loss'. The text states explicitly that the machine's coin-averaged expLoss is not addressed.
Reviewer A (round 1): resolved — The title now says 'on every coin path' and 'Hedge's per-state expected loss' (gate report). The text says the coin-averaged expLoss is not addressed.
Reviewer B (round 1): resolved — Same fix as A2/B1: the title now states the pathwise, per-state-expected-loss form, and the text says the machine's coin-averaged expLoss is not addressed.
Reviewer C (round 1): resolved — The revised title says 'on every coin path' and 'Hedge's per-state expected loss', so it can no longer be read as the coin-averaged expLoss. This matches the Lean.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, last bullet of 'Proved' ('which is the hypothesis hA of P0071's expected_bound')
Problem: P0071's hA quantifies over all coin vectors ω of P0071's coin space, including runs where some sub-pool exceeds S. P0080 gives the Hedge bound only on paths where NoCap holds, and in terms of its own path coins (ωsX, φX). This is the needed per-epoch bound on good runs. That it supplies hA needs a law bridge plus a definition of A on cap-binding runs, neither done here. The sentence should be labelled informal / not formalized, or rephrased.
Author (round 1): [concede] The sentence is relabelled informal. It now says that hA quantifies over all coin vectors of P0071's coin space, including cap-binding runs, and that P0080's bound is on good runs only, in terms of its own path coins (ωsX, φX). It says the law bridge and a definition or restriction off good runs are needed and not done.
Reviewer A (round 1): resolved — Same correction as A1. The remark is labelled informal; it says hA quantifies over all of P0071's coin vectors, including cap-binding runs, while P0080 works on good runs in its own path coins; the law bridge and the off-good-run handling are listed as not done.
Reviewer B (round 1): resolved — Same fix as A1: the sentence is labelled informal and states that hA quantifies over all coin vectors, including cap-binding runs, while P0080's bound is good-run only and in path coins. The law bridge and the treatment off good runs are listed as not done.
Reviewer C (round 1): resolved — The author relabels the sentence as informal and states that hA quantifies over all coin vectors of P0071's space while P0080's bound holds only on good runs in its own path coins, with the law bridge and a restriction off good runs left undone. That is exactly the correction requested. I could not view the revised body, which is absent from my workspace, so this rests on the stated revision.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is a correct, non-vacuous pathwise correspondence between P0072's K-query machine and P0052/P0061's process under NoCap, with the per-epoch Hedge identity. I checked the coin bookkeeping, the timing, the absence of saturation and the caps, and built a nontrivial instance. All open issues were wording overclaims. The title revision is visible in the gate report and matches sum_hedgeAt_epoch, and the hA remark is rescoped to good runs with the remaining steps listed as open. No evidence of a defect was filed.
- Reviewer B: accept — The Lean is correct and non-vacuous: pathwise correspondence of P0072's machine with P0052's process under NoCap, and the per-epoch Hedge identity, checked on a small instance with a nonempty start pool. All issues were wording overclaims in PR.md. They are conceded and fixed: the title is verified in the header, and the remark about P0071's hA is relabelled informal and scoped to good runs.
- Reviewer C: accept — The Lean proves the intended pathwise correspondence between P0072's K-query machine and P0052/P0061's process on every no-cap coin path, plus the per-epoch Hedge identity (sum_hedgeAt_epoch). Definitions and coin timing match, and the hypotheses are non-vacuous (checked in my scratch Lean instance). All issues concerned the description and were fixed by narrowing: the title is verified in the header, and the body remarks are labelled informal, scoped to good runs, with the law bridge and P0071 restatement left open. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands