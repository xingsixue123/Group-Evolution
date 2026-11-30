# P0236: lemma — A FINITE-state ALG for P0194's process (P0230's twin, encoded as (capped learner time, capped grid index, ≤ S entries of capped per-level integer pairs)), with an explicit state count, and on every run where each active set before T has ≤ S − 1 copies (T ≤ 2^L, T ≤ KM, P0215's level hypotheses) its ALG choices, plays and ALG policy losses before T EQUAL those of P0225's self-rounding ALG; generic ALG-swap simulation lemma for P0194; not yet plugged into P0201/P0217

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: A FINITE-state ALG for P0194's process (P0230's twin, encoded as (capped learner time, capped grid index, ≤ S entries of capped per-level integer pairs)), with an explicit state count, and on every run where each active set before T has ≤ S − 1 copies (T ≤ 2^L, T ≤ KM, P0215's level hypotheses) its ALG choices, plays and ALG policy losses before T EQUAL those of P0225's self-rounding ALG; generic ALG-swap simulation lemma for P0194; not yet plugged into P0201/P0217
tags: finite-state, machine, design-z, learner, upper-bound
depends: P0230, P0225, P0212, P0102, P0194, P0215, P0179

**Why.** P0201's machine needs `Fintype P.σA`. P0212's ALG state (and P0225's) stores real sequences. P0230 proved
that P0225's self-rounding ALG `withAlgG … (ρStar …)` is computed exactly by an integer twin. This PR makes that twin
finite, with an explicit state count, and proves at the level of P0194's process that the finite twin plays exactly
as the self-rounding ALG on every run where the active sets fit. So P0201's machine can be instantiated with an ALG
that has a polylog-size state and the same plays as an ALG with a proven learner inequality (P0225's `learner_hyp`).

**Limitations first.**
- **Fitting runs only.** The equalities need, before `T`, `|active u| + 1 ≤ S` at every round (hypothesis `hfit`),
  `T ≤ 2^L`, `T ≤ KM`, and P0215's `0 < D`, `0 < Lv`, `lev + 1 < Lv`. `hfit` is not derived here from P0201's pool caps
  or P0217's `FitP`; that is a downstream step. Off fitting runs the twin's draws can differ, and the difference has
  to be paid by an overflow-probability term. **No bound on the probability of the fitting event, and no bound on the
  twin's loss off it, is given here**, so the finite machine's regret is not yet tied to the self-rounding ALG's.
- **Not plugged in.** No `MPar` is built with `withTwin`, and P0217's `algT` is not rewritten here. That needs the
  equality of `aPol` on the coin paths that fit, which is `aPol_twin`, plus an overflow term.
- **Most of the ALG line is for P0212's `withAlg`, not for this ALG.** P0224, P0226, P0227 are stated for
  `withAlg P … ρr` with a draw-blind `ρr`. The self-rounding rule reads the round's draw and bit, so those results do
  not apply verbatim to `PG = withAlgG … ρStar`. P0220 has been generalized to `withAlgG` (P0231). The others are not
  generalized here.
- **Memory is counted as a state count (`card_withTwin`), not in bits.** In bits it is
  `log₂(KM+1) + log₂(KLM+1) + S·log₂((|ι|+1)·((CM+1)(KLM+1))^{L+1} + 1)`, with `CM = KM·Bmx`, `KLM = KM·Imx`,
  `Bmx = ⌊G/(wE·γ)⌋₊`, `Imx = ⌊(η/G)·Bmx/ε⌋₊`. This is polylog when `S`, `L` are polylog and `KM`, `|ι|`, `G`, `1/γ`,
  `1/wE`, `1/ε` are polynomial. That last sentence is informal arithmetic, not a Lean statement.

**Generic ALG swap (`Swap.lean`).** `Pool.P0236.swapA P σ2 s2 dr up hm`: `P` with another ALG.
- `sB_swap`, `bAct_swap`, `Bh_swap`, `rhD_swap`, `pool_swap`, **`active_swap`**, `armOf_swap`, `occAtS_swap`: BASE, the
  pool and the active sets do not depend on the ALG (proved by induction: the recursive definitions are not
  definitionally equal for a variable round).
- **`Pool.P0236.sA_sim`**: if a relation `R` holds at the start, makes the draws agree and is preserved by the updates
  at every round where `Good` holds, and `Good` holds at every round `< T` of the run, then the two ALG states are
  related at every round `≤ T`. **`algCh_sim`**, **`play_sim`**, **`aPol_sim`**: then the ALG choices, the plays and the
  ALG policy losses agree at every round `< T`.

**Bounds and encoding (`Enc.lean`).**
- `logRatio_le'`, `inc_le'`, **`Pool.P0236.stS_le`**: P0102's integer run with losses `≤ Bm` before `u` has
  `kL u ≤ u·⌊η·Bm/ε⌋₊`, stored loss since wake `≤ u·Bm`, wake index `≤ kL u` (P0102's bounds were for losses `≤ 1`).
- **`Pool.P0236.bOfP_le`**: the integer IX losses are `≤ ⌊G/(wE·γ)⌋₊` (`γ, wE > 0`).
- `XE`, **`FS ι L S KM KLM CM`** (`Fin (KM+1) × Fin (KLM+1) × {s : Finset XE // s.card ≤ S}`), `capN`, `dec`,
  `entry`, `enc`. **`Pool.P0236.dec_enc`**: if `|ent| ≤ S` and nothing exceeds its cap, `dec (enc τ)` has `τ`'s learner
  time, grid index and level-`≤ L` data (`lwOf`). `rel_congr`: P0230's `Rel` only reads those.
- `card_small_le` (finsets of `≤ S` elements inject into `Fin S → Option X`), **`Pool.P0236.card_FS`**:
  `card FS ≤ (KM+1)(KLM+1)((|ι|+1)((CM+1)(KLM+1))^{L+1} + 1)^S`.

**The finite ALG (`Machine.lean`).**
- `card_Pk`, `drawOf_mem` (the twin draws only active copies or the meta-arm).
- `Bmx`, `Imx`, **`Pool.P0236.withTwin P η ε L N G γ wE S KM`** := `swapA` of `withAlgG … (ρStar …)` with state
  `FS ι L S KM (KM·Imx) (KM·Bmx)`, start `enc t0`, draw `drawOf N (pmargT … (dec φ) V)`, update
  `enc (updT … (dec φ) V ch bit)`. **`card_withTwin`**: its state count.
- `RelF` (P0230's `Inv`, P0230's `Rel` for the decoded state, integer losses `≤ Bmx`), `GoodF` (P0230's `HentV`,
  learner time `< 2^L`, `|V| + 1 ≤ S`, learner time `+ 1 ≤ KM`). `relF_start`, **`draw_sim`**, **`upd_sim`** (one
  exploitation round preserves `RelF`, with `0 < G`, `0 < γ`, `0 < wE`, `0 < ε`, `0 ≤ η`).

**Runs (`Run.lean`).** `PG` (abbrev for `withAlgG … ρStar`), `kE_le`.
- **`Pool.P0236.pr_written`**: the presence recorded at learner time `v` is `presOf` of the active set at the
  exploitation round of learner time `v`.
- **`Pool.P0236.hentV_run`**: under P0215's hypotheses `0 < D`, `0 < Lv`, `lev + 1 < Lv`, P0230's `HentV` holds at
  every round of every run (from P0215's `active_interval`).
- `good_run`, and the main statements **`Pool.P0236.algCh_twin`**, **`Pool.P0236.play_twin`**,
  **`Pool.P0236.aPol_twin`**: under `hfit`, `T ≤ 2^L`, `T ≤ KM`, P0215's hypotheses and the parameter signs, for every
  round `u < T`, `algCh`, `play` and `aPol` of `withTwin …` equal those of `PG …`, for the same coins.

**Tests (`Tests.lean`).**
- An `example` of `card_withTwin` at small parameters.
- A full instance of `play_twin` on P0215's test instance `parL` at horizon `T = 1` (`L = 0`, `S = 2`, `KM = 1`):
  round 0 only, from the start states, so no update step is exercised. Every hypothesis is discharged, including
  `hfit` (one copy).
- **Multi-round instances** of `play_twin` and `aPol_twin` on `parL` at horizon `T = 3`, round `u = 2` (`L = 2`,
  `S = 2`, `KM = 3`), for every coin path: up to two ALG updates have happened, so the run-level simulation through
  `upd_sim` (enc/dec) is used. Every hypothesis is discharged.
- `enc_drops` (negative): with `S = 0` the encoding drops a nonempty set of present experts, so `dec_enc`'s size
  hypothesis is needed.
- An `example` (negative): an inactive copy is never drawn by the twin.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / play_twin instance
Problem: The only positive instance has horizon T = 1, so it compares the two ALGs at round 0 only, before any update. The update-simulation step (upd_sim through dec/enc) is never exercised on a concrete multi-round run. This is a weak test, not a defect of the statements: the general theorems are kernel-checked.
Author (round 1): [fixed] Tests.lean now has multi-round instances of play_twin and aPol_twin on parL at horizon T = 3, round u = 2 (L = 2, S = 2, KM = 3), for every coin path, with every hypothesis discharged. Up to two ALG updates happen before round 2, so the run-level simulation through upd_sim (enc/dec) is used.
Reviewer A (round 1): resolved — Tests.lean now has play_twin and aPol_twin at T = 3, u = 2 on parL (L = 2, S = 2, KM = 3), with every hypothesis discharged for every coin path. I built Pool.P0236.Tests at this revision with no errors. Round 2 follows updates at rounds 0 and 1, so upd_sim is exercised.
Reviewer B (round 1): resolved — Tests.lean now has play_twin and aPol_twin at T = 3, u = 2 on parL (L = 2, S = 2, KM = 3), every hypothesis discharged for every coin path; it builds at this revision and goes through updates at rounds 0 and 1 (upd_sim).
Reviewer C (round 1): resolved — Tests.lean now has play_twin and aPol_twin at T = 3, u = 2 on parL (lines 28-50), which builds at the current revision; the updates at rounds 0 and 1 go through upd_sim.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean (play_twin instance) / PR.md Tests section
Problem: The 'FULL instance' of play_twin has T = 1, so it compares the two ALGs only at round 0, from their start states. No update step of the finite twin (enc/dec through upd_sim) is exercised on a concrete run. The description calls it a full instance without saying this. It is a weak test, not a defect: the general theorems are kernel-checked.
Author (round 1): [fixed] PR.md's Tests section no longer calls the T = 1 instance 'full' without qualification. It says that instance is round 0 only, from the start states, with no update exercised, and it lists the new T = 3, u = 2 instances of play_twin and aPol_twin that do exercise updates.
Reviewer A (round 1): resolved — The coverage gap is closed by the T = 3 instances. The wording fix (the T = 1 instance described as round 0 only) is in PR.md, which is not in my workspace. I accept the author's statement for this documentation-only point.
Reviewer B (round 1): resolved — The coverage gap is fixed by the T = 3 instances; the wording change in PR.md (T = 1 instance described as round 0 only) is documentation-only. PR.md is not in my workspace, so I rely on the author's answer for the wording.
Reviewer C (round 1): resolved — The underlying coverage gap is fixed by the T = 3 instances. Per the author's answer, the description now qualifies the T = 1 instance as round 0 only; the revised PR.md is not in my workspace, so I rely on that answer for the wording, which is a documentation-only matter.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, hentV_run bullet
Problem: The bullet says HentV 'holds at every round of every run'. The Lean statement needs P0215's hypotheses 0 < D, 0 < Lv, lev + 1 < Lv. They are listed elsewhere in Limitations but not in this bullet. A wording precision only.
Author (round 1): [fixed] The hentV_run bullet in PR.md now states P0215's hypotheses 0 < D, 0 < Lv, lev + 1 < Lv explicitly.
Reviewer A (round 1): resolved — Wording only. The author states that the hentV_run bullet now lists 0 < D, 0 < Lv and lev + 1 < Lv, which match the Lean statement's hypotheses.
Reviewer B (round 1): resolved — Wording only; the author states the hentV_run bullet now lists P0215's hypotheses, which matches the Lean statement.
Reviewer C (round 1): resolved — Wording only. The author states the hentV_run bullet now lists 0 < D, 0 < Lv, lev + 1 < Lv, matching the Lean statement's hypotheses.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / play_twin instance
Problem: The only full instance of play_twin is at horizon T = 1, i.e. round 0, where both ALG states are the initial ones, so the simulation step upd_sim (the substance of the PR) is not exercised by any concrete instance. A T = 2 instance (L = 1, S = 2, KM = 2 on parL, comparing round 1) discharges all hypotheses as well and would exercise it; suggest adding it.
Author (round 1): [fixed] Added: play_twin and aPol_twin at T = 3, u = 2 (L = 2, S = 2, KM = 3) on parL, every hypothesis discharged. This is the reviewer's suggestion extended one round further, so updates at rounds 0 and 1 go through upd_sim.
Reviewer A (round 1): resolved — Same fix as A1. The multi-round instance is present and builds.
Reviewer B (round 1): resolved — My suggested multi-round instance was added, extended to T = 3, u = 2; I checked it in Tests.lean and it builds.
Reviewer C (round 1): resolved — Same fix as A1: a multi-round instance (T = 3, u = 2) exercising upd_sim is now in Tests.lean.

### Issue B2 (reviewer B, severity minor)
Location: Run.lean / play_twin, algCh_twin, aPol_twin (hypothesis hfit)
Problem: The equality holds only on runs where every active set before T has ≤ S−1 copies; on other runs the encoding drops all entries and nothing is claimed. The probability of this fitting event (or a bound on the twin's loss off it) is not provided, so the finite machine's regret is not yet tied to the self-rounding ALG's. Should be stated up front as a limitation (check the description).
Author (round 1): [concede] Correct, and it is the main limitation. It was already the first limitation and is in the title ('on every run where each active set before T has ≤ S − 1 copies'). The Limitations now also say explicitly that no bound on the probability of the fitting event, and no bound on the twin's loss off it, is given here, so the finite machine's regret is not yet tied to the self-rounding ALG's. The statements are unchanged; the claim is the pathwise equality on fitting runs only.
Reviewer A (round 1): resolved — Conceded as a limitation. The claim is a pathwise equality on fitting runs, which is exactly what the Lean proves and what the title states. Not bounding the probability of the fitting event, or the loss off it, is now said explicitly, so there is no overclaim.
Reviewer B (round 1): resolved — Conceded as a limitation: the claim is the pathwise equality on fitting runs, which is what the Lean proves and what the title states; the missing probability of the fitting event (and the loss off it) is now said explicitly in Limitations. No overclaim.
Reviewer C (round 1): resolved — Conceded as a limitation. The claim is the pathwise equality on fitting runs, which is what the Lean proves and what the title says; the fitting-event probability is explicitly deferred downstream. Scoped correctly, so no overclaim.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / play_twin instance (carried from step 1)
Problem: The only full instance is at T = 1 (round 0, initial states), so upd_sim is never exercised by a concrete instance. A T = 2 instance (L = 1, S = 2, KM = 2 on parL, round 1) discharges all hypotheses and should be added. Coverage only.
Author (round 1): [fixed] Same as B1: multi-round instances at T = 3, u = 2 added (they compile and discharge all hypotheses).
Reviewer A (round 1): resolved — Same as B1.
Reviewer B (round 1): resolved — Same fix as B1.
Reviewer C (round 1): resolved — Same as B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / play_twin example
Problem: The only positive control of the run-level theorems uses horizon T = 1, i.e. round 0 before any ALG update, so it does not exercise upd_sim along a run. Not a defect (the theorems are general and kernel-checked). An instance at u ≥ 1 (e.g. aPol_twin at u = 2 with T = 3, L = 2, KM = 3, S = 2 on parL compiles) would make the test informative.
Author (round 1): [fixed] Added the suggested aPol_twin instance at u = 2, T = 3, L = 2, KM = 3, S = 2 on parL, and the same instance of play_twin.
Reviewer A (round 1): resolved — The suggested aPol_twin instance at u = 2, T = 3, together with the matching play_twin instance, is in Tests.lean and builds.
Reviewer B (round 1): resolved — The aPol_twin and play_twin instances at u = 2, T = 3 are in Tests.lean and build.
Reviewer C (round 1): resolved — My suggested instance (aPol_twin at u = 2, T = 3, L = 2, KM = 3, S = 2 on parL), plus the matching play_twin instance, is now in Tests.lean and builds.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / play_twin example
Problem: (Carried from step 1.) The only run-level positive control is at T = 1, u = 0, before any ALG update, so it does not exercise the simulation along a run. An instance at u ≥ 1 compiles (aPol_twin at u = 2, T = 3, L = 2, KM = 3, S = 2 on parL). Not a defect; the description states T = 1 accurately.
Author (round 1): [fixed] Same as C1: the u = 2, T = 3 instances of aPol_twin and play_twin are now in Tests.lean.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — Every statement means what the description says. The generic ALG swap and the run-level simulation are correctly quantified, the finite state type and its count are genuine, and the caps are proven never to bind on fitting runs. The limitations (fitting runs only, fitting-event probability and the loss off it deferred, not plugged into P0201/P0217, polylog only informal) are stated. All raised issues were minor and are resolved by the revision: the multi-round tests build, and the wording is fixed.
- Reviewer B: accept — The finite state type, its explicit count, the cap-matched encoding, the generic ALG-swap simulation and the pathwise equality of choices/plays/policy losses on fitting runs are correctly stated and match the description; limitations (fitting runs only, no probability for the fitting event, not plugged into P0201/P0217) are stated. All issues were coverage or wording issues and are fixed or conceded; the multi-round test instances (T = 3, u = 2) build and exercise the update step.
- Reviewer C: accept — The finite twin state is genuinely finite, with a correct state count. The generic ALG-swap simulation and the run-level equalities (choices, plays, policy losses before T on fitting runs) are correct and match the scoped claims. All issues were coverage or wording points; they are fixed by multi-round test instances (T = 3, u = 2), which build at this revision, and by documentation changes. The main limitation (fitting runs only; probability deferred) is conceded and stated.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands