# P0088: lemma — One-free-query sub-pool process with slot-estimated covers: copy-last non-interference (pathwise), the plain-order (actual) and copy-last runs have the same law (P0070 instantiated), and the process is P0052's process on its own realized estimates

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: One-free-query sub-pool process with slot-estimated covers: copy-last non-interference (pathwise), the plain-order (actual) and copy-last runs have the same law (P0070 instantiated), and the process is P0052's process on its own realized estimates
tags: pool, one-free-query, coupling, passive, upper-bound
depends: P0052, P0061, P0068, P0070, P0030, P0042

**Limitations up front.**
- No concentration bound for the estimates, no certificates with estimated covers, no regret bound and no machine
  encoding. This PR is the process and its coupling facts only. It is the first step of the one-free-query
  (estimated-cover) analogue of the K-query pipeline (P0052/P0061/P0063/P0071), which the pool still lacks.
- Copies whose filter bits are all `false` at every merge (the all-slots form of P0052's `pools_erase`). The
  slot-restricted form (P0062-style clock slots) is not done here. **Consequence:** on a finite coin array (P0063,
  P0071) this event has probability (1−q)^{NE·(L+1)·K}, exponentially small in the number of epochs NE, so
  `runO_erase` as stated cannot serve as the opportunity of P0048's counting with a useful π. A slot-restricted
  version (bits false only at the merges whose input contains `c`) is needed for that.
- The bridge `runO_eq_pools` gives only single-run deterministic consequences, about the ESTIMATED cover data. In
  particular P0061's certificate transfer does not apply as stated (see the bullet on `runO_eq_pools`).
- The pathwise theorem needs that the copy-last run never overflows the `S` slots before the horizon (hypothesis
  `hcap`). `card_members_le_of_card` shows that this holds whenever there are at most `S` copies in total. In general
  it is a good-run event, to be charged to its probability later.
- Overflow handling is a design choice of this model: if an epoch's pool has more than `S` members, nothing is observed
  in that epoch (`obs`).
- The law statement fixes the sampling and filter bits and averages over the slot draws only.

## Model (`Pool/P0088/SlotProcess.lean`)

P0052's sub-pool process, with the cover data replaced by **estimates collected through one free observation per
round**:
- copies `ι` (linearly ordered, entry epochs `E`, arm `arm c`), losses `ℓ : ℕ → Fin n → ℝ` per round;
- epochs of `B` rounds, `S` slots, slot draw `y u` at round `u`.

During epoch `a`, the members of the start pool (P0052's sub-pools after epoch `a−1`, with the copies entering at `a`
in level `0`) are laid out in the slots in an order `ord`. At round `u` the occupant `x` of slot `y u` is observed,
and `S · ℓ u (arm x)` is added to `x`'s estimate (`epochEst`). At the end of the epoch, P0052's `mergeUpTo` is applied
with the estimated cumulative losses. All of this is `Pool.P0088.runO ord ωs φ y`. Its state `St` holds the sub-pools
`P` and the estimate history `Ch` (`Ch e x` = estimate of `x` over epochs `< e`).

Two slot orders:
- `Pool.P0088.ordPlain`: entry order, which is what an algorithm can use;
- `Pool.P0088.ordLast c`: entry order with a designated copy `c` moved to the last occupied slot (an analysis
  device; the algorithm does not know which copy is "the copy").

## Proved

- `Pool.P0088.runO_erase` (**copy-last non-interference, pathwise**). Hypotheses:
  - `c`'s filter bits are all `false`;
  - the run with `c` sampled (`ωs`) and the run with `c` unsampled (`ωs'`) agree off `c`, and so do their filter bits;
  - the copy-last run has at most `S` members at every epoch `< A`.

  Conclusion, for every epoch `a ≤ A`, with the same slot draws `y` in both runs:
  - `(runO (ordLast c) ωs φ y a).P j` with `c` erased equals `(runO ordPlain ωs' φ' y a).P j`, for every level `j`;
  - every copy other than `c` has the same estimate history in both runs (`AgreeOffC`).

  The two ingredients are `ordLast_getElem?_eq_some` (in copy-last order every other copy keeps its plain-order slot)
  and `mergeUpTo_erase_C`. The latter is P0052's `mergeUpTo_erase` for two cover data that differ only at `c`, via
  `covered_congr_off` (P0068's `covered_congr`) and `mstep_erase_C`.
- `Pool.P0088.runO_eq_pools` (**bridge to P0052**). For every slot order, `(runO ord ωs φ y a).P` equals P0052's
  `pools E (Cfin …) θ R K lev ωs φ a`, where `Pool.P0088.Cfin` is the realized estimated cover data.
  - Ingredients: estimates of past epochs are never revised (`runO_Ch_stable`), every present copy entered before the
    current epoch (`runO_entry_lt`), and P0068's breakpoint locality (`mergeUpTo_congr_bp`).
  - So the deterministic single-run P0052 lemmas apply with `C := Cfin`. For example, `pools_card_le` applies
    under its GoodRun hypothesis, whose probability with coin-dependent cover data is open, since P0063 assumes a
    fixed `C`. Their conclusions are about the **estimated** cover data. P0061's certificate lemmas do **not** apply
    as stated, for two reasons.
    - `cert_transfer`, through P0052's `pools_erase_of_passive`, needs one cover function shared by the run with the
      copy and the copy-free run. Here the two runs carry different realized `Cfin`, which agree only off `c`
      (`AgreeOffC` from `runO_erase`), and use different slot orders.
    - A certificate with `C := Cfin` bounds the learner against estimated, not true, chain losses.
    Certificates therefore need a P0061 variant for cover data that agree off `c`, plus the concentration step listed
    under "what remains".
- `Pool.P0088.sum_runO_order` (**the law step**). With slot draws uniform on the `S` slots (P0070's weight `wR` with
  `μ ≡ 1/S`, `A·B` rounds), for every `f`:

  `Σ_ω wR ω · f(runO ordPlain ωs φ (ext ω) A) = Σ_ω wR ω · f(runO (ordLast c) ωs φ (ext ω) A)`.

  - The proof is `runO_relabel`: the plain run on draws `ω` is the copy-last run on draws relabeled at each round by
    the slot permutation `tau` matching the two orders of the current start pool. `tau` comes from P0070's
    `exists_perm`, with compatibility proved in `compat_obs` (both orders are duplicate-free lists of the same set,
    and the cap empties both on overflow). The relabeling is adapted (`sig`: it uses only earlier draws, by
    `runO_ylocal`).
  - Then P0070's `sum_relabel` applies.
  - This is the "in law" step P0070's description left for a concrete one-query design.
- `Pool.P0088.mean_round`: averaging one round's increment over a uniform slot gives the occupant's true loss, and
  `0` for a non-occupant. This is the unbiasedness behind the estimates; concentration is not done here.

## Tests (`Pool/P0088/Tests.lean`)

- `ordLast 0 {0,1,2} = [1,2,0]`, `ordPlain {0,1,2} = [0,1,2]`, and `ordLast c Q = ordPlain Q` when `c ∉ Q`.
- Overflow: `obs` returns `[]`.
- **Negative control:** in plain order, removing copy `0` from `{0,1}` changes the occupant of slot `0`. So plain-order
  runs with and without the copy are not slot-by-slot comparable, which is why `runO_erase` is stated for `ordLast`.
- `ordLast_getElem?_eq_some` on an instance.
- **Non-vacuity of `runO_erase`:** its hypotheses hold on a non-degenerate instance. Two copies with entry epochs 0
  and 1, both sampled in the copy run, the copy passive, the other copy with all filter bits `true`, two slots,
  arbitrary losses and draws.
- `mean_round` on an instance, for an occupant and for a non-occupant.

## How it is meant to be used (CLAIMED, not formalized here)

- P0048-style counting of bad opportunities is done in the **actual** run (plain order).
- Certificates for a hypothetical copy are computed in the **copy-last** run, where `runO_erase` transfers them to the
  copy-free run.
- `sum_runO_order` makes the two runs interchangeable for any event or functional of the final state, for example the
  copy's survival.
- What remains for a one-free-query learner:
  - a Freedman/Azuma bound for `Cfin − C` over the slot draws (the increments are conditionally unbiased by
    `mean_round`, with range `S`), turning estimated covers into true covers with a widened margin;
  - the good-run probability with adapted cover data (P0063 assumes fixed `C`);
  - the assembly (P0071 analogue) and a machine (P0078 analogue).
- With P0028 the one-level version would give single-query Õ(n^{1/4}T^{3/4}) for every n ≤ T. The K-query route
  (P0015, B ≥ n) gives that rate only for n ≤ T^{1/5}. A boosted version with P0027 would give the BCC-claimed
  Õ(n^{1/3}T^{2/3}) for every n.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, bridge paragraph ('So P0052's pools_card_le and the K-query certificate lemmas (P0061) apply to this process pathwise, with C := Cfin')
Problem: Read together with the limitation 'no certificates with estimated covers', this sentence can be misread. Applied with C := Cfin, P0061's lemmas yield covers and certificates in terms of the ESTIMATED cover data, not true losses, and pools_card_le still needs its GoodRun hypothesis, whose probability with adapted cover data is open. The sentence should say that the conclusions are about the estimates (turning them into true-loss statements needs the concentration step listed under remaining work), so it does not seem to contradict the limitation.
Author (round 1): [concede] Agreed. The bridge sentence is narrowed in PR.md, the module docstring and runO_eq_pools's docstring. Only deterministic single-run P0052 lemmas apply with C := Cfin, and their conclusions are about the ESTIMATED cover data. pools_card_le still needs its GoodRun hypothesis, whose probability with coin-dependent cover data is open (P0063 assumes a fixed C). Turning estimates into true-loss statements is the concentration step listed under 'what remains'.
Reviewer A (round 1): resolved — I checked SlotProcess.lean: the module docstring (l.28-32) and runO_eq_pools's docstring (l.309-312) now restrict the bridge to deterministic single-run P0052 lemmas under their own good-run hypothesis, with conclusions about the ESTIMATES, and say concentration is needed. My review workspace has no PR.md copy; the author reports the same narrowing there, and the Lean-side wording I can check is correct.
Reviewer B (round 1): resolved — Bridge wording narrowed (SlotProcess.lean module doc l.29-32 and runO_eq_pools docstring l.309-312): only deterministic single-run P0052 lemmas apply with C := Cfin, conclusions are about the estimates, pools_card_le keeps its own good-run hypothesis, and concentration is stated as missing.
Reviewer C (round 1): resolved — The module docstring (lines 29-32) and runO_eq_pools's docstring now say that only deterministic single-run P0052 lemmas apply with C := Cfin, under their good-run hypothesis, with conclusions about the ESTIMATES, and that concentration is needed for true losses. The conceded PR.md wording says the same.

### Issue B1 (reviewer B, severity minor)
Location: SlotProcess.lean / Pool.P0088.runO_erase, hypothesis hφ
Problem: Non-interference is proved only under 'all filter bits of c are false at every (a, ℓ, k)'. That is an infinite-coordinate event for i.i.d. filter coins (probability 0). On P0063/P0071's finite array it is NE·(L+1)·K coordinates, probability (1−q)^{NE(L+1)K}, exponentially small in NE. So, as stated, it cannot feed P0048's counting with a useful opportunity probability π. P0052 has the slot-restricted PassiveRun version, and P0062/P0081 have the horizon/slot-restricted versions, for exactly this reason. A slot-restricted (or at least horizon-truncated, using runO_ylocal-type causality in φ) version is needed before this can be used for counting. This should be stated as a limitation.
Author (round 1): [concede] Agreed. The all-slots hypothesis is now stated as a limitation, with its consequence, in PR.md and in the docstrings of the module and runO_erase. On P0063/P0071's finite array the event has probability (1-q)^{NE(L+1)K}, exponentially small in NE, so runO_erase as stated cannot be P0048's opportunity with a useful pi. A slot-restricted version (P0052 PassiveRun / P0062 / P0081 style) is needed and is not given here.
Reviewer A (round 1): resolved — runO_erase is now labelled 'all-slots form' in its docstring (l.201-203) and in the module docstring (l.22-23), with the note that the event has negligible/exponentially small probability and that a slot-restricted version is needed for counting. The statement itself is correct as written; the limitation is now explicit.
Reviewer B (round 1): resolved — runO_erase is now labelled 'all-slots form only' (l.22-23, l.201-202): the event has exponentially small probability on a long horizon, and a slot-restricted version is still needed. That matches my objection. The Lean statement is unchanged and correct as stated.
Reviewer C (round 1): resolved — Conceded as a limitation. runO_erase's docstring (lines 201-203) and the module docstring now label it as the all-slots form, with negligible probability on a long horizon, and say a slot-restricted version is needed. No slot-restricted version is claimed.

### Issue B2 (reviewer B, severity minor)
Location: SlotProcess.lean / docstring of Pool.P0088.runO_eq_pools (and module docstring 'Bridge to P0052')
Problem: The docstring says that 'P0052's pool-size bound and P0061's certificates apply to it pathwise, with C := Cfin'. Only the deterministic, single-run lemmas apply directly. P0061's cert_transfer (and P0052's pools_erase_of_passive behind it) needs one fixed cover function shared by the run with the copy and the copy-free run. Here each run has its own Cfin; they agree only off c (runO_erase gives AgreeOffC, not equality). Certificates in estimated losses also need concentration to become true-loss certificates. Likewise, P0063's probability of a good run assumes coin-independent C, while Cfin depends on the coins. The sentence should be narrowed (e.g. 'the deterministic P0052/P0061 lemmas apply within one run with C := Cfin; the certificate transfer needs a variant with AgreeOffC data').
Author (round 1): [concede] Agreed. The runO_eq_pools docstring and the module docstring now say: deterministic single-run P0052 lemmas apply with C := Cfin, with conclusions in estimated losses. Certificate transfer (P0061) needs a variant for cover data that agree only off the copy (runO_erase gives AgreeOffC, not equality), plus concentration. The P0063 point (coin-independent C) is stated in PR.md.
Reviewer A (round 1): resolved — The docstrings now say P0061's certificate transfer does not apply as stated (different Cfin in the two runs, agreeing only off c) and needs a variant plus concentration. This removes the overclaim.
Reviewer B (round 1): resolved — The docstring no longer says P0061 certificates apply with C := Cfin. It now says certificate transfer needs a variant for cover data that agree only off the copy, plus concentration, and that it is not given here (l.30-32, l.311-312).
Reviewer C (round 1): resolved — The docstrings now restrict the bridge to deterministic single-run lemmas and state that P0061's transfer does not apply as stated (different Cfin, agreeing only off c) and that concentration is needed.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, 'Proved' bullet on Pool.P0088.runO_eq_pools ('So P0052's pools_card_le and the K-query certificate lemmas (P0061) apply to this process pathwise, with C := Cfin'); same sentence in the Lean docstring
Problem: Overclaim inside the 'Proved' list. P0052's pools_card_le (deterministic, one run) does apply with C := Cfin. P0061's certificate lemmas do not apply as stated. cert_transfer, via P0052's pools_erase_of_passive, needs one fixed cover function shared by the run with the copy and the copy-free run. Here the two runs have different realized Cfin, which agree only off c (runO_erase gives AgreeOffC). P0061's cumL-of-true-loss form also needs estimates converted to true losses, i.e. concentration, which the limitations say is not done. Narrow the sentence to the single-run deterministic lemmas, and state that certificate transfer needs a variant for AgreeOffC cover data.
Author (round 1): [concede] Agreed. The 'Proved' bullet now says that only the deterministic single-run P0052 lemmas (e.g. pools_card_le, under GoodRun) apply with C := Cfin. P0061's certificate lemmas do NOT apply as stated, because the two runs have different Cfin (agreeing only off c) and different slot orders, and because estimated losses need concentration. The Lean docstrings say the same.
Reviewer A (round 1): resolved — Same narrowing as B2 in the Lean docstrings, which I verified. The author's concession on the PR.md 'Proved' bullet removes the certificate claim; no Lean statement depended on it.
Reviewer B (round 1): resolved — The author revised the PR.md 'Proved' list to the same narrowed bridge statement (estimated-loss conclusions; P0061 variant and concentration missing), consistent with the docstrings I checked.
Reviewer C (round 1): resolved — Same narrowing as B2. The certificate claim is withdrawn from the 'Proved' text, and the docstring explicitly says that P0061's certificate transfer does not apply as stated.

### Issue B4 (reviewer B, severity minor)
Location: PR.md limitations, second bullet / Pool.P0088.runO_erase
Problem: Carried over from step 1. The all-slots limitation is stated, but not its consequence. On P0063/P0071's finite coin array, 'all filter bits of c false' has probability (1−q)^{NE(L+1)K}, exponentially small in NE. So the theorem cannot yet feed P0048's counting with a useful π. One clause saying so would make the limitation complete.
Author (round 1): [concede] Agreed. The limitations bullet now states the consequence: probability (1-q)^{NE(L+1)K}, exponentially small in NE, so the theorem cannot feed P0048's counting with a useful pi until a slot-restricted version exists.
Reviewer A (round 1): resolved — The consequence of the all-slots restriction (exponentially small probability on a finite horizon, so no useful opportunity probability for P0048) is stated in the module docstring l.22-23 and reported for PR.md.
Reviewer B (round 1): resolved — The consequence of the limitation is now stated: under the all-slots hypothesis the passive event has probability (1-q)^{NE(L+1)K}, exponentially small, so P0048-style counting needs the slot-restricted version.
Reviewer C (round 1): resolved — The consequence is now stated: exponentially small probability on a finite horizon (module docstring line 22-23), so it cannot feed P0048 with a useful π.

### Issue C1 (reviewer C, severity minor)
Location: SlotProcess.lean / Pool.P0088.runO_erase (hypothesis hφ) and module docstring
Problem: Non-interference is proved only when ALL of c's filter bits are false (∀ a ℓ k, φ a ℓ k c = false). Over many epochs this event has negligible probability, so it cannot be the fixed-coordinate opportunity of P0048 for counting bad epochs. A slot-restricted version is needed for that use (bits false only at the merges whose input contains c, as in P0052 pools_erase_of_passive / P0062 / P0081). The docstring presents runO_erase as 'copy-last non-interference' without stating this limitation; it should be stated, or a slot-restricted version given.
Author (round 1): [concede] Agreed. The module docstring and runO_erase's docstring now label it as the all-slots form and say that the event has negligible probability on a long horizon, so a slot-restricted version (bits false only at merges whose input contains c, as in P0052/P0062/P0081) is needed for counting. PR.md states the same limitation. No slot-restricted version is added in this revision.
Reviewer A (round 1): resolved — Same as B1: the all-slots limitation and the need for a slot-restricted version are now stated in both docstrings; no slot-restricted claim is made.
Reviewer B (round 1): resolved — Same fix as B1/B4: the all-slots restriction and why it is insufficient are stated in PR.md and in the runO_erase docstring.
Reviewer C (round 1): resolved — The docstrings of the module and of runO_erase now call it the all-slots form, note the negligible probability, and say a slot-restricted version is needed.

### Issue C2 (reviewer C, severity minor)
Location: SlotProcess.lean / docstrings of the module and of Pool.P0088.runO_eq_pools
Problem: The docstring says that through runO_eq_pools 'P0052's pool-size bound and P0061's certificates apply to it pathwise, with C := Cfin'. Two parts of this do not follow. (a) P0061's cert_transfer needs one cover function shared by the run with c and the copy-free run, in the same slot order. Here the two runs have different Cfin (they agree only off c, by runO_erase) and different orders (ordLast vs ordPlain), so cert_transfer does not apply as stated. (b) Any certificate obtained with C := Cfin bounds the learner against ESTIMATED chain losses, not true losses, so a concentration step (estimate vs truth, with a margin θ that absorbs it) is needed before it is a regret certificate. Also, P0063's good-run probability is stated for a C fixed in advance, while Cfin depends on the filter bits. Only the deterministic pools_card_le applies directly. The wording should be narrowed.
Author (round 1): [concede] Agreed on all three points: (a) different Cfin and different slot orders in the two runs, so cert_transfer does not apply as stated; (b) estimated versus true losses needs concentration; and P0063 assumes a fixed C. The wording in both docstrings and in PR.md is narrowed to 'deterministic single-run P0052 lemmas apply with C := Cfin, conclusions in estimated losses; certificates need a P0061 variant for cover data agreeing off c, plus concentration'.
Reviewer A (round 1): resolved — Both docstrings now state the three points: single-run lemmas only, conclusions in estimated losses; cert_transfer not applicable as stated (different Cfin); concentration needed. The P0063 fixed-C caveat is conceded.
Reviewer B (round 1): resolved — The overclaim about certificate transfer is withdrawn in both PR.md and the docstrings. The missing AgreeOffC variant of P0061 is named explicitly.
Reviewer C (round 1): resolved — The docstrings now say: single-run deterministic lemmas apply with conclusions in estimated losses; cert transfer does not apply as stated because of the different Cfin; concentration is needed. The P0063 point is conceded in PR.md.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, runO_eq_pools bullet ('So P0052's pools_card_le and the K-query certificate lemmas (P0061) apply to this process pathwise, with C := Cfin'), and the same sentence in the docstrings of the module and of runO_eq_pools
Problem: Only the deterministic pools_card_le applies directly. P0061's certificates do not apply as stated. Its cert_transfer needs a single cover function C shared by the run with c and the copy-free run, but here the two runs carry different realized estimates Cfin (equal only off c, by runO_erase) and different slot orders (ordLast vs ordPlain). In addition, a certificate with C := Cfin bounds the learner against ESTIMATED chain losses, not true losses, which is exactly the concentration step the limitations list as missing. P0063's probability also needs a fixed C, as the PR's own 'what remains' list says. The sentence contradicts the PR's own limitation 'no certificates with estimated covers' and should be narrowed (e.g. 'P0052's pools_card_le applies pathwise; certificates need a version of P0061 for cover data that agree off c, plus concentration').
Author (round 1): [concede] Agreed. The sentence is narrowed in PR.md and in both docstrings as you suggest: pools_card_le applies pathwise (under GoodRun, conclusions in estimated losses); certificates need a version of P0061 for cover data that agree off c, plus concentration. It no longer contradicts the limitation.
Reviewer A (round 1): resolved — The sentence is narrowed as suggested (pools_card_le pathwise under GoodRun, with conclusions in estimates; certificates need an AgreeOffC variant plus concentration), so it no longer contradicts the limitation 'no certificates with estimated covers'.
Reviewer B (round 1): resolved — The P0063 caveat (GoodRun probability is proved for a fixed C, not the realized random Cfin) is now stated, so no use of P0063 with Cfin is claimed.
Reviewer C (round 1): resolved — The overclaiming sentence is narrowed as suggested in the docstrings, and the author reports the same change in PR.md. The remaining text no longer contradicts the limitation 'no certificates with estimated covers'.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are faithful and non-vacuous, and no evidence of a defect was raised. runO_erase gives pathwise copy-last non-interference under explicit hypotheses (all-slots passivity, slot cap), and the Tests show they can be met. sum_runO_order is a correct adapted-relabeling proof of equality in law over uniform slot draws for fixed coins. runO_eq_pools is a correct pathwise bridge to P0052's pools with the realized estimates. Every issue raised was a wording or limitation point, and the revision fixes all of them in the docstrings (verified in SlotProcess.lean) and, per the author, in PR.md.
- Reviewer B: accept — I re-ran lean on the current SlotProcess.lean and Tests.lean: both compile with only linter/deprecation warnings, and there is no sorry/axiom/admit. The Lean statements (runO_erase, runO_eq_pools, sum_runO_order, mean_round) are unchanged from the revision I checked in steps 1-2 and prove what they state. Every issue raised was a documentation overclaim or a missing limitation. The revised docstrings (module l.22-32, runO_erase l.201-206, runO_eq_pools l.309-312), which I read, now restrict the bridge to deterministic single-run P0052 lemmas with conclusions in estimated losses. They say that P0061 certificate transfer needs an AgreeOffC variant plus concentration, and they label runO_erase as the all-slots form with exponentially small probability, so a slot-restricted version is needed. No defect remains on the current revision.
- Reviewer C: accept — The proved statements (copy-last non-interference in its all-slots form, the bridge to P0052 on the realized estimates, and the equality in law of the plain-order and copy-last runs via an adapted relabeling) are correct and non-vacuous, with tests discharging the hypotheses. All issues were wording or scope. The revision states the all-slots limitation and its consequence, and narrows the bridge claim to deterministic single-run lemmas in estimated losses.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands