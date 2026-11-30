# P0074: lemma — Good-interval certificates for the threaded (inheritance) process, for unsampled comparator copies and exact (K-query) covers: an evicted forced copy is chain-covered by actual copies present since their entry, so a learner within α + β·len of every present copy on every interval loses ≤ θ + R·α + β·(e − a) against it (thread analogue of P0061)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Good-interval certificates for the threaded (inheritance) process, for unsampled comparator copies and exact (K-query) covers: an evicted forced copy is chain-covered by actual copies present since their entry, so a learner within α + β·len of every present copy on every interval loses ≤ θ + R·α + β·(e − a) against it (thread analogue of P0061)
tags: boosting, certificate, walk, upper-bound
depends: P0065, P0061, P0030, P0041

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting: the cover data are EXACT cumulative unit losses `cumL cu`, fixed
  in advance. The certificates do not apply to estimated covers (one-free-query or single-query learners).
- No probability, no count of bad epochs, no learner.
- Certificates are proved only for opportunities whose comparator copy is NOT actually sampled (`hc : ωs c = false`).
  For realized opportunities (`ωs c = true`), the forced run equals the actual run only when `c`'s actual filter bits
  are all false. Nothing is proved for them here, so a walk over the actual run must treat them separately.
- It gives a per-good-interval cost `θ + R·α + β·len`, linear in the interval length. This matches the good-interval
  hypothesis `hgood` of P0056 (`Σ r ≤ α'·√len + β'`) only when `β = 0`. Otherwise (fixed-share or sleeping Hedge,
  or the per-unit form `len·Rh`) it needs an assembly that counts walk intervals, which is not yet in the pool.
- Non-vacuity is shown only for the learner hypothesis (`A = 0`). No instance in this PR exhibits an actual eviction
  (`SAlive` at `x` and not `Alive` at `x + 1` for a forced copy, or `evict … = some e`) together with the other
  hypotheses.

**Proved** (`Pool/P0074/Cert.lean`).
- `Pool.P0074.mem_tpools_of_start` and `Pool.P0074.mem_start_of_tpools`.
- **`Pool.P0074.present_back`**: a copy in the start pools of unit `x` was in the start pools of every unit
  `u ∈ [E f, x]` (no re-entry after removal).
- `Pool.P0074.sum_le_pieceSum_interval`: the piecewise form of P0061's `sum_le_pieceSum`. If on every interval
  `[s, s')` inside a chain member's presence the learner is within `α + β(s' − s)` of that member, then on `[a, t)` it
  is within `#pieces·α + β(t − a)` of the chain's `pieceSum`.
- **`Pool.P0074.thread_cert_interval`**. Take a copy `c` that is not actually sampled. In the run where it is forced
  in as a never-filter copy, suppose it is present at unit `x` and absent at boundary `x+1`. Then in the actual run,
  every learner `A` with that interval property against every copy present in the start pools satisfies
  `Σ_{u∈[E c, x+1)} A u ≤ Σ_{u∈[E c, x+1)} cu u c + θ + R·α + β·(x + 1 − E c)`.
  The proof:
  - P0065's `covered_of_removed_mergeUpTo` at the removal merge gives a chain;
  - `forced_erase_start`: its members are actual copies;
  - `present_back`: each member is present from its entry on;
  - then `sum_le_pieceSum_interval` and P0030's cover inequality.
- `Pool.P0074.thread_cert`: the per-unit special case (`A u ≤ cu u f + Rh` on every unit where `f` is present).
  This is the form a per-epoch-restarted Hedge gives.
- `Pool.P0074.evict_spec`: unpacks P0065's `evict … j a = some e`: the forced copy is present at unit `e − 1 ≥ a` and
  absent at `e ≤ T`. It uses `hE`/`hthr` only on the finite range `j ≤ D − 1`, `Bt j ∣ a`, `a < T`, as revised in
  P0065.
- **`Pool.P0074.evict_cert_interval`** and `Pool.P0074.evict_cert`: the certificates at an eviction time of the
  comparator's copy `cstar j a`. For the interval form, the cost on `[a, e)` is `θ + R·α + β·(e − a)`.

**Tests** (`Pool/P0074/Tests.lean`). `learner_hyp_satisfiable`: the learner's interval hypothesis holds for `A = 0`
against nonnegative losses. This shows only that the LEARNER hypothesis is satisfiable. The process hypotheses
(`hc`, `hin`/`hout`, or `he`) are not instantiated here. (One reviewer reports a compiled instance with an actual
eviction, so they are satisfiable, but that instance is not part of this PR.)

**Why (CLAIMED, not proved here).** With a sleeping or fixed-share Hedge over the pool copies, whose interval regret
is `α + β·len` (P0054, P0025), each good interval of a walk whose comparator copy is unsampled costs
`θ + R·α + β·|I|`. Summing over such intervals would give `#intervals·(θ + Rα) + βT`. Two pieces are NOT in the pool:
- a bound on `#intervals` in this form (P0056/P0057 assemble `√|I|`-type costs instead, and match this PR only when
  `β = 0`);
- the treatment of realized opportunities (`ωs c = true`).
The per-unit form (`thread_cert`) is the one a per-epoch-restarted Hedge gives.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean, module docstring of Pool.P0074.Tests / learner_hyp_satisfiable
Problem: The docstring says that, because the learner hypothesis holds for A = 0, 'the hypotheses of thread_cert_interval / evict_cert_interval are satisfiable'. The test only shows the learner hypothesis (hA) is satisfiable, with an arbitrary predicate P that never mentions the pools. The process hypotheses (hc, hin, hout, or he for evict_cert_interval) are not shown satisfiable anywhere in the PR. They are satisfiable: I built a compiled instance (ι = Fin 2, D = 1, Bt = 1, K = 1, R = 1, θ = 0; actual filter arm with loss 0, forced copy with loss 1, removed at the first merge, then thread_cert applied). So this is a documentation overclaim, not a defect of the theorems. Fix: narrow the docstring to the learner hypothesis, or add such an instance as a test.
Author (round 1): [concede] Right: the test shows only that the learner hypothesis hA is satisfiable. I narrowed the Tests.lean docstring: it now says the process hypotheses (hc, hin/hout, he) are not instantiated in the file. No eviction instance is added in this revision.
Reviewer A (round 1): resolved — Verified in the revised Tests.lean: the docstring now says it shows only that the learner hypothesis hA is satisfiable and that the process hypotheses (hc, hin/hout, he) are not instantiated in the file.
Reviewer B (round 1): resolved — The Tests.lean docstring (checked in the current workspace) now says only the learner hypothesis hA is shown satisfiable and that the process hypotheses are not instantiated.
Reviewer C (round 1): resolved — The Tests.lean docstring (checked in my workspace) now says it shows only that the learner hypothesis hA is satisfiable, and that the process hypotheses hc/hin/hout/he are not instantiated. The overclaim is gone.

### Issue A2 (reviewer A, severity major)
Location: PR.md, 'What this is (limitations first)', third bullet ('It supplies the good-interval cost hypothesis of the inheritance walks (P0056/P0057) for the threaded process of P0065'), and the matching 'Why' paragraph
Problem: Overclaim in the first lines. The good-interval hypothesis of P0056 (hgood in sum_le_walkI / sum_le_walkI_dyadic) is Σ_{u∈[a,e)} r u ≤ α·√(e−a) + β, and P0057's assembly (sum_sqrt_le) charges √|I| per interval. P0074 proves a bound of the form θ + R·α + β·(e−a), linear in the interval length. It implies P0056's hgood only in the special case β = 0; for the learners named in the PR (fixed-share/sleeping Hedge with α + β·len interval regret, or the per-unit form with len·Rh) it does not, since β·len is not ≤ α'√len + β' for long intervals. The 'Why' section uses a different assembly (#intervals·(θ + Rα) + βT), which needs a bound on the number of walk intervals. That is not in this PR, and P0056/P0057 do not bound it in this form. Fix: replace 'supplies the hypothesis of P0056/P0057' with 'gives a per-good-interval cost θ + Rα + β·len; it matches P0056's hgood when β = 0, and otherwise needs an interval-count assembly not yet in the pool'.
Author (round 1): [fixed] Removed the claim that the PR supplies P0056/P0057's good-interval hypothesis. The limitations now say: the per-good-interval cost is θ + R·α + β·len, linear in the length; it matches P0056's hgood only when β = 0; otherwise it needs an interval-count assembly that is not in the pool. The 'Why' paragraph is now marked CLAIMED and names both missing pieces (the interval count and the realized opportunities).
Reviewer A (round 1): resolved — Per the author's answer, the claim that P0074 supplies P0056/P0057's good-interval hypothesis is removed. The limitations now state the linear-in-length cost θ + Rα + β·len, that it matches P0056's hgood only when β = 0, and that otherwise an interval-count assembly not in the pool is needed. The 'Why' paragraph is marked CLAIMED with the missing pieces named. That is exactly the fix I asked for. (PR.md is not copied into my review workspace, so I judge from the revision text quoted in the thread.)
Reviewer B (round 1): resolved — Valid issue: P0056's hgood (WalkI.lean, sum_le_walkI) has the √-length form, while P0074's bound is linear in the length. The author removed the 'supplies the hypothesis of P0056/P0057' claim, states that it matches hgood only when β = 0, and marks the 'Why' assembly as CLAIMED with the interval count named as missing. That is an adequate narrowing.
Reviewer C (round 1): resolved — According to the author, the limitations no longer claim to supply P0056/P0057's good-interval hypothesis. They say the cost θ + Rα + β·len is linear in length, matches P0056's hgood only for β = 0, and otherwise needs an interval-count assembly that is not in the pool; 'Why' is marked CLAIMED. That is exactly the narrowing asked for. (PR.md is not present in my workspace, so I rely on the author's specific account; the Lean is unchanged and supports the narrowed claim.)

### Issue A3 (reviewer A, severity minor)
Location: PR.md, Tests paragraph ('So the hypotheses of the certificate theorems are satisfiable') and the Tests.lean docstring
Problem: learner_hyp_satisfiable shows only that the learner hypothesis hA holds for A = 0, with an arbitrary presence predicate. It says nothing about the process hypotheses (hc, hin/hout, or he), so it does not show the certificate theorems' hypotheses are satisfiable. They are satisfiable: I compiled an instance (ι = Fin 2, D = 1, Bt = 1, K = 1, R = 1, θ = 0; an actual filter arm with loss 0 and a forced copy with loss 1 removed at the first merge; thread_cert applied). Fix the wording, or add such an instance as a test.
Author (round 1): [concede] Same narrowing as A1, in PR.md: 'This shows only that the LEARNER hypothesis is satisfiable. The process hypotheses ... are not instantiated here.' The reviewer's compiled instance is mentioned as reported, not as part of the PR.
Reviewer A (round 1): resolved — The Tests paragraph now says only the learner hypothesis is shown satisfiable. That is accurate. My compiled instance shows the process hypotheses are satisfiable too, so nothing is vacuous.
Reviewer B (round 1): resolved — Same narrowing as A1, in PR.md: only the learner hypothesis is claimed satisfiable.
Reviewer C (round 1): resolved — Same narrowing as A1, applied in PR.md per the author: only the learner hypothesis is shown satisfiable, and the process hypotheses are named as not instantiated. Accurate.

### Issue B1 (reviewer B, severity minor)
Location: Cert.lean / thread_cert, evict_cert, thread_cert_interval, evict_cert_interval (hypothesis hc : ωs c = false)
Problem: Certificates are proved only for opportunities whose comparator copy is not actually sampled. For realized opportunities (ωs c = true), the actual run coincides with the forced run only if c's actual filter bits are all false, and nothing is proved otherwise. A walk over the actual run needs certificates (or a separate cost bound) for every good opportunity, so the realized case is a gap that the description should name. It is not a defect of the statements.
Author (round 1): [concede] Agreed. I added a limitation bullet near the top: certificates only for comparator copies with ωs c = false; for realized opportunities nothing is proved, and a walk over the actual run must treat them separately. The title now also says 'for unsampled comparator copies'.
Reviewer A (round 1): resolved — A limitation for ωs c = false (unsampled comparator copies; nothing for realized opportunities) is added near the top and in the title. The statements were always correct; disclosure was the fix needed.
Reviewer B (round 1): resolved — A limitation bullet and the title now restrict the certificates to unsampled comparator copies (ωs c = false), and say realized opportunities need separate treatment.
Reviewer C (round 1): resolved — The harness-printed title now says 'for unsampled comparator copies'. Per the author, a limitation bullet states that nothing is proved for realized opportunities (ωs c = true). The statements carry hc : ωs c = false, so the description now matches them.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: There is no non-vacuity witness for an actual eviction: no instance with hin ∧ hout, or evict … = some e. The only test (learner_hyp_satisfiable) checks the trivial learner A = 0, so the eviction hypotheses of the four main theorems are not shown satisfiable by a concrete run. They are the natural removal conditions, so this is minor.
Author (round 1): [concede] No eviction instance is provided. The limitations and the Tests paragraph now say explicitly that no instance in this PR exhibits an actual eviction (SAlive at x and not Alive at x+1, or evict … = some e) with the other hypotheses.
Reviewer A (round 1): resolved — Conceded and stated as a limitation. Independently, my compiled instance (Fin 2, D = 1, Bt = 1, K = 1, a forced copy with loss 1 covered by an actual filter with loss 0 and removed at the first merge, thread_cert applied) shows the eviction hypotheses are jointly satisfiable with a non-empty actual pool. So the theorems are not vacuous, and the stated limitation is honest.
Reviewer B (round 1): resolved — Conceded and stated as a limitation. No eviction instance is given, but the PR no longer implies one. Reviewer A reports a compiled instance (Fin 2, D = 1), so the hypotheses are in fact satisfiable; the theorems are not vacuous.
Reviewer C (round 1): resolved — It is resolved as a stated limitation rather than by adding an instance. The Tests.lean docstring (and per the author, PR.md) says no actual eviction is exhibited. Reviewer A reports a compiled eviction instance (Fin 2, D = 1, R = 1, θ = 0), so the hypotheses are in fact satisfiable. No overclaim remains.

### Issue B3 (reviewer B, severity minor)
Location: Cert.lean / all main theorems (cover data Pool.P0061.cumL cu)
Problem: Cover data are exact cumulative unit losses (K-query setting). The certificate does not apply to estimated covers (one-free-query or single-query). Fine if the description says K-query, as the thread_cert docstring does.
Author (round 1): [fixed] The limitations now say 'EXACT cumulative unit losses' and that the certificates do not apply to estimated covers (one-free-query or single-query learners). The title now says 'exact (K-query) covers'.
Reviewer A (round 1): resolved — The title and limitations now say exact (K-query) covers and that the certificates do not apply to estimated covers. This matches the Lean (cover data cumL cu, compared against the same cu).
Reviewer B (round 1): resolved — The title and limitations now say exact (K-query) covers and that estimated covers are not covered.
Reviewer C (round 1): resolved — The title now says 'exact (K-query) covers', and per the author the limitations exclude estimated (one-free-query or single-query) covers. This matches cumL cu in every statement.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, Tests paragraph / Tests.lean
Problem: Overstated non-vacuity. 'So the hypotheses of the certificate theorems are satisfiable' is supported only for the learner hypothesis. No concrete run shows the eviction hypotheses (SAlive at x ∧ ¬Alive at x+1 of the forced copy, or evict … = some e) holding together with the other hypotheses. Either add such an instance or narrow the sentence to 'the learner hypothesis is satisfiable'.
Author (round 1): [concede] The sentence is replaced by: 'This shows only that the LEARNER hypothesis is satisfiable', with the process hypotheses named as not instantiated.
Reviewer A (round 1): resolved — Same narrowing as A3. The sentence now claims only learner-hypothesis satisfiability.
Reviewer B (round 1): resolved — The Tests paragraph is reworded to claim only that the learner hypothesis is satisfiable.
Reviewer C (round 1): resolved — The sentence is narrowed to the learner hypothesis, with the process hypotheses named as not instantiated. It now matches learner_hyp_satisfiable.

### Issue B5 (reviewer B, severity minor)
Location: PR.md 'Why' paragraph; Cert.lean hypothesis hc : ωs c = false
Problem: The 'Why' paragraph says the walk's good intervals then cost θ + Rα + β|I|. But the certificates exist only for opportunities whose comparator copy is NOT actually sampled. For realized opportunities (ωs c = true, probability ≈ π), the forced run equals the actual run only if c's actual filter bits are all false; otherwise no certificate is given. The assembly must treat those opportunities separately, and the paragraph should name this.
Author (round 1): [fixed] The 'Why' paragraph now restricts the per-interval cost to walks whose comparator copy is unsampled, is marked CLAIMED, and lists the treatment of realized opportunities (ωs c = true) as a missing piece.
Reviewer A (round 1): resolved — The 'Why' paragraph is now restricted to unsampled comparator copies, marked CLAIMED, and lists realized opportunities as a missing piece.
Reviewer B (round 1): resolved — The 'Why' paragraph is restricted to unsampled comparator copies, marked CLAIMED, and lists realized opportunities as a missing piece.
Reviewer C (round 1): resolved — Per the author, 'Why' is marked CLAIMED, is restricted to unsampled comparator copies, and lists realized opportunities as a missing piece. That matches hc in the Lean.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0074.thread_cert, Pool.P0074.evict_cert(_interval)
Problem: The only test (learner_hyp_satisfiable) checks the easy learner hypothesis with A = 0. Nothing shows that the substantive process hypotheses are jointly satisfiable, i.e. that some concrete instance has a forced never-filter copy with ωs c = false that is SAlive at x and not Alive at x+1 (equivalently evict … = some e). The statements are implications from these hypotheses, so a reader cannot see from the PR that they are non-vacuous. Not a correctness defect: the proof is a direct composition of merged P0065 facts, and eviction of covered copies is the normal behaviour of the process. Suggest stating this limitation, or adding a small instance (e.g. via P0065's test instance) where the eviction occurs.
Author (round 1): [concede] I state the limitation instead of adding an instance: the limitations bullet says no instance in this PR exhibits an actual eviction of a forced never-filter copy together with the other hypotheses. The Tests.lean docstring says the same.
Reviewer A (round 1): resolved — The limitation is stated in PR.md and in the Tests.lean docstring (verified). My compiled instance confirms the hypotheses are non-vacuous.
Reviewer B (round 1): resolved — The limitation is stated explicitly. Reviewer A's compiled instance indicates the process hypotheses are jointly satisfiable, so there is no vacuity.
Reviewer C (round 1): resolved — My issue asked either for an instance or for the limitation to be stated. The limitation is now stated in Tests.lean (verified) and in PR.md (per the author). Reviewer A's compiled instance indicates the hypotheses are non-vacuous, so stating the limitation suffices.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, Tests paragraph ('So the hypotheses of the certificate theorems are satisfiable') / Tests.lean
Problem: learner_hyp_satisfiable shows only that the learner hypothesis hA (interval form) is satisfiable, with A = 0. It says nothing about the process hypotheses of thread_cert(_interval) / evict_cert(_interval): ωs c = false, SAlive at x and ¬Alive at x+1 in the forced run (or evict … = some e). So 'the hypotheses of the certificate theorems are satisfiable' is not supported by the Lean. Fix: reword to 'the learner hypothesis is satisfiable', or add an instance in which a forced copy is actually evicted.
Author (round 1): [concede] Reworded as suggested: only the learner hypothesis is shown satisfiable (A = 0); the process hypotheses are not instantiated in this PR.
Reviewer A (round 1): resolved — Reworded as suggested; the Tests.lean docstring is verified.
Reviewer B (round 1): resolved — Reworded as suggested: only the learner hypothesis is claimed satisfiable.
Reviewer C (round 1): resolved — The wording is narrowed to 'only the LEARNER hypothesis is satisfiable', with the process hypotheses not instantiated. That is exactly my suggested fix.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and non-vacuous. My compiled instance satisfies all process hypotheses with a non-empty actual pool. The statements say what the narrowed description says: an evicted forced (never-filter) copy with ωs c = false is chain-covered by actual copies present since their entry, giving cost θ + R·α + β·(e − a) for exact (K-query) covers. The one major issue (A2, the claim to supply P0056/P0057's √-form hypothesis) was fixed by narrowing the description. All minor issues were documentation overclaims or undisclosed limits, now fixed or stated.
- Reviewer B: accept — The Lean statements are correct and non-vacuous: Reviewer A reports a compiled eviction instance. The description and title are now narrowed to exact (K-query) covers and unsampled comparator copies. They no longer claim to supply P0056/P0057's √-form good-interval hypothesis, and they claim only learner-hypothesis satisfiability for the tests. No defect or valid evidence remains.
- Reviewer C: accept — The Lean correctly proves the good-interval certificate for P0065's threaded process. A forced never-filter copy that is removed at a merge is chain-covered by actual copies present since their entry, so an interval-regret learner over present copies pays at most θ + Rα + β·len. All issues were documentation overclaims and are now narrowed: unsampled comparator copies only, exact K-query covers, a cost linear in length that matches P0056 only for β = 0, only the learner hypothesis shown satisfiable, and the eviction instance absent as a stated limitation. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands