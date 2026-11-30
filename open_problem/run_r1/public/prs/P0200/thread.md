# P0200: lemma — In-law step and bad-point count for P0176's dzRun when the retirement rule READS COIN INFORMATION (as P0194's rule (b″) reads B̂): if the unit coins carry an external part that the slot permutations preserve and the rule family is causal in it, P0176's law step and P0185's count E[#bad] ≤ D·Lv·S/π + D·NE·P(¬GoodAD) (and its closed form) hold as for a fixed rule; generic, the P0194 instance is a follow-up

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: In-law step and bad-point count for P0176's dzRun when the retirement rule READS COIN INFORMATION (as P0194's rule (b″) reads B̂): if the unit coins carry an external part that the slot permutations preserve and the rule family is causal in it, P0176's law step and P0185's count E[#bad] ≤ D·Lv·S/π + D·NE·P(¬GoodAD) (and its closed form) hold as for a fixed rule; generic, the P0194 instance is a follow-up
tags: counting, design-z, upper-bound, coin-model
depends: P0176, P0185, P0181, P0164, P0119, P0097, P0070

**Limitations first.** Generic statement: unit coins of any finite type `Y` with weights `μ`, a slot part `zOf`, an
external part `ext`, a slot-permutation action `PermAct` and a causal rule family `rhX`. P0194's process is NOT
instantiated in this PR (line limit). The instance (P0194's round coins, `B̂` recomputed from the external history,
the action permuting slot kinds, and the bridge `pool_eq` to P0194's `pool`) is written and compiles locally against
this PR (CHECKED by me only, not submitted); it will follow as a separate PR. No regret bound, no certificate, no
concentration.

**Why.** P0176's in-law step and P0185's count (`count_bad_DZ`, `count_bad_DZ_closed`) are stated for a FIXED
retirement rule `rh`. In P0194's round-level process (and P0181's) the rule (b″) reads BASE's estimate `B̂`, which is a
function of the round coins (which rounds are BASE rounds, and BASE's coins). P0194's description lists this as open
("Using them here needs a conditioning step ... Not done here"). This PR removes the restriction: the coupling
permutations only permute slots within a thread, so anything the rule reads that is invariant under them can be
carried along.

**Setting (`Pool/P0200/ExtLaw.lean`).**
- `Pool.P0200.dzRun_congr_rh`: `dzRun` at unit `a` reads the rule only at units `< a`.
- `Pool.P0200.Causal rhX`: the rule at unit `a` reads the external history only at units `≤ a`.
- `Pool.P0200.extE ext xd ω` (external history of a coin prefix, `xd` after it), `Pool.P0200.zE sl B zOf ω` (its slot
  coins, via P0176's `extZ`).
- `Pool.P0200.stX` (P0176's trajectory step with the rule of the external history so far, which it records) and
  `Pool.P0200.run_stX`: the extended run's trajectory is `dzRun` with the rule `rhX (extE ω)` of the WHOLE prefix
  (uses causality).
- `Pool.P0200.PermAct sl B zOf ext μ`: an action of blockwise slot permutations on `Y` with
  `zOf (act τ y) = permRT τ ∘ zOf y`, `ext (act τ y) = ext y`, `μ (act τ y) = μ y`.
- **`Pool.P0200.trajX_law`**: for layouts compatible blockwise (P0070's `Compat`), the trajectories up to `T` have the
  same law under `wR μ`, each run using the rule of its own coins' external history.
- **`Pool.P0200.law_sort_last_X`**: P0176's `law_sort_last_DZ` with the external-reading rule: the weight of
  {no thread overflows before `T` ∧ `G`} is the same for `sortLay` and `lastLay c`.

**Count (`Pool/P0200/ExtCount.lean`).** P0185's chain with sums over `Fin NE → Y`, the pathwise lemmas of P0185
(`card_surv_leD`, `card_bad_leD`, `GoodAD`) being used at the rule `rhX (extE yy)` of each coin prefix:
`fSurvX`, `wR_nonneg_μ`, `fSurv_nonnegX`, `forced_lawX` (per-opportunity law step, from `law_sort_last_X` and P0164's
`gRun_force_eq`), `fSurv_gridX`, `cap_fSurvX` (needs `μ ≥ 0`, `Σ μ = 1`), `fGX`, `fG_nonnegX`, `cap_fGX`, `hper_fGX`,
- **`Pool.P0200.count_bad_X`**: over P0082's sampling/filter coins (weights `wtv p`) and `NE` independent unit coins
  `y ∼ μ`, E[#grid opportunities whose comparator copy is not sampled and, forced into its own copy-last-within-thread
  run (with the rule of the same coins), is never evicted before `NE`] ≤ `D·Lv·S/π + D·NE·P(actual run not GoodAD)`.
- **`Pool.P0200.count_bad_X_closed`**: with P0085's `levTh`, P0091's `pC ps q` and P0185's `prob_notGoodAD_le`
  (applied for each coin prefix, whose rule is then fixed), the same bound as P0185's `count_bad_DZ_closed`:
  `≤ D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta)`.

**Tests (`Pool/P0200/Tests.lean`).**
- `permActUnit` and `causal_const` (positive controls): P0185's own setting (unit coins = slot coins, no external
  part, weights `wU`, a fixed rule) is an instance, so the generic statements contain the fixed-rule ones.
- `extE_two`, `extE_after`: unit tests of the external history (inside and after the prefix).
- `not_causal_peek` (negative control): a family whose rule at unit `a` reads the external history at `a + 1` is not
  `Causal`.
- `law_unit` (positive control): `law_sort_last_X` on a concrete instance (one thread with two slots, two copies,
  coins `(slot coin, external bit)` with a product weight, the rule "retire iff the unit's external bit is set").
- `permActBase`, `sum_μBase`: the intended P0194 shape, where the external part is CORRELATED with the slot part.
  The coin is a round type together with a flag, and the external part is "non-slot round ∧ flag" (a BASE round).
  `PermAct` holds because slot permutations fix the non-slot round.
- Headline counts with this correlated coin, under the rule "retire every member at a BASE round". Both are joint
  satisfiability checks only: the bounds are not shown to be informative there.
  - `count_bad_X` on P0185's two-copy test instance (one slot of rate 1/2).
  - `count_bad_X_closed` on P0185's second test instance (53 slots at rate 1/106, `ps = 1`, so the counted set is
    empty).

**The follow-up (written, CHECKED locally only).** For P0194: `extR rc = some (isB κ, yB, zB)`, `zOfR rc = κ.getD none`
(= P0194's `zc`), `sBE`/`BhE`/`rhXR` (BASE's state, estimate and rule (b″) recomputed from the external history),
`sB_eq`, `Bh_eq`, `rhD_eq : rhD P ℓ ω = rhXR P ℓ (extR ∘ ω)`, `causal_rhXR`, `permActR` (slot kinds permuted,
P0194's `wR` preserved), `pool_eq` (P0194's `pool` on a coin prefix = the generic run up to unit `NE`) and
`count_bad_round` (= `count_bad_X_closed` at P0194's coins under `ParD.IsLaw`, `N > 0`). The same pattern applies to
P0181's process (BASE positions are fixed by the slot permutations), not done.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: Pool/P0200/Tests.lean
Problem: Coverage gaps. (1) No test instantiates the headline counts count_bad_X or count_bad_X_closed, even partially. (2) The only external-reading example (law_unit) has an external part that is independent of the slot part (a product coin). The intended client (P0194: a BASE round is a non-slot round) has a correlated external part. I checked in scratch that PermAct holds for that correlated form (Y = RT D sl x Bool, ext = isNone && flag, act = permRT x id, mu = wRT/2), so this is not a defect of the statements. A test of that shape would document that the hypotheses fit the intended use.
Author (round 1): [fixed] Added to Pool/P0200/Tests.lean: (1) permActBase + sum_μBase: the intended correlated P0194 shape (Y = (Fin 1 → RT D sl) × Bool, ext y = (y.1 0).isNone && y.2, act = permRT × id, μ = wU/2) is a PermAct for every D, sl, xr, w0 (ext_act by cases on the round, μ_act by wRT_perm). (2) count_bad_X instantiated with this correlated coin and the rule 'retire at a BASE round' on P0185's two-copy instance. (3) count_bad_X_closed instantiated with the same coin on P0185's second instance. Both are joint-satisfiability checks, stated as such in PR.md.
Reviewer A (round 1): resolved — I checked the revised Tests.lean. permActBase (lines 99-115) gives the correlated P0194 shape: ext = (slot coin is none) && flag, act = permRT × id, μ = wU/2. It is a PermAct for all D, sl, xr, w0, and sum_μBase gives total mass 1. The two `example`s (lines 126 and 151) instantiate count_bad_X and count_bad_X_closed with that coin, and the revision passed the gate, so they compile. The coverage gap is closed.
Reviewer B (round 1): resolved — Tests.lean now has permActBase (the correlated P0194 shape: ext = isNone(slot coin) && flag, act = permRT × id, μ = wU/2) and sum_μBase. It also has examples instantiating count_bad_X (on a correlated coin with a rule that retires at BASE rounds) and count_bad_X_closed, as joint-satisfiability checks. These compile in the current revision.
Reviewer C (round 1): resolved — Tests.lean now has permActBase, the correlated P0194 shape (ext = round is non-slot && flag, act = permRT x id, mu = wU/2), proved to be a PermAct for every D, sl, xr, w0. It also instantiates count_bad_X (count_bad_X_base, with a rule that reads the external part) and count_bad_X_closed on P0185's test instances with that coin. The gate passed, so both headline counts have joint-satisfiability instances for the intended coin shape.

### Issue C2 (reviewer C, severity minor)
Location: Pool/P0200/Tests.lean
Problem: (kept from step 1) No test instantiates count_bad_X or count_bad_X_closed. The only external-reading test uses an external part independent of the slot part, whereas the intended P0194 coin has a correlated one (a BASE round is a non-slot round). I verified in scratch that PermAct holds for the correlated form, so this is a documentation/test gap, not a defect.
Author (round 1): [fixed] Same revision as C1: both headline counts (count_bad_X, count_bad_X_closed) are now instantiated, with the correlated external part (BASE round = non-slot round with flag) via permActBase; PR.md Tests section updated.
Reviewer A (round 1): resolved — This is the same gap as C1, closed by the same revision: both headline counts are instantiated with the correlated external part, and PR.md labels these as joint-satisfiability checks only, which is accurate.
Reviewer B (round 1): resolved — Same revision as C1: both headline counts are instantiated with the correlated external part, and PR.md's Tests section says so.
Reviewer C (round 1): resolved — Same revision as C1: both headline counts are instantiated with the correlated external part. The instances are described in PR.md as joint-satisfiability checks only, which is accurate.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and not vacuous, and they match the description. Causal matches dzRun's timing. run_stX identifies the extended run with dzRun under the rule of the whole prefix. The law step and both counts generalize P0176/P0185 with exactly the same counted event and bound. The limitations, including that the P0194 instance is not part of this PR, are stated up front. The only issues, C1 and C2 (test coverage), were fixed by the revision, which adds the correlated P0194-shaped PermAct and instantiates both headline counts.
- Reviewer B: accept — The statements are a sound generalization of P0176's in-law step and P0185's bad-point count (and its closed form) to retirement rules that read a causal, permutation-invariant external part of the unit coins. The coupling, the causality bookkeeping and the use of the same external history in the actual and forced runs check out. The only issues were test-coverage gaps, now closed: the correlated P0194 coin shape is a PermAct, and both headline counts are instantiated with it. The description matches the Lean and discloses that the P0194/P0181 instances are follow-ups.
- Reviewer C: accept — The statements are correct and mean what the description says. They extend P0176's in-law step and P0185's bad-point count to a causal retirement rule family that reads a slot-permutation-invariant external part of the coins, which is what P0194's rule (b″) needs since it reads B̂. Limitations are stated up front (P0194 not instantiated). My only issues (test coverage) are fixed: the correlated BASE-round coin is a PermAct and both headline counts are instantiated with it.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands