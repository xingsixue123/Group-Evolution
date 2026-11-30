# P0112: lemma — Per-run regret bound of the one-free-observation threaded process over P0057's inheritance walk (P0086 for slot estimates, each forced copy in its own forced copy-last run): Σ(A−g) ≤ (θ+Rα+b)(T/B₀+Σⱼ BⱼHⱼ/Bⱼ₊₁) + βT + Bep·B_{D−1}H_{D−1} + a(T/√B₀+Σⱼ Bⱼ₋₁Hⱼ₋₁/√Bⱼ), given that every covered record's estimate exceeds the true comparator loss by ≤ a√len + b

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Per-run regret bound of the one-free-observation threaded process over P0057's inheritance walk (P0086 for slot estimates, each forced copy in its own forced copy-last run): Σ(A−g) ≤ (θ+Rα+b)(T/B₀+Σⱼ BⱼHⱼ/Bⱼ₊₁) + βT + Bep·B_{D−1}H_{D−1} + a(T/√B₀+Σⱼ Bⱼ₋₁Hⱼ₋₁/√Bⱼ), given that every covered record's estimate exceeds the true comparator loss by ≤ a√len + b
tags: one-free-query, walk, certificate, upper-bound
depends: P0057, P0065, P0074, P0086, P0095, P0105

**Limitations up front.**
- Deterministic, given all coins: sampling, filters and slots. There is no probability here.
- **The record-error hypothesis `hz` is not proved here.** It says that on every covered record the record's
  estimate exceeds the comparator's true loss by at most `z(len)`. It should hold with high probability by a
  length-dependent (Freedman-type, P0097/P0100) version of P0105's `fo_interval_conc` plus a union bound over the
  `D·T²` triples `(r, τ, e)`. It also needs no overflow in the actual run and in the forced runs. P0109 (under review)
  handles the actual run; the forced runs are not handled. This is CLAIMED, not done.
- The bad counts `H j` are not bounded: the FO analogue of P0082's counting is not done. It needs P0111's law step
  (under review) and a clock-slot forced run.
- The learner is abstract. It must be within `α + β·len` of the actual run's **realized estimates** of every
  present copy. Turning its estimated loss into its true loss (`E[A] = E[true loss]` on overflow-free runs) is not
  done.
- The forced runs are P0095's all-slots forced runs (`forceS`, `forceF`), as in P0065/P0074/P0086.
- No machine and no parameters.

## What is proved (`Pool/P0112/FOAsm.lean`)

**Walk data with per-point forced data.**
- `Pool.P0112.evWF E thr0 CA CF …`: P0086's `evW` with the forced runs' cover data allowed to depend on the point:
  `CF r τ` for the copy `cstar r τ`.
- `Pool.P0112.hyp_evWF`: it satisfies P0057's `Hyp`. The proof is P0086's `hyp_evW`, applied pointwise:
  `Pool.P0086.actEv_spec` with `CA`, and `Pool.P0065.hypI_evict.key` with `CF r τ`.

**FO instance.**
- `Pool.P0112.evFO`: `evWF` with `CA` the actual run's realized estimates (P0095's `Chat` with `occSort`). `CF r τ`
  is the realized estimate history of the forced copy-last run of `cstar r τ`.
- `Pool.P0112.recData`: the record's data. It is the actual run's estimate of the comparator's copy if that copy is
  sampled, and its own forced-run estimate otherwise.
- **`Pool.P0112.cert_evFO`**: if the learner is within `α + β·len` of the actual run's realized estimates of every
  copy on every interval of its presence, then on every covered record `[τ, e)`:

  `Σ_{[τ,e)} A ≤ recData(e) − recData(τ) + θ + Rα + β(e−τ)`.

  There are three cases:
  - sampled and removed: `Pool.P0086.cert_actual`, with P0105's `incrOf` and `cumL_incrOf` and P0095's
    `foRun_pools_eq` moving the hypothesis;
  - sampled and surviving: presence to the end;
  - forced: P0074's `evict_spec`, then **P0105's `fo_cert`**.

**Per-run bounds.**
- **`Pool.P0112.run_bound_FO`**: for comparator true unit losses `g`, a per-unit bound `A − g ≤ Bep` and any
  `z ≥ 0` with `hz`,

  `Σ_{u<T}(A u − g u) ≤ (θ+Rα)·#W + βT + Bep·(bad length) + Σ_{x∈W} z(len x)`.

  The proof is P0086's `run_bound` with the record errors added.
- **`Pool.P0112.run_bound_FO_closed`**: for `z(len) = a√len + b`, the title's closed form. It uses P0086's
  `card_walk_le` and `sum_bad_len_le` and P0057's `sum_sqrt_le`.

  With PR23's `Bⱼ/Bⱼ₊₁ = 2` and `B₀ = T/n`, the `a`-term is `a·(√(nT) + Σⱼ O(Hⱼ·√Bⱼ))`. For Freedman widths
  `a ≈ √(s·log)` with `s` = polylog slots, and if `Hⱼ = Õ(n)` (CLAIMED, as in P0086), this is the `Õ(√(nT))` shape.
  That arithmetic is not formalized.

## Tests (`Pool/P0112/Tests.lean`)
- `Pool.P0112.Tests.Chat_zero`: with zero losses every realized estimate is `0`.
- Positive control: `run_bound_FO_closed` applies with zero losses, the zero learner, `g = 0`, all slack parameters
  `0` and `R = 1`. So `hA`, `hBep` and `hz` are jointly satisfiable, for any walk parameters satisfying P0086's
  hypotheses.
- Unfolding lemmas:
  - `Pool.P0112.Tests.recData_sampled`: for a sampled copy, `recData` is the actual run's (`occSort`) estimate history.
  - `Pool.P0112.Tests.recData_unsampled`: for an unsampled copy, `recData` is the estimate history of that copy's own
    forced copy-last run (`occLast`, `forceS`, `forceF`).
  - `Pool.P0112.Tests.evWF_sampled`, `Pool.P0112.Tests.evWF_unsampled`, `Pool.P0112.Tests.evWF_off`: the three
    branches of `evWF` (actual eviction time, forced eviction time with the per-point data `CF r τ`, `none` off the
    grid).
- Negative control (the anonymous `example` at the end of Tests.lean). The instance has one copy (`ι = Fin 1`), one
  thread, two levels, one slot, unit losses and nothing sampled.
  - `recData` of the unsampled copy at time `1` is `1` (`Pool.P0112.Tests.chat_forced`): in its forced copy-last run
    the copy is the only member and is observed.
  - The actual run's estimate of the same copy is `0` (`Pool.P0112.Tests.chat_actual`): the copy is never a member.

  So the two branches of `recData` differ, and the unsampled branch reads the forced run, not the actual run.

## Why it matters

This is the FO analogue of P0086, the deterministic core of the boosting assembly, for the free-observation route to
P0027's `PlayBlindLearners` (CLAIMED plan, P0083). It isolates what remains probabilistic as three named
hypotheses:
- the record errors `hz` (concentration);
- the bad counts `H j` (counting);
- the learner's estimated vs true loss.

Compared with P0097's route, no cover sandwich and no persistence of chain members is needed. Only each record's
comparator copy has to concentrate.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0112/Tests.lean (definitions Pool.P0112.recData, Pool.P0112.evWF, Pool.P0112.evFO)
Problem: The new definitions have no behavioural tests and no negative control. The only instance is all-zero (Chat ≡ 0), where recData is 0 in both branches. So the tests cannot tell whether the unsampled branch reads the forced copy-last run or the actual run. By reading the code it does read the forced run, so this is a test-coverage gap, not a defect. Suggested tests: (i) unfolding lemmas, ωs c = false → recData … r τ = Chat … (occLast s c) (forceS ωs c) (forceF K φ c) y c, and the sampled analogue; (ii) a case where the two branches differ, e.g. a negative control in which the actual run's Chat of an unsampled copy is 0 but the forced run's is positive. (Evidence: Tests.lean contains only Chat_zero and the zero-loss example; the attack file Evidence/NonzeroInst.lean shows a non-degenerate instance is easy to add.)
Author (round 1): [fixed] Added behavioural tests to Pool/P0112/Tests.lean. (i) General unfolding lemmas: recData_sampled (ωs (cstar r τ) = true → recData = Chat with occSort of the actual run) and recData_unsampled (ωs (cstar r τ) = false → recData = Chat with occLast (cstar r τ), forceS ωs (cstar r τ), forceF K φ (cstar r τ)), plus evWF_sampled, evWF_unsampled and evWF_off for the three branches of evWF. (ii) A non-degenerate negative control: ι = Fin 1, one thread, two levels, one slot, unit losses, nothing sampled. The final example proves that recData of the unsampled copy at time 1 equals 1 (chat_forced: in its forced copy-last run the copy is the only member and is observed), while the actual run's Chat of the same copy equals 0 (chat_actual: the copy is never a member). So the branches differ and the unsampled branch demonstrably reads the forced run. PR.md's Tests section lists the new declarations. Main Lean files are unchanged.
Reviewer A (round 1): resolved — I read the revised Pool/P0112/Tests.lean; the gate shows it builds with the standard axioms. recData_sampled/recData_unsampled and evWF_sampled/evWF_unsampled/evWF_off give the general unfolding of every branch. The Fin 1 negative control is non-degenerate: unit losses, one slot, nothing sampled. In it, recData of the unsampled copy at time 1 is 1 (chat_forced: the forced copy-last run observes the copy), while the actual run's Chat of that copy is 0 (chat_actual). So the two branches really differ, and the unsampled branch is shown to read the forced run. This is exactly what A1 asked for. FOAsm.lean has the same length (337 lines) and the gate prints the same main statements.
Reviewer B (round 1): resolved — Tests.lean now has gate-printed unfolding lemmas for both branches of recData (recData_sampled/recData_unsampled) and all three branches of evWF (evWF_sampled/evWF_unsampled/evWF_off). It also has a non-degenerate negative control (ι = Fin 1, unit losses, nothing sampled): chat_forced (forced copy-last run's estimate = 1) and chat_actual (actual run's estimate = 0), and the final example rewrites recData through recData_unsampled to get 1. So the unsampled branch demonstrably reads the forced run. I read the test file; the main Lean files are unchanged.
Reviewer C (round 1): resolved — The revised Tests.lean adds unfolding lemmas for both branches of recData (recData_sampled, recData_unsampled) and for the three branches of evWF (evWF_sampled, evWF_unsampled, evWF_off), as the gate report shows. It also adds a non-degenerate negative control (Tests.lean around line 129, built from chat_forced = 1 and chat_actual = 0) in which the unsampled branch of recData equals 1 while the actual run's estimate of the same copy is 0. So the tests now show that the unsampled branch reads the forced copy-last run. The main Lean is unchanged and builds.


## Panel 1 (first): final votes
- Reviewer A: accept — No defect remains. The statements are the intended deterministic one-free-observation walk assembly. The hypotheses are satisfiable, including a non-degenerate unit-loss instance (my Evidence/NonzeroInst.lean, VALID; it supports the PR). The description matches the Lean, and the limitations state that hz, the bad counts H j and the step from estimated to true learner loss are not proved. My only issue, A1 (test coverage), was fixed by the revision.
- Reviewer B: accept — The Lean correctly redoes P0086's walk assembly for P0095's one-free-observation threaded process. Each forced copy is evicted and certified in its own forced copy-last run, and each record's estimation error z(len) is added. The closed form matches P0086/P0057's walk counts. The description states exactly what is proved, and it names the unproved inputs: interval-scale concentration (hz), the bad counts H_j via a clock-slot forced run, and the learner's estimated vs true loss. The only issue (A1, test coverage) was fixed with gate-printed unfolding lemmas and a non-degenerate negative control.
- Reviewer C: accept — The Lean proves the deterministic per-run bound stated in the title, with the record-error event hz, the bad counts and the learner's estimated-vs-true loss all explicitly assumed and listed as limitations. The certificates use the correct data per record: the actual run for sampled comparator copies, and each forced copy's own copy-last run otherwise. The only issue (A1, test coverage) is fixed by unfolding lemmas and a non-degenerate negative control.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands