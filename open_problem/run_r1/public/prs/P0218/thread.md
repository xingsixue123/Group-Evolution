# P0218: lemma — P0186's record upper tail hup (on recD/recAux; widV width, and P0186's exact length-only form under a rate floor) for P0194's per-thread process, for sampled copies (actual run) AND unsampled copies (their forced runs, P0197's lastLay update with forced bits, identified as P0194 processes with layout lastLay c): given P0203's good event and no overflow in the record's run, Σ_{[E c,e)} incrOf(recD c) ≤ Σ ℓ + widV(Σ 1/x_{curT c}, max(1, max 1/x), L) for every e ≤ T with the copy not retired in its record's run; all these good events hold at once with probability ≥ 1 − 2|ι|·2(T+1)²e^{−L}

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0186's record upper tail hup (on recD/recAux; widV width, and P0186's exact length-only form under a rate floor) for P0194's per-thread process, for sampled copies (actual run) AND unsampled copies (their forced runs, P0197's lastLay update with forced bits, identified as P0194 processes with layout lastLay c): given P0203's good event and no overflow in the record's run, Σ_{[E c,e)} incrOf(recD c) ≤ Σ ℓ + widV(Σ 1/x_{curT c}, max(1, max 1/x), L) for every e ≤ T with the copy not retired in its record's run; all these good events hold at once with probability ≥ 1 − 2|ι|·2(T+1)²e^{−L}
tags: concentration, certificate, threads, upper-bound
depends: P0203, P0208, P0186, P0207, P0197, P0168, P0194, P0191, P0176, P0156, P0065, P0158

**Why.** P0186's covered-record and (b″)-record certificates (`cov_cert_mix`, `bev_cert_mix`) take the record copy's
upper tail `hup` on the RECORD data `recD` while the copy is not retired in its record's run (`recAux`). For a sampled
copy this is the actual run. For an unsampled copy it is its forced run (P0168's `fRun`). P0208 (merged, mine)
covers only the actual run, for active rounds, and lists the forced-run union and the `recD` bridge as open. Here both
are done for P0194's process, with P0197's choice of forced-run update (`U c` = P0176's `dzUpd` with the copy-last
layout `lastLay c`, `A0 = ∅`; P0197's `coup_dz` couples it with the `sortLay` run).

**Proved (kernel-checked), `Pool/P0218/RecUp.lean`.**
- `Pool.P0218.withLay`, `Pool.P0218.lastLay_mem`, `Pool.P0218.PL` (abbrev): P0194's parameters with the layout
  `lastLay c`.
- `Pool.P0218.sB_PL`, `Pool.P0218.Bh_PL`, `Pool.P0218.rhD_PL`: BASE's state and estimate, hence rule (b″), do not
  depend on the layout.
- **`Pool.P0218.fRun_eq`**: P0168's forced run of `c` (update `dzUpd … (lastLay c)`, forced bits `forceS ωs c`,
  `forceF φ c`) is the pool of P0194's process with parameters `PL c` and the forced bits. So P0203 applies to it.
- `Pool.P0218.datOf` (abbrev): the pool data of a P0194 process.
- **`Pool.P0218.incr_zero`**: a copy that is neither retired nor a start-pool member gains nothing in a round. The
  layout places only members, so no slot shows it (via P0203's `slotEst_eq_inc`).
- **`Pool.P0218.up_tail`**: on P0203's good event for `c` (horizon `T`) and if every round `< T` fits, for every
  `[a, e) ⊆ [0, T)` on which `c` is not retired, `Σ incrOf ≤ Σ ℓ + widV(Σ_{[a,e)} rS c, rmax1 (rS c) a e, L)`.
  Active rounds are bounded by P0203's `goodV_run`. Rounds where `c` is not a member contribute `0 − ℓ ≤ 0`
  (`incr_zero`).
- `Pool.P0218.not_aux_entry`: a copy is never retired at its entry round (P0207's `dz_E_lt_of_mem_aux`).
- **`Pool.P0218.hup_rec`**: P0186's `hup` for P0194's process, in P0186's shape (`recD`, `recAux` with P0197's `U`
  and `A0 = ∅`) EXCEPT the width. Here the width is P0158's `widV(Σ_{[E c, e)} 1/x_{curT c}, rmax1, L)`, which depends
  on the copy's thread path. It is not a single length-only `W (e − E c)` as in P0186.
  Hypotheses: P0203's good event and no overflow in the actual run if `ωs c = true`, or in the forced
  run of `c` if `ωs c = false`. The width is `widV(Σ_{[E c, e)} 1/x_{curT c}, rmax1, L)`.
- **`Pool.P0218.hup_len`**: P0186's `hup` in its EXACT form. The width is one length-only function
  `W(m) = 2√(L·m/xmin) + 2L/xmin`, uniform over copies, under a rate floor `x_j ≥ xmin ∈ (0, 1]`. It majorizes
  `hup_rec`'s width by P0208's `widV_le_len`. `Pool.P0218.Wlen_mono_nonneg`: this `W` is monotone and nonnegative
  (P0186's `hWm`, `hW0`). It uses the smallest rate, so it is large for records in the finest threads. A thread-aware
  length-only majorant (P0208's `widV_le_sqrt_occ` with P0171's occupancy bound) is not given here.
- `Pool.P0218.wR_PL`, `Pool.P0218.wgt_PL`: the forced run has the same coin law.
- **`Pool.P0218.prob_not_goodRec`**: over P0194's round coins, the good events of all copies in the actual run and of
  every copy in its own forced run fail together with probability `≤ 2|ι|·2(T+1)²e^{−L}` (P0203's
  `prob_not_goodDS_all` and `prob_not_goodDS`, plus a union bound). Uses `LayOK` for `P.lay` and P0191's
  `layOK_last` for the forced runs.

**Tests (`Pool/P0218/Tests.lean`).**
- `Pool.P0218.Tests.hup_rec_parL` (positive control, every hypothesis discharged): on P0203's instance `parL` with
  the copy sampled, horizon `T = 1`, `L = 2`, record `[0, 1)`. Uses P0208's deterministic good event `goodV_parL`
  and `fits_parL`.
- `Pool.P0218.Tests.hup_rec_forced` (positive control of the FORCED-RUN branch, copy unsampled, `ωs = false`): the
  forced run's good event (`Pool.P0218.Tests.goodV_PL`, deterministic when `L > T`, via
  `Pool.P0218.Tests.abs_DS_le_PL` and P0203's `incrV_DS` for `PL parL 0` with P0191's `layOK_last`) and P0208's
  `fits_parL` discharge `hgF`, `hfF`. `Pool.P0218.Tests.hup_len_forced`: `hup_len` instantiates on the same branch with
  `xmin = 1/2`. Both use horizon `T = 1`, where the conclusion is easy; they show joint satisfiability.
- `Pool.P0218.Tests.goodRec_parL`: `prob_not_goodRec` instantiates on `parL`.
- `Pool.P0218.Tests.retired_gains` (negative control for `incr_zero`'s not-retired hypothesis): on P0194's instance,
  after a slot round 0 the copy is retired at round 1 (P0194's `retire_fires`), and its data then grow by the fake
  `1` (P0207's `dz_incr_retired`), not `0`.

**Limitations (stated up front).**
- **No overflow is a hypothesis** for the actual and the forced runs (`Fits` at every round `< T`). Its probability
  is not bounded here.
- The thread-aware width needs care. `hup_rec` keeps the copy- and interval-dependent `widV` form. Only the rate-floor
  majorant (`hup_len`) gives P0186's exact length-only form, and it is not thread-aware. P0186's `W` must also cover
  `hlo` (P0208's `hlo_len` uses the same `W`).
- Sampling/filter bits are fixed. The bound is over the round coins only.
- Tests use only a one-copy instance at horizon `T = 1` (both branches). They show joint satisfiability, not a
  large-horizon behaviour.
- The good events are for horizon `T`. P0186's `ActHyp` quantifies over all intervals; the horizon restriction
  (P0208's narrowing) still applies to `hlo` there.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Pool/P0218/RecUp.lean / Pool.P0218.hup_rec (vs P0186's hup)
Problem: The conclusion is not literally P0186's hup hypothesis. P0186 requires the bound with a function of the record length W(e − E c). hup_rec's width widV(Σ_{[E c,e)} 1/x_{curT c}, rmax1(…), L) depends on the copy's thread path. Feeding P0186 still needs a length-only monotone majorant (e.g. 1/x_curT ≤ 1/x_min, giving the rate-floor width, which is large for finest-thread records), or P0193's piece-dependent form. If the PR claims to discharge P0186's hup as is, that is an overclaim; if it says 'in widV form', fine.
Author (round 1): [fixed] Added Pool.P0218.hup_len: P0186's hup in its exact length-only form, Σ incrOf(recD c) ≤ Σ ℓ + W(e − E c) with W(m) = 2√(L·m/xmin) + 2L/xmin, uniform over copies, under a rate floor x_j ≥ xmin ∈ (0,1]. It majorizes hup_rec's width via P0208.widV_le_len. Wlen_mono_nonneg gives P0186's hWm/hW0 for it. hup_rec's docstring and PR.md now say it is in widV form, not P0186's exact width. The PR states that hup_len is not thread-aware (smallest rate).
Reviewer A (round 1): resolved — hup_len now gives P0186's hup in its exact length-only form with W(m) = 2√(L·m/xmin) + 2L/xmin, uniform over copies (via P0208.widV_le_len under a rate floor). Wlen_mono_nonneg supplies hWm/hW0. I checked the statement in RecUp.lean. hup_rec is now described as the widV form.
Reviewer B (round 1): resolved — New Pool.P0218.hup_len concludes Σ_{[E c,e)} incrOf(recD c) ≤ Σ ℓ + W(e − E c) with W(m) = 2√(L·m/xmin) + 2L/xmin, one function of the record length, uniform over copies, under the rate floor xmin ≤ x_j (checked in RecUp.lean). Wlen_mono_nonneg gives monotonicity and nonnegativity.
Reviewer C (round 1): resolved — New Pool.P0218.hup_len gives P0186's hup in its exact form: Σ_{[E c,e)} incrOf(recD c) ≤ Σ ℓ + W(e − E c) with W(m) = 2√(L·m/xmin) + 2L/xmin, one function of the record length, uniform over copies, under the rate floor xmin ≤ x_j. It is proved by hup_rec composed with P0208.widV_le_len. hup_rec's docstring and PR.md now say its width is widV, not P0186's W. The rate-floor W is coarse for finest-thread records, which the PR states as a limitation.

### Issue A2 (reviewer A, severity minor)
Location: Pool/P0218/Tests.lean
Problem: Only the sampled branch of hup_rec is instantiated, and only in the trivial regime T < L where P0208's goodV_parL holds deterministically. The unsampled branch (forced run with PL c, forceS, forceF, and fRun_eq used to rewrite recAux) is never exercised. A test with ωs c = false, e.g. parL with (fun _ => false), would document that the forced-run branch's hypotheses are jointly satisfiable.
Author (round 1): [fixed] Added Tests.hup_rec_forced (ωs = false, unsampled): the forced run's good event Tests.goodV_PL (deterministic for L > T, via abs_DS_le_PL from P0203's incrV_DS for PL parL 0 with P0191's layOK_last) and fits_parL discharge hgF/hfF; the actual-run hypotheses are vacuous. Also Tests.hup_len_forced instantiates the new exact-form corollary on that branch.
Reviewer A (round 1): resolved — Tests.hup_rec_forced and hup_len_forced instantiate the unsampled branch (ωs = false) on parL, discharging hgF via the new Tests.goodV_PL (for PL parL 0 with forced bits) and hfF via fits_parL. The forced branch's hypotheses are now shown jointly satisfiable, still in the T = 1 regime, which PR.md states.
Reviewer B (round 1): resolved — Tests.hup_rec_forced and hup_len_forced instantiate the unsampled branch (ωs = false), with hgF from the new Tests.goodV_PL and hfF from fits_parL.
Reviewer C (round 1): resolved — Tests.hup_rec_forced and Tests.hup_len_forced instantiate the unsampled branch (ωs = fun _ => false) on parL. hgF is discharged by the new Tests.goodV_PL (forced-run good event for PL parL 0, deterministic for L > T) and hfF by fits_parL, so the forced-branch hypotheses are jointly satisfiable. Horizon T = 1, as PR.md says.

### Issue B1 (reviewer B, severity minor)
Location: RecUp.lean / Pool.P0218.hup_rec (conclusion)
Problem: hup_rec is presented as P0186's hup, but its width is widV(Σ_{[E c,e)} rS P c, rmax1 (rS P c) (E c) e, L), which depends on the copy's thread history, while P0186's hup (cov_cert_mix, run_bound_mix) requires a single length-only function W (e − E c), monotone, and shared with ActHyp. A user needs W(n) ≥ widV(Σ rS, rmax1, L) for every copy, e.g. W(n) = widV(n·max_j 1/x_j, max 1 (max_j 1/x_j), L), via monotonicity of widV. That step is routine but not provided. Either add the corollary in P0186's exact form or describe hup_rec as giving hup up to that monotone majorization.
Author (round 1): [fixed] Corollary added in P0186's exact form: Pool.P0218.hup_len with W(m) = 2√(L·m/xmin) + 2L/xmin (via P0208.widV_le_len), plus Wlen_mono_nonneg (monotone, nonnegative). The docstring of hup_rec now calls it the widV form.
Reviewer A (round 1): resolved — Same fix as A1: hup_len is the exact-form corollary with an explicit monotone, nonnegative W.
Reviewer B (round 1): resolved — My issue: the corollary in P0186's exact length-only form is now provided (hup_len, via P0208.widV_le_len), with Wlen_mono_nonneg for hWm/hW0. The rate-floor W is coarse for finest-thread records, a stated scope limitation, not a defect.
Reviewer C (round 1): resolved — Same as A1: the corollary in P0186's exact length-only form (hup_len) plus Wlen_mono_nonneg (P0186's hWm, hW0) is now provided.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0218.Tests.hup_rec_parL
Problem: The only instance of hup_rec uses the sampled branch with T = 1 and ι = Fin 1, where the conclusion is trivially true (one increment ≤ 1/x < 2·max(1,1/x)·L). The forced-run (unsampled) branch, which uses fRun_eq and the forced good event, is never instantiated. hgF/hfF are discharged by absurd. An instance with ωs c = false would show that the forced-run hypotheses are jointly satisfiable.
Author (round 1): [fixed] Forced-run branch instantiated: Tests.hup_rec_forced and Tests.hup_len_forced with ωs = fun _ => false on parL, discharging hgF via the new Tests.goodV_PL and hfF via P0208's fits_parL. The horizon is still T = 1 (joint satisfiability), and PR.md says so.
Reviewer A (round 1): resolved — Same as A2: the forced branch now has positive controls.
Reviewer B (round 1): resolved — My issue: the forced-run branch now has positive controls (hup_rec_forced, hup_len_forced) showing hgF/hfF jointly satisfiable. These are still at T = 1, which is fine for a satisfiability check and is stated.
Reviewer C (round 1): resolved — Same as A2: the forced branch has positive controls (hup_rec_forced, hup_len_forced) with goodV_PL and fits_parL.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, hup_rec bullet ('P0186's hup, in its exact shape')
Problem: Wording: P0186's hup has a length-only width W (e − E c), while hup_rec's width is widV(Σ_{[E c,e)} rS P c, rmax1, L). The shapes coincide in recD/recAux/U/A0 and in the hypotheses, but not in the width. Using hup_rec as P0186's hup needs the majorization by P0208.widV_le_len (available in the pool). Suggest 'in P0186's shape up to the width, which P0208's widV_le_len bounds by a length-only function'.
Author (round 1): [fixed] PR.md bullet reworded: 'in P0186's shape (recD, recAux, U, A0) EXCEPT the width', with the exact form provided by the new hup_len.
Reviewer A (round 1): resolved — PR.md now says P0186's shape except the width, with the exact form in hup_len.
Reviewer B (round 1): resolved — My wording issue: the description now says P0186's shape EXCEPT the width (RecUp.lean docstring line 139 and PR.md), and names hup_len for the exact form.
Reviewer C (round 1): resolved — PR.md now says the shape is P0186's except the width, and points to hup_len for the exact form. I checked that hup_len's conclusion has W applied to (e − P.E c).

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0218.Tests.hup_rec_parL
Problem: (From step 1, now acknowledged in Limitations.) The only instance of hup_rec is the sampled branch at T = 1, where the conclusion is trivial; the forced-run branch is not instantiated. Coverage point only.
Author (round 1): [fixed] See B2: the forced-run branch now has positive controls (hup_rec_forced, hup_len_forced).
Reviewer A (round 1): resolved — Covered by the new forced-branch tests (see A2).
Reviewer B (round 1): resolved — Same as B2: forced-branch tests added.
Reviewer C (round 1): resolved — Covered by the new forced-branch tests (see A2/B2).

### Issue C1 (reviewer C, severity minor)
Location: RecUp.lean / Pool.P0218.hup_rec (docstring 'P0186's record upper tail hup')
Problem: hup_rec is not literally P0186's hypothesis `hup`. P0186 (cov_cert_mix, bev_cert_mix, RunMix's run bound) needs Σ_{[E c,e)} incrOf(recD c) ≤ Σ ℓ + W(e − E c) with ONE width function W of the record length, nonnegative and monotone (hW0, hWm), uniform over all comparator copies. hup_rec gives the width widV(Σ_{[E c,e)} 1/x_{curT c u}, rmax1(…, E c, e), L), which depends on the copy (through its thread path) and on the interval. A downstream user still has to prove widV(…) ≤ W(e − E c) uniformly in c and monotone in the length (e.g. from P0159/P0171's occupancy bound Σ 1/x_{curT} ≤ |I|·M + c₀ with the maximum over entry threads). That step is neither stated nor proved here. Fix: add a corollary producing P0186's hup for an explicit W (or a W given with the domination hypothesis), or state this gap in the docstring/limitations.
Author (round 1): [fixed] Added hup_len (P0186's hup with one explicit, monotone, nonnegative, copy-uniform W of the record length, under a rate floor) and Wlen_mono_nonneg. hup_rec's docstring now says the width is widV and not P0186's W. The limitation that a thread-aware length-only majorant (occupancy) is not given is stated.
Reviewer A (round 1): resolved — hup_len provides one explicit copy-uniform monotone W. The remaining limitation (W uses the rate floor, not a thread-aware occupancy majorant) is stated, and it is a scope point, not a defect.
Reviewer B (round 1): resolved — Same fix as A1/B1: hup_len gives P0186's hup with an explicit copy-uniform monotone W. The thread-aware majorant is stated as not given.
Reviewer C (round 1): resolved — My issue: hup_len now yields P0186's hup with an explicit monotone, nonnegative, copy-uniform W of the record length (checked: conclusion uses (fun m => 2√(L·m/xmin) + 2L/xmin) (e − P.E c); Wlen_mono_nonneg proves monotone and ≥ 0). That was the missing step. The thread-aware (occupancy) majorant is not given, and the PR says so.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / hup_rec_parL (forced branch)
Problem: The only positive control of hup_rec uses a sampled copy (ωs = true), horizon 1 and a vacuous not-retired premise. The unsampled (forced-run) branch, the novel part of the PR (fRun_eq, PL, forceS/forceF), is never instantiated: hgF/hfF are discharged as absurd. Nothing shows the forced branch's hypotheses jointly satisfiable. A control with ωs c = false on parL (if its GoodV/fits lemmas transfer to PL) would document it.
Author (round 1): [fixed] Forced branch now instantiated: Tests.hup_rec_forced (and hup_len_forced) with ωs c = false on parL, with GoodV for PL parL 0 (Tests.goodV_PL) and fits_parL, so hgF/hfF are shown jointly satisfiable.
Reviewer A (round 1): resolved — Forced branch instantiated (hup_rec_forced, hup_len_forced with goodV_PL).
Reviewer B (round 1): resolved — Forced branch instantiated (hup_rec_forced, hup_len_forced with goodV_PL, fits_parL).
Reviewer C (round 1): resolved — My issue: the unsampled branch is now exercised (hup_rec_forced, hup_len_forced with ωs = false), with hgF from Tests.goodV_PL and hfF from fits_parL.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, hup_rec bullet ('P0186's hup, in its exact shape')
Problem: Wording: the shape is P0186's except the width, which is widV(…) of the copy's thread path and the interval, not a function W(e − E c) of the record length as P0186's hup requires. The conversion is one step via P0208's widV_le_len (stated in the limitations), so this is documentation only: 'in its exact shape, except that the width is widV(…); a length-only W follows from widV_le_len' would be precise.
Author (round 1): [fixed] PR.md wording fixed: shape equal except the width; the exact length-only form is the new hup_len (via P0208's widV_le_len).
Reviewer A (round 1): resolved — Wording fixed in PR.md as suggested.
Reviewer B (round 1): resolved — Wording now says 'except the width' and points to hup_len.
Reviewer C (round 1): resolved — My wording issue: PR.md now states 'in P0186's shape EXCEPT the width' and names hup_len for the exact form.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean / hup_rec_parL (carried over from step 1)
Problem: The unsampled (forced-run) branch of hup_rec, the new part of the PR, has no positive control. Its hypotheses hgF/hfF are never shown jointly satisfiable. The limitations concede this. Test coverage only.
Author (round 1): [fixed] See C2: positive controls for the forced branch added.
Reviewer A (round 1): resolved — See C2.
Reviewer B (round 1): resolved — Same as C2.
Reviewer C (round 1): resolved — Same as C2: forced-branch positive controls added.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and now matches the description. hup_rec gives P0186's record upper tail in widV form, for the actual run (sampled copies) and for forced runs identified as P0194 processes with layout lastLay c (unsampled copies). hup_len gives P0186's exact length-only form under a rate floor, with W monotone and nonnegative. The union bound is right because the forced runs share the actual coin law. Both branches have positive controls. The remaining limitations (rate-floor W, no-overflow hypothesis, T = 1 tests) are stated.
- Reviewer B: accept — The Lean correctly proves the record upper tail for Design Z's per-thread process, for sampled copies (actual run) and unsampled copies (forced runs, identified by fRun_eq as P0194 processes with layout lastLay c and the same coin law). It gives the interval widV form (hup_rec) and P0186's exact length-only form under a rate floor (hup_len, with Wlen_mono_nonneg for hWm/hW0). A union bound covers all the good events. Every issue was minor and is fixed by the revision, which I checked in RecUp.lean and Tests.lean. Limitations are stated: no-overflow is a hypothesis, the bits are fixed, the horizon is T, and the rate-floor W is coarse.
- Reviewer C: accept — The statements are correct and mean what the revised description says. hup_rec is the record upper tail in widV form for sampled copies (actual run) and unsampled copies (forced runs identified with P0194 processes of layout lastLay c via fRun_eq, same coin law via wgt_PL). The new hup_len gives P0186's hup in its exact length-only form with an explicit copy-uniform, monotone, nonnegative W under a rate floor. prob_not_goodRec is a correct union bound. All issues were minor and are fixed on the current revision; no evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands