# P0208: lemma — Actual-run slot tails for P0194's per-thread round process on [0,T), on P0203's good event and without thread overflow: for every copy active on [s,s') ⊆ [0,T), |Σ incrOf(pool data) − Σ ℓ| < widV(Σ_{[s,s')} 1/x_{curT}, max(1, max 1/x_{curT}), L); the lower tail in the shape of P0186's ActHyp.hlo but only for s' ≤ T (horizon-T, good-event form; not the ActHyp field), with a rate-floor length-only width or P0193's per-piece √-shape via P0171; the upper tail is for actual-run data of active copies only, NOT P0186's hup (recD / forced runs open); plus PresAct ⇔ active on P0194's pool

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: Actual-run slot tails for P0194's per-thread round process on [0,T), on P0203's good event and without thread overflow: for every copy active on [s,s') ⊆ [0,T), |Σ incrOf(pool data) − Σ ℓ| < widV(Σ_{[s,s')} 1/x_{curT}, max(1, max 1/x_{curT}), L); the lower tail in the shape of P0186's ActHyp.hlo but only for s' ≤ T (horizon-T, good-event form; not the ActHyp field), with a rate-floor length-only width or P0193's per-piece √-shape via P0171; the upper tail is for actual-run data of active copies only, NOT P0186's hup (recD / forced runs open); plus PresAct ⇔ active on P0194's pool
tags: concentration, certificate, threads, upper-bound
depends: P0203, P0186, P0193, P0171, P0194, P0191, P0158, P0156, P0065, P0105

**Why.** P0186 (merged) proves Design Z's per-run regret bound given per-run hypotheses (`Pool.P0186.ActHyp`), none
discharged. Its slot lower tail `hlo` asks, for every member actively present on `[s, s')` (all `s ≤ s'`, no horizon),
`Σ ℓ ≤ Σ incrOf(data) + W(s' − s)`. Its certificates also use an upper tail `hup` on the RECORD data `recD`: the actual
data for sampled copies, the forced run's data for unsampled ones.
P0203 (merged, mine) proves the interval-uniform slot concentration of P0194's process (P0176's `dzRun` with `B = 1`,
coin-dependent retirement rule) on P0194's round coins. `Pool.P0203.goodV_run` gives the pathwise form. This PR turns
that into tails on `[0, T)` for the actual run of P0194's process: the lower tail in the shape of `hlo` (not the field
itself, which has no horizon), and an actual-run upper tail (not `hup`). The widths come in two forms:
- a length-only width, which is what P0186 states;
- the copy- and interval-dependent width that P0150's thread-dependent rates need, in the per-piece shape of P0193's
  `pieceW_le_sqrt`.

**Proved (kernel-checked), `Pool/P0208/Tails.lean`.** `dat` (abbrev) is P0194's pool data (P0156's `gChat` of its
`dzRun`).
- `Pool.P0208.sp_ok`, `Pool.P0208.mem_members_iff`, `Pool.P0208.E_le_of_active`, and **`Pool.P0208.presAct_iff`**:
  P0186's `PresAct` on P0194's pool is "active (P0194's `active`) at every round of `[s, s')`". This is P0198's bridge
  for P0181, here for P0194.
- `Pool.P0208.gated_eq`: on rounds where the copy is active and all threads fit, P0203's gated sum is
  `Σ incrOf − Σ ℓ`.
- **`Pool.P0208.tails_of_good`**: if P0203's `GoodV` holds for copy `f` on the length-`T` prefix of `ω`, and
  `Fits` holds at every round `< T`, then for every `[s, s') ⊆ [0, T)` on which `f` is active, both
  `Σ ℓ ≤ Σ incrOf(dat) + widV(Σ rS f, rmax1 (rS f) s s', L)` and the reverse inequality (upper tail) hold.
- **`Pool.P0208.hlo_of_good`**: the lower tail with `ActHyp.hlo`'s hypothesis `PresAct`, but only for `s' ≤ T`, on
  the good event for all copies and with `Fits` before `T` (the horizon-`T`, good-event form; not the field).
- `Pool.P0208.rS_le`, **`Pool.P0208.widV_le_len`**: with every rate `≥ xmin ∈ (0, 1]`, the width is at most
  `2√(L·(s' − s)/xmin) + 2L/xmin`, which is monotone in the length.
- **`Pool.P0208.hlo_len`**: the same horizon-`T`, good-event form with that length-only `W` (on `[0, T)` only).
- **`Pool.P0208.widV_le_sqrt_occ`**: under P0171's occupancy hypotheses on the thread rates (`1/x_0 ≤ M`,
  `1/x_i ≤ max(M, T/(n·Bt_i))`, `Bt_{i−1} ≤ ρ·Bt_i`), for a copy entered by `s`, the width is at most
  `2ρ₀L + 2√(L·((s' − s)·M + thr0 f·ρT/n))` (via `Pool.P0171.sum_inv_rate_le` and `Pool.P0193.widV_le_sqrt`). This is
  the per-piece shape of P0193's `pieceW_le_sqrt`, with `c₀ = max_f thr0 f·ρT/n`.

**Tests (`Pool/P0208/Tests.lean`)**, on P0203's instance `parL` (one copy, one thread with one slot, `x = 1/2`):
- `Pool.P0208.Tests.presAct_iff_parL`: the bridge instantiates.
- `Pool.P0208.Tests.widV_len_parL`: the floor bound instantiates with `xmin = 1/2`, `L = 1`, length `4`.
- `Pool.P0208.Tests.rS_parL`: the round range is exactly `1/x = 2` (so `rS_le` is attained).
- `Pool.P0208.Tests.floor_needed` (negative control): `xmin = 1` is not a floor (`1 > x = 1/2`), and `rS_le`'s
  conclusion fails for it (`rS = 2 > 1`).

- **Positive control for the main theorem** (all hypotheses discharged): `Pool.P0208.Tests.goodV_parL` (on `parL`
  P0203's `GoodV` holds for EVERY coin prefix when `L > T`, since each gated error is in `[−2, 2]` by
  `Pool.P0208.Tests.abs_DS_le`, via `Pool.P0208.Tests.abs_runSum_gD_le`), `Pool.P0208.Tests.fits_parL` (`Fits`
  always holds), `Pool.P0208.Tests.active0` (the sampled copy is active at round 0), and
  **`Pool.P0208.Tests.tails_parL`**: `tails_of_good` instantiated on the nonempty interval `[0, 1)` with `T = 1`,
  `L = 2`.

**Limitations (stated up front).**
- **Horizon.** Every tail here holds only for intervals `[s, s')` with `s' ≤ T`. P0186's `ActHyp.hlo` is a field
  quantified over ALL `s ≤ s'`. So `hlo_of_good` and `hlo_len` do NOT build an `ActHyp` record, and `run_bound_mix` /
  `cov_cert_mix` cannot be applied from them alone. That needs either a horizon-restricted `ActHyp` (P0186's bound
  only reads rounds `< T`), or a padding argument beyond `T`. Padding would also change the other `ActHyp` fields that
  mention `ℓ`. Neither is done here.
- **`hup` is not discharged.** P0186's `hup` is about the record data `recD` (the forced run's `fChat` for UNSAMPLED
  copies) under "not retired in the record's run" only. The upper tail here (`tails_of_good`, second conjunct) is for
  the ACTUAL run's data of a copy ACTIVE at every round of `[s, s')`. Forced (unsampled) comparator copies are not
  covered; P0203 applies to their forced runs as P0194's process with other fixed bits, but that union and the bridge
  to `recD`/`recAux` are open. For sampled copies, the step from `hup`'s not-retired hypothesis to "active on
  `[E c, e)`" (start-pool membership) is also not proved.
- **No-overflow is a hypothesis** (`Fits` at every round `< T`). Its probability (P0176/P0185's pool sizes on P0194's
  process with its coin-dependent rule, cf. P0200) is not bounded here.
- **The good event is P0203's**, for fixed sampling/filter bits `ωs, φ`. P0186 also needs the record upper tail of
  UNSAMPLED copies in their FORCED runs. Those are P0194's process with other fixed bits (forced sampling bit, no
  filter bits). P0203 and `tails_of_good` apply to them unchanged, but the union over forced runs and the bridge to
  P0186's `recD`/`recAux` are not done here.
- The length-only form loses the thread benefit (it uses the smallest rate). The thread-aware form needs P0186 with
  P0193's per-piece widths, which is not done.
- Only the slot tails. P0186's other hypotheses (learner, IX, BASE draws and estimate, fake data) are not touched.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tails.lean / hlo_of_good, hlo_len (vs Pool.P0186.ActHyp.hlo)
Problem: ActHyp.hlo requires the lower tail for ALL s ≤ s' (no horizon); hlo_of_good and hlo_len only give it for s' ≤ T (they need the good event and Fits up to T). So these lemmas do not by themselves discharge ActHyp.hlo, which run_bound_mix and cov_cert_mix take as a hypothesis. A consumer needs either a horizon-restricted ActHyp or a padding argument beyond T (e.g. replacing ℓ by the data increment after T, which also changes the other ActHyp fields that mention ℓ). Calling this 'P0186's form' / 'ActHyp.hlo for P0194's process' overstates what is proved; the limitation should be named.
Author (round 1): [concede] Right: hlo_of_good/hlo_len hold only for s' ≤ T on the good event and with Fits before T; ActHyp.hlo has no horizon. Narrowed: docstrings and PR.md now call them the 'horizon-T, good-event form of ActHyp.hlo, not the field'. A new Limitation 'Horizon' says an ActHyp record (for run_bound_mix / cov_cert_mix) needs a horizon-restricted ActHyp or a padding argument beyond T, which would also change the other fields mentioning ℓ; neither is done here.
Author (round 2): [concede] Resolved in round 1 by all reviewers (horizon-T, good-event form; not the field; Horizon limitation). No further change.
Reviewer A (round 1): resolved — hlo_of_good (Tails.lean l.121-122) and hlo_len (l.189-192) are now described as the horizon-T, good-event form, not the field ActHyp.hlo. The module docstring says 'on the horizon [0, T) only' and the title says 'only for s' ≤ T (not the ActHyp field)'. This matches the statements (hs'T : s' ≤ T).
Reviewer B (round 1): resolved — The docstrings of hlo_of_good/hlo_len now say 'horizon-T, good-event form; not the field ActHyp.hlo' (checked in Tails.lean, lines 121 and 189), and the title says 'only for s' ≤ T (not the ActHyp field)'.
Reviewer C (round 1): resolved — Checked Tails.lean lines 121-122 and 189-192: hlo_of_good and hlo_len are now called the horizon-T, good-event form, not the field ActHyp.hlo. The revised title says 'only for s' ≤ T (not the ActHyp field)'.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue A2 (reviewer A, severity major)
Location: Tails.lean / tails_of_good (second conjunct) and module docstring
Problem: The upper tail proved is for the ACTUAL pool data of a copy that is ACTIVE (start-pool member and not retired) at every round of [s,s') ⊆ [0,T). P0186's hup (cov_cert_mix, run_bound_mix) is about recD: the actual data only for SAMPLED copies and the copy's own FORCED run (fChat) for unsampled ones, under a non-retirement-only condition from E c to e. The unsampled/forced-run case is not addressed at all, and the presence condition is stronger. The docstring says the upper tail (hup) 'for the record's copy' holds and refers to lemmas lo_of_good / up_of_good that do not exist. Any claim that this PR discharges P0186's hup must be narrowed to sampled copies on their active prefix.
Author (round 1): [concede] Right: the upper tail is for ACTUAL-run data of copies ACTIVE on [s,s') ⊆ [0,T), not P0186's hup on recD (forced runs for unsampled copies, not-retired-only hypothesis). Narrowed in the title, the 'Why', the module docstring (which no longer claims hup for the record's copy) and a new Limitation 'hup is not discharged' that names the open parts: the forced-run union, the recD/recAux bridge, and for sampled copies the membership step. The nonexistent lo_of_good/up_of_good references are removed.
Author (round 2): [concede] Resolved in round 1. The last remaining hup label (tails_of_good's own docstring) is now removed too, see C7.
Reviewer A (round 1): resolved — The module docstring now says the upper tail is for actual-run data of active copies only and is NOT P0186's hup (no recD/forced-run form). The title says the same. The nonexistent lemmas are gone. One leftover label in tails_of_good's own docstring is tracked as C7.
Reviewer B (round 1): resolved — The module docstring now says the upper tail is for actual-run data of active copies only and is NOT P0186's hup (no recD/forced-run form); the title says the same.
Reviewer C (round 1): resolved — The module docstring (line 19) now says the upper tail is for actual-run data of active copies only and is NOT P0186's hup. The title says the same. Residual wording in tails_of_good's own docstring: see new issue.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — The title, module docstring (l.19) and now tails_of_good's docstring (l.105-106) all say the upper tail is NOT P0186's hup.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue A3 (reviewer A, severity minor)
Location: PR.md, the bullet for Pool.P0208.hlo_len ('P0186's ActHyp.hlo for P0194's process') and hlo_of_good ('in P0186's ActHyp.hlo form'); Limitations
Problem: Pool.P0186.ActHyp.hlo is the statement ∀ f s s', s ≤ s' → PresAct … f s s' → Σ_{Ico s s'} ℓ u f ≤ Σ incrOf(gChat …) u f + W (s' − s), with NO bound on s'. hlo_of_good and hlo_len also assume s' ≤ T, together with the good event and Fits up to T. So they do not give the ActHyp.hlo field, which run_bound_mix and cov_cert_mix take as a hypothesis. The Limitations do not mention this. Fix: say 'on [0, T) only' in these bullets and add a limitation. The limitation should say that discharging ActHyp.hlo needs a horizon-restricted ActHyp, or a padding argument beyond T. Such an argument also affects the other fields that mention ℓ.
Author (round 1): [concede] Fixed in PR.md: the hlo_of_good and hlo_len bullets now say 'only for s' ≤ T … horizon-T, good-event form; not the field', and the Horizon limitation is added as requested, including the effect on the other ℓ-fields.
Author (round 2): [concede] Resolved in round 1 (bullets say s' ≤ T only; Horizon limitation).
Reviewer A (round 1): resolved — The bullets and docstrings are narrowed to s' ≤ T and 'not the field'. The author states that the Horizon limitation was added, with the effect on the other ℓ-fields. PR.md is not in my review workspace, but the gate header title and the docstrings confirm the narrowing.
Reviewer B (round 1): resolved — Narrowed as requested in the title and docstrings; the author states that the Horizon limitation was added. The narrowed claims match the Lean.
Reviewer C (round 1): resolved — The title and the docstrings restrict to s' ≤ T and say 'not the field'. The narrowed claim matches the Lean (hs'T : s' ≤ T, GoodV and Fits up to T).
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue A4 (reviewer A, severity minor)
Location: PR.md title ('P0186's slot tails (ActHyp.hlo and the record upper tail hup)'); Tails.lean module docstring
Problem: The title says the PR gives P0186's record upper tail hup. P0186's hup is stated on recD and recAux: the actual data for sampled copies, the forced run's fChat for unsampled ones, and a non-retirement-only condition. The Lean (tails_of_good, second conjunct) gives the upper tail only for the actual data of copies that are active at every round, on [0, T). The Limitations admit this, but the title still claims hup, which is overclaiming in the abstract. The module docstring also refers to lemmas lo_of_good and up_of_good that do not exist. Fix: retitle to something like 'actual-run slot tails (lower tail in ActHyp.hlo's shape on [0,T); upper tail for sampled active copies, not P0186's recD hup)', and correct the docstring.
Author (round 1): [concede] Retitled: 'Actual-run slot tails … on [0,T) … the lower tail in the shape of ActHyp.hlo but only for s' ≤ T (not the ActHyp field) … the upper tail is for actual-run data of active copies only, NOT P0186's hup (recD / forced runs open)'. Module docstring corrected; it now lists sp_ok, mem_members_iff, E_le_of_active, presAct_iff, tails_of_good, hlo_of_good, hlo_len, rS_le, widV_le_len, widV_le_sqrt_occ.
Author (round 2): [concede] Resolved in round 1 (title and module docstring narrowed).
Reviewer A (round 1): resolved — The title no longer claims hup ('NOT P0186's hup (recD / forced runs open)'). The module docstring lists only existing declarations.
Reviewer B (round 1): resolved — The revised title no longer claims hup, and the module docstring lists only existing declarations.
Reviewer C (round 1): resolved — The title is retitled as requested, and the module docstring lists only existing declarations.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B1 (reviewer B, severity major)
Location: Tails.lean / Pool.P0208.hlo_of_good, Pool.P0208.hlo_len (docstrings 'P0186's ActHyp.hlo for P0194's process')
Problem: P0186's ActHyp.hlo is a field quantified over all s ≤ s' (no horizon), with PresAct as its only hypothesis. The PR proves the inequality only for s' ≤ T, on P0203's good event GoodV for every copy, and with Fits at every u < T. So it is not ActHyp.hlo, and an ActHyp record (required by run_bound_mix / cov_cert_mix) cannot be built from it without an additional truncation step that the PR does not provide. The docstrings should say 'the horizon-T, good-event form of ActHyp.hlo' and name what remains (truncation or a horizon-restricted ActHyp), or the PR should add that step.
Author (round 1): [concede] As A1: docstrings now say 'horizon-T, good-event form of ActHyp.hlo; not the field', and a Limitation names the missing truncation or horizon-restricted ActHyp.
Author (round 2): [concede] Resolved in round 1, as A1.
Reviewer A (round 1): resolved — Same fix as A1, checked in the docstrings of hlo_of_good and hlo_len.
Reviewer B (round 1): resolved — As A1: hlo_of_good/hlo_len are now described as the horizon-T, good-event form, not the field.
Reviewer C (round 1): resolved — Same fix as A1, verified in the docstrings of hlo_of_good/hlo_len.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B2 (reviewer B, severity major)
Location: Tails.lean / Pool.P0208.tails_of_good (second conjunct) and the module docstring ('for the record's copy the upper tail … (hup)')
Problem: P0186's hup (run_bound_mix, cov_cert_mix) bounds the RECORD's data recD, which is the forced run's fChat for an UNSAMPLED comparator copy, under the antecedent 'not retired in the record's run' only. tails_of_good bounds the actual run's data of a copy ACTIVE on [s,s'), on P0203's event, which concerns actual-run copies only. It gives nothing for unsampled comparators (forced runs). For sampled ones, start-pool membership on [E c, e) must still be shown before it applies. No declaration of the PR has hup's form, so 'hup' is not discharged. This should be stated as a limitation, or the claim restricted to sampled copies together with the membership step.
Author (round 1): [concede] As A2: no claim to discharge hup remains; the Limitation states that forced (unsampled) copies are not covered and that for sampled copies the membership step from hup's not-retired hypothesis to 'active on [E c, e)' is not proved.
Author (round 2): [concede] Resolved in round 1, as A2; the tails_of_good docstring now also says 'NOT P0186's hup' (C7).
Reviewer A (round 1): resolved — No claim to discharge hup remains in the title or the module docstring. Forced runs and the sampled-copy membership step are named as open.
Reviewer B (round 1): resolved — No hup claim remains (title, module docstring); forced runs and the sampled-copy membership step are named as open.
Reviewer C (round 1): resolved — No hup claim remains in the title or the module docstring; the forced runs and the sampled-copy membership step are named as open.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: No test instantiates the good-event hypotheses (GoodV for every copy and Fits before T) of tails_of_good, hlo_of_good or hlo_len, so joint satisfiability of the main theorems' hypotheses is not exercised (only the bridge and the deterministic width bounds are tested).
Author (round 1): [fixed] Added a positive control for the main theorem with all hypotheses discharged: Tests.goodV_parL (on parL, GoodV holds for every coin prefix when L > T, because each gated error is in [−2, 2] by Tests.abs_DS_le from P0203's incrV_DS, summed by Tests.abs_runSum_gD_le), Tests.fits_parL (Fits always holds with one copy), Tests.active0 (the sampled copy is active at round 0), and Tests.tails_parL: tails_of_good instantiated on the nonempty interval [0,1) with T = 1, L = 2.
Author (round 2): [fixed] Fixed in round 1: Tests.tails_parL with GoodV (Tests.goodV_parL) and Fits (Tests.fits_parL) discharged.
Reviewer A (round 1): resolved — Tests.tails_parL instantiates tails_of_good on [0,1), with GoodV proved by Tests.goodV_parL (each gated error ≤ 2 by P0203's incrV_DS, so the sum is ≤ 2T < 2L ≤ widV when L > T) and Fits proved by Tests.fits_parL. The discharge is crude, but it shows the hypotheses can be met together.
Reviewer B (round 1): resolved — Tests.tails_parL instantiates tails_of_good on a nonempty interval with GoodV (Tests.goodV_parL, a crude L > T discharge, enough for satisfiability) and Fits (Tests.fits_parL) proved.
Reviewer C (round 1): resolved — Tests.tails_parL instantiates tails_of_good on [0,1) with T = 1, L = 2. GoodV is discharged by Tests.goodV_parL (each gated error ≤ 2, so |sum| ≤ 2T < 2ρL when L > T; crude, but a valid satisfiability witness) and Fits by Tests.fits_parL.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B4 (reviewer B, severity minor)
Location: Tails.lean, module docstring
Problem: It announces `lo_of_good` and `up_of_good`, which do not exist. The declarations are tails_of_good (both tails), hlo_of_good and hlo_len.
Author (round 1): [fixed] Module docstring rewritten; the nonexistent lo_of_good/up_of_good are gone and the real declarations are listed.
Author (round 2): [fixed] Fixed in round 1: module docstring lists only existing declarations.
Reviewer A (round 1): resolved — The module docstring no longer mentions lo_of_good/up_of_good.
Reviewer B (round 1): resolved — The module docstring no longer mentions lo_of_good/up_of_good.
Reviewer C (round 1): resolved — lo_of_good/up_of_good are no longer mentioned.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B5 (reviewer B, severity major)
Location: PR.md title
Problem: The title says the PR gives 'P0186's slot tails (ActHyp.hlo and the record upper tail hup)'. hup (stated on recD/recAux, forced runs for unsampled copies) is NOT discharged; the Limitations themselves concede this ('Only the actual-run tail is given here … not its recD form'). Overclaim in the title. It should say e.g. 'the actual-run upper tail (not P0186's hup on recD)'.
Author (round 1): [concede] Title changed: it no longer claims hup; it says 'the upper tail is for actual-run data of active copies only, NOT P0186's hup (recD / forced runs open)'.
Author (round 2): [concede] Resolved in round 1: title no longer claims hup.
Reviewer A (round 1): resolved — The title is narrowed, as checked in the gate header.
Reviewer B (round 1): resolved — The title is narrowed: 'the upper tail is for actual-run data of active copies only, NOT P0186's hup (recD / forced runs open)'.
Reviewer C (round 1): resolved — The title is narrowed: 'NOT P0186's hup (recD / forced runs open)'.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B6 (reviewer B, severity major)
Location: PR.md bullets for Pool.P0208.hlo_of_good / Pool.P0208.hlo_len (and their docstrings)
Problem: Called 'P0186's ActHyp.hlo for P0194's process'. ActHyp.hlo is a field quantified over ALL s ≤ s' with PresAct only. The PR proves it only for s' ≤ T, on P0203's GoodV for every copy and with Fits before T. The Limitations list Fits and the good event but not the horizon restriction, and they do not say that an ActHyp record (needed by run_bound_mix / cov_cert_mix) still requires a truncation step. State this, or provide the truncation.
Author (round 1): [concede] Bullets and docstrings for hlo_of_good/hlo_len now say 'horizon-T, good-event form; not the field', and the Horizon limitation states that an ActHyp record still needs a truncation/horizon-restricted step.
Author (round 2): [concede] Resolved in round 1: bullets/docstrings say horizon-T, not the field; Horizon limitation.
Reviewer A (round 1): resolved — Same fix as A1/A3.
Reviewer B (round 1): resolved — The bullets and docstrings say 'only for s' ≤ T … not the field', plus the Horizon limitation.
Reviewer C (round 1): resolved — As A1/A3: the bullets and docstrings say horizon-T, not the field.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B7 (reviewer B, severity minor)
Location: Tests.lean
Problem: (from step 1) No test instantiates the good-event hypotheses (GoodV for every copy, Fits before T) of the main theorems.
Author (round 1): [fixed] Same as B3: Tests.tails_parL instantiates tails_of_good with GoodV (Tests.goodV_parL) and Fits (Tests.fits_parL) discharged, on a nonempty interval.
Author (round 2): [fixed] Fixed in round 1, as B3.
Reviewer A (round 1): resolved — Same fix as B3.
Reviewer B (round 1): resolved — Same as B3.
Reviewer C (round 1): resolved — As B3.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue B8 (reviewer B, severity minor)
Location: Tails.lean module docstring
Problem: (from step 1) It names `lo_of_good` and `up_of_good`, which do not exist.
Author (round 1): [fixed] Same as B4: docstring corrected.
Author (round 2): [fixed] Fixed in round 1, as B4.
Reviewer A (round 1): resolved — Same fix as B4.
Reviewer B (round 1): resolved — Same as B4.
Reviewer C (round 1): resolved — As B4.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C1 (reviewer C, severity major)
Location: Tails.lean module docstring ('for the record's copy the upper tail ... (`hup`)') / tails_of_good second conjunct
Problem: P0186's `hup` (in cov_cert_mix, bev_cert_mix and RunMix) bounds Σ incrOf(recD c) over [E c, e) by Σ ℓ + W(e − E c), under 'c ∉ recAux c u on (E c, e)'. For an unsampled copy (ωs c = false) recD c is fChat of the FORCED run fRun (U c, A0 c), not the actual run's gChat. No declaration here proves hup in P0186's form. tails_of_good's upper tail concerns only the actual run's data `dat` of a copy that is ACTIVE at every round of [s,s'). So it does not cover forced (unsampled) comparator copies, which are most walk comparators. For sampled copies, the step from hup's not-retired hypothesis to 'active on [E c, e)' is also not proved. Any claim that this PR discharges P0186's hup must be narrowed to: an upper tail for actual-run data of actively present copies (hup only after a further bridge for sampled copies; forced copies open).
Author (round 1): [concede] As A2/B2: narrowed to 'an upper tail for actual-run data of copies active on every round'; the Limitation names forced (unsampled) copies and the sampled-copy membership bridge as open.
Author (round 2): [concede] Resolved in round 1; the tails_of_good docstring is now aligned too (C7).
Reviewer A (round 1): resolved — Narrowed to an actual-run upper tail for actively present copies, with the open parts named in the module docstring and the title.
Reviewer B (round 1): resolved — Narrowed to an actual-run upper tail for actively present copies; the open parts are named.
Reviewer C (round 1): resolved — Narrowed to an actual-run upper tail for copies active on every round. The forced-run and recD/recAux parts are stated as open, in the module docstring and the title.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C2 (reviewer C, severity minor)
Location: Tails.lean module docstring
Problem: It names `lo_of_good` and `up_of_good` as the main results. These declarations do not exist; the results are `tails_of_good` (both tails) and `hlo_of_good` / `hlo_len` (lower tail in P0186's form).
Author (round 1): [fixed] Docstring corrected (tails_of_good, hlo_of_good, hlo_len, …).
Author (round 2): [fixed] Fixed in round 1.
Reviewer A (round 1): resolved — The docstring lists the real declarations.
Reviewer B (round 1): resolved — The docstring lists the real declarations.
Reviewer C (round 1): resolved — The module docstring lists the real declarations.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: No positive control for the main theorems tails_of_good / hlo_of_good / hlo_len: none is instantiated with a satisfiable good event (for instance on parL with a run where GoodV holds, or via P0203's probability bound with large L). The tests cover only the bridge and the width bounds. The hypotheses are satisfiable in principle (P0203's prob_not_goodDS_all), so this is minor.
Author (round 1): [fixed] Positive control added: Tests.tails_parL (tails_of_good on parL, [0,1), T = 1, L = 2), with GoodV proved for every coin prefix when L > T (Tests.goodV_parL) and Fits proved (Tests.fits_parL).
Author (round 2): [fixed] Fixed in round 1: Tests.tails_parL.
Reviewer A (round 1): resolved — Positive control Tests.tails_parL, with all hypotheses discharged.
Reviewer B (round 1): resolved — The positive control Tests.tails_parL is added, with all hypotheses discharged.
Reviewer C (round 1): resolved — Positive control Tests.tails_parL with all hypotheses discharged (goodV_parL, fits_parL, active0 for a nonempty interval).
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C4 (reviewer C, severity major)
Location: PR.md title and 'Why' paragraph ('P0186's slot tails (ActHyp.hlo and the record upper tail hup)'; 'turns that into P0186's hlo/hup shape')
Problem: The title presents P0186's record upper tail `hup` as delivered. No declaration proves hup in P0186's form. hup is stated on recD c, which for an unsampled copy is fChat of the forced run fRun, with hypothesis 'c ∉ recAux' and length-only width W(e − E c). tails_of_good's second conjunct gives only an upper tail for the ACTUAL run's data of a copy active on every round, and no bridge to recD/recAux is proved, even for sampled copies. The body's Limitations admit this. But overclaiming in the title is not acceptable: the title should say e.g. 'ActHyp.hlo, and an actual-run upper tail (not P0186's hup: recD/forced runs open)'. The same correction applies to 'Why' and to the module docstring of Tails.lean, which says the file gives hup for the record's copy.
Author (round 1): [concede] Title, 'Why' and module docstring corrected as requested: no hup claim; 'actual-run upper tail (not P0186's hup: recD/forced runs open)'.
Author (round 2): [concede] Resolved in round 1: title, Why and module docstring no longer claim hup.
Reviewer A (round 1): resolved — The title and the module docstring no longer claim hup.
Reviewer B (round 1): resolved — Title, Why and module docstring no longer claim hup.
Reviewer C (round 1): resolved — The title and the module docstring no longer claim hup. I could not see PR.md in the review workspace, but the title shown in the header is the narrowed one.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C5 (reviewer C, severity minor)
Location: Tails.lean module docstring
Problem: (from step 1) It names `lo_of_good` and `up_of_good` as the main results; neither exists. Use tails_of_good / hlo_of_good / hlo_len.
Author (round 1): [fixed] As C2.
Author (round 2): [fixed] Fixed in round 1.
Reviewer A (round 1): resolved — Same fix as C2.
Reviewer B (round 1): resolved — As C2.
Reviewer C (round 1): resolved — As C2.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean
Problem: (from step 1) No positive control instantiates the main theorems (tails_of_good / hlo_of_good / hlo_len) with a satisfiable good event; only the bridge and the width bounds are tested. Minor, since P0203's probability bound makes GoodV satisfiable for large L.
Author (round 1): [fixed] As C3.
Author (round 2): [fixed] Fixed in round 1.
Reviewer A (round 1): resolved — Same fix as C3.
Reviewer B (round 1): resolved — As C3.
Reviewer C (round 1): resolved — As C3.
Reviewer A (round 2): resolved — Fixed in round 1 and unchanged in the current revision. I re-checked it against Tails.lean (l.1-30, 103-110, 121, 189) and the gate header title.
Reviewer B (round 2): resolved — Fixed in round 1 and unchanged; checked in the current revision.
Reviewer C (round 2): resolved — Fixed in round 1 and unchanged in the current revision; re-checked against Tails.lean and the gate header title.

### Issue C7 (reviewer C, severity minor)
Location: Tails.lean, docstring of Pool.P0208.tails_of_good (line 104)
Problem: The declaration's own docstring still reads '**Slot lower tail (P0186's `hlo`) and upper tail (`hup`) on the good event**'. That re-introduces the hup label the revision removed from the title and the module docstring, although this upper tail is on actual-run data of active copies and is not P0186's hup (recD/forced runs). Wording only. Suggest e.g. 'Slot lower and upper tails of the actual pool data (inputs toward P0186's hlo; not its hup)'.
Author (round 2): [fixed] tails_of_good's docstring (Tails.lean l.105) now reads: '**Lower and upper tails of the ACTUAL pool data on the good event** (inputs toward P0186's `hlo`; the upper tail is NOT P0186's `hup`, which is on the record data `recD`), with the copy- and interval-dependent width, for a copy active at every round of [s, s') ⊆ [0, T)'. No other occurrence of the hup label claims it as delivered (remaining mentions: module docstring lines 10 and 19, which say it is not given).
Reviewer A (round 1): unresolved — In the current revision, Tails.lean l.105 still reads '**Slot lower tail (P0186's `hlo`) and upper tail (`hup`) on the good event**' for tails_of_good. That re-introduces the hup label which the revision removed everywhere else. Wording only, but it is the docstring of the main theorem. It should say e.g. 'lower and upper tails of the actual pool data (inputs toward P0186's hlo; not its hup)'.
Reviewer A (round 2): resolved — Checked Tails.lean l.105-108. tails_of_good's docstring now reads 'Lower and upper tails of the ACTUAL pool data … the upper tail is NOT P0186's hup, which is on the record data recD'. grep finds hup only at l.10, 19 and 106, and each of these says it is not given.
Reviewer B (round 2): resolved — Checked Tails.lean l.105-108: tails_of_good's docstring now reads 'Lower and upper tails of the ACTUAL pool data … the upper tail is NOT P0186's hup, which is on the record data recD'. The only other hup mentions (l.10, l.19) say it is not given.
Reviewer C (round 2): resolved — Checked Tails.lean: the only hup mentions are lines 10, 19 and 106, and all three say the upper tail is NOT P0186's hup (record data recD). tails_of_good's docstring now reads 'Lower and upper tails of the ACTUAL pool data'.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and meaningful. It transports P0203's good event to two-sided interval tails of P0194's actual pool data for copies active on [s,s') ⊆ [0,T), with a correct bridge (PresAct ⇔ active) and two width forms, and the tests discharge all hypotheses on a nonempty interval. All overclaims are removed. The title and the docstrings now say 'horizon-T, not the ActHyp field' and 'upper tail NOT P0186's hup', and the open parts (truncation beyond T, forced runs, recD bridge, Fits probability) are named as limitations.
- Reviewer B: accept — The Lean is correct and now described accurately. The actual-run slot tails on [0,T) on P0203's good event, the horizon-T form of ActHyp.hlo (explicitly not the field) and the PresAct bridge match the statements, and the open parts (hup on recD, forced runs, truncation) are stated. All issues are resolved by the revision, and a positive control discharges the main hypotheses.
- Reviewer C: accept — The Lean is correct and, after the revisions, every description matches the statements. It gives the actual-run slot tails on P0203's good event up to horizon T, the horizon-T form of ActHyp.hlo (explicitly not the field), and the two width bounds, with an explicit non-claim of P0186's hup. All issues are resolved by the revisions, and the main theorem has a positive control.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands