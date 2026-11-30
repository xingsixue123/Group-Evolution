# P0203: lemma — Slot-data concentration for P0194's round-level per-thread process (P0191 on P0194's ROUND coins, with a coin-dependent retirement rule): with probability ≥ 1 − |ι|·2(T+1)²e^{−L} over P0194's round-coin law wR, for every copy and every interval [a,b) ⊆ [0,T), the sum over rounds where the copy is active (and all threads fit) of (slot estimate − loss) is < 2√(L·Σ_{[a,b)} 1/x_{curT}) + 2·max(1, max_{[a,b)} 1/x_{curT})·L in absolute value; the slot estimate is identified with the pool's data increment; P0166's C7 slot input for P0194

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Slot-data concentration for P0194's round-level per-thread process (P0191 on P0194's ROUND coins, with a coin-dependent retirement rule): with probability ≥ 1 − |ι|·2(T+1)²e^{−L} over P0194's round-coin law wR, for every copy and every interval [a,b) ⊆ [0,T), the sum over rounds where the copy is active (and all threads fit) of (slot estimate − loss) is < 2√(L·Σ_{[a,b)} 1/x_{curT}) + 2·max(1, max_{[a,b)} 1/x_{curT})·L in absolute value; the slot estimate is identified with the pool's data increment; P0166's C7 slot input for P0194
tags: concentration, threads, process, upper-bound
depends: P0194, P0191, P0158, P0176, P0156, P0065, P0095, P0092

**Why.** P0194 (merged) is the round-level process on P0176's per-thread pool `dzRun`, with units = rounds (`B = 1`).
Its round coins are `RC P = kind × ALG draw × BASE's coins`, with law `wR`. Its retirement rule `rhD` reads BASE's
estimate `B̂`, which depends on the coins. P0191's concentration is stated over P0191's own unit coins, for a FIXED
retirement rule (P0194's limitations name this). This PR proves the slot-data concentration directly on P0194's round
coins. The gate is read from the coin prefix, so the coin-dependent rule `rhD` is covered. Through `goodV_run` (below), the
good event bounds the interval sums of the actual pool data of a full coin sequence on the rounds where the copy is
active and all threads fit. These are the inputs from which P0186's slot tails (`hlo`, `hup`) on P0194's process can
be derived; that derivation (restricting to records on which the copy is active, adding the no-overflow event, and
P0186's interface) is not done here.

**Proved (kernel-checked), `Pool/P0203/DSlot.lean`.** Throughout, `P : ParD n ι` (P0194), `ℓ` the losses, `ωs, φ`
the sampling/filter bits (fixed), `rc0` a default coin.
- `Pool.P0203.nuD` (def): the law `wR` as a PMF, under `ParD.IsLaw` and `N > 0`, with `Pool.P0203.nuD_toReal`.
  `Pool.P0203.extD` (def): a coin prefix extended by `rc0`; `extD_snoc_agree`, `extD_snoc_last`, `extD_init_agree`.
- `Pool.P0203.sum_wR_kind`: `Σ_rc wR rc·G(rc.1) = Σ_κ wK κ·G κ` (marginalization to round kinds).
  `Pool.P0203.sum_wK_split`, `Pool.P0203.wK_some`: a sum over kinds is BASE's term plus P0176's round types with
  `w0 = wE`.
- `Pool.P0203.slotEst` (def): copy `c`'s slot estimate at round `u` (P0176's `dzC` with `B = 1`: `ℓ/x_j` when the
  round draws `c`'s slot of thread `j`, else `0`). `Pool.P0203.gateS` (def): `c` is active at `u` (P0194's
  `active`: start-pool member, not retired) and P0176's `Fits` holds, read from the coins before `u`.
  `Pool.P0203.DS` (def): the gated error `slotEst − ℓr`. `Pool.P0203.rS` (def): `1/x` at the copy's current thread
  (P0191's `rC` with `B = 1`).
- `Pool.P0203.act_facts`: an active copy sits in exactly one thread block, its current thread `curT` (via P0191's
  `start_loc`). `Pool.P0203.slotEst_snoc`: on `ω ++ [rc]` the estimate reads the prefix's start pools and `rc`'s kind
  (P0194's `sp_congr`).
- **`Pool.P0203.incrV_DS`**: P0158's `IncrV` for `DS` with range and variance proxy `rS = 1/x_{curT}`, and
  `DS ≥ −rS`. Proof: centring and the second moment `ℓ²/x − ℓ² ≤ 1/x` come from P0191's `round_mean` applied to the
  kinds' weights; the range comes from P0191's `dzC_le`. Needs `LayOK`, `IsLaw`, `N > 0` and rates in `(0, 1]`.
- **`Pool.P0203.prob_not_goodDS`** (one copy) and **`Pool.P0203.prob_not_goodDS_all`** (all copies, union bound):
  P0158's `GoodV` with interval ranges `rmax1 rS` fails with probability `≤ 2(T+1)²e^{−L}`, resp.
  `≤ |ι|·2(T+1)²e^{−L}`, over the round-coin prefixes of length `T` under `nuD`.
- **`Pool.P0203.slotEst_eq_inc`**: for a copy not retired at round `u`, its data increment in P0194's pool (P0156's
  `gChat` of `dzRun` with P0194's `rhD` and `zc`) at round `u` is `slotEst`. This links `DS` to the data that covers
  and rule (b″) read.
- **Transport to full coin sequences.** `Pool.P0203.pre` (def): the length-`t` prefix of `ω : ℕ → RC P`;
  `extD_pre_agree`, `init_pre`, `Pool.P0203.slotEst_congr` (the estimate at `u` reads coins `≤ u`).
  `Pool.P0203.DS_pre`: on the prefix of `ω`, the gated increment of round `u` equals the run's own quantity,
  `[c ∈ active ω u ∧ Fits (sp ω u)]·(gChat(u+1) − gChat(u) − ℓ_u(c))` (via P0194's `active_congr`/`sp_congr` and
  `slotEst_eq_inc`). `Pool.P0203.runSum_pre`: the running sum of `gD DS gateS a b` on the length-`T` prefix is the sum
  over `u < T` with `a ≤ u < b` of these. **`Pool.P0203.goodV_run`**: if the length-`T` prefix of `ω` is in the good
  event, then for every `[a, b) ⊆ [0, T)`,
  `|Σ_{u∈[a,b)} [c active ∧ Fits]·(gChat(u+1) − gChat(u) − ℓ_u(c))| < widV(Σ_{[a,b)} 1/x_{curT}, rmax1, L)` for the
  run on `ω`.

**Tests (`Pool/P0203/Tests.lean`)**, on P0194's test instance (one copy, one thread with one slot, `x = 1/2`,
`wB = wE = 1/4`):
- `Pool.P0203.Tests.layOK_par`, `Pool.P0203.Tests.isLaw_par`: the hypotheses hold.
- `Pool.P0203.Tests.goodDS_instance` (non-vacuity): `prob_not_goodDS_all` instantiates on the instance with `Lv = 2`
  (`parL`). P0194's own instance has `Lv = 1`, which fails P0065's level condition `lev + 1 < Lv`.
- `Pool.P0203.Tests.slotEst_slot` (positive control): on a slot round the sampled copy's estimate is its loss / (1/2).
- `Pool.P0203.Tests.goodV_run_instance`: `goodV_run` instantiated on the test instance (a full coin sequence whose
  prefix is good).
- `Pool.P0203.Tests.gate_needed` (negative control): an unsampled copy has slot estimate `0` on every round, while its
  loss is `1`. Its ungated error would have mean `−1`, so the gate is necessary.

**Limitations (stated up front).**
- The sampling/filter bits `ωs, φ` are fixed. The bound is over the round coins only, as in P0187/P0188.
  Averaging over the sampling/filter coins is not done here; the bound holds for each fixed choice.
- The probability bound is over coin prefixes `Fin T → RC P` (law `nuD` per round), as in P0187. The pathwise
  transport to a full sequence `ω : ℕ → RC P` is `goodV_run`: the event is evaluated on `pre ω T`.
- **The gate requires every thread to fit** (P0176's `Fits`), not only the copy's own block. Rounds on which some
  thread overflows are excluded from the controlled sums, so the bound says nothing about the data on such rounds.
  Downstream use needs a separate no-overflow event (e.g. P0185's `GoodAD` / P0109's pool-size bound) to know that
  `Fits` holds on the rounds of interest.
- Not derived here: P0186's `hlo`/`hup` themselves (records on which the copy is active throughout; the
  interface of P0186's `ActHyp`).
- Needs P0191's `LayOK` (every member of a fitting thread holds exactly one slot), which P0194's `ParD` does not
  impose (its `OneSlot` is weaker: at most one). Needs rates `x_j ∈ (0, 1]`.
- The width uses P0158's canonical ranges `rmax1 (1/x_{curT})`. Variance bounds per interval (P0171's occupancy) and
  P0193's per-piece summation are not combined here. No certificate, cost or regret.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: DSlot.lean / prob_not_goodDS, prob_not_goodDS_all (and module doc)
Problem: The concluded event is P0158's GoodV on coin prefixes: |runSum (gD (DS …) (gateS …) a b) T ω| < widV …, where each step's term is evaluated on a separately default-extended prefix run (extD). The PR does not prove that this equals the interval sum over the rounds of the actual run on a full coin sequence, Σ_{u∈[a,b)} [c active ∧ Fits]·(gChat increment − ℓ_u(c)), which is what the title/doc describe ('the sum over rounds where the copy is active … of (slot estimate − loss)') and what downstream use (P0186's hlo/hup) needs. It follows from P0194's pool_congr/sp_congr and slotEst_eq_inc, but it is neither stated nor proved here.
Author (round 1): [fixed] Added the transport to full coin sequences (DSlot.lean, end): pre (length-t prefix of ω : ℕ → RC P), extD_pre_agree, init_pre, slotEst_congr (the estimate reads coins ≤ u), DS_pre (on the prefix of ω, the gated increment of round u equals [c ∈ active ω u ∧ Fits (sp ω u)]·(gChat(u+1) − gChat(u) − ℓ_u(c)) for the run on ω, via P0194's active_congr/sp_congr and slotEst_eq_inc), runSum_pre (the running sum of gD DS gateS a b on the length-T prefix equals Σ_{u<T, a≤u<b} of these), and goodV_run: if pre ω T is in the GoodV event then for every [a,b) ⊆ [0,T), |Σ_{u∈[a,b)} [c active ∧ Fits]·(gChat increment − ℓ_u(c))| < widV(Σ 1/x_curT, rmax1, L) for the actual run on ω. Test goodV_run_instance instantiates it. PR.md updated.
Reviewer A (round 1): resolved — goodV_run (gate-printed) now proves the transport: with pre P ω T the genuine length-T prefix of ω (def pre, checked: fun i => ω i), GoodV on it gives, for every [a,b) ⊆ [0,T], |Σ_{u∈[a,b)} [c ∈ active ω u ∧ Fits (sp ω u)]·(gChat(u+1) − gChat(u) − ℓ_u(c))| < widV(Σ rS, rmax1 rS a b, L) for the actual run on ω, via DS_pre and runSum_pre. Combined with prob_not_goodDS_all over prefixes this is exactly the title's statement.
Reviewer B (round 1): resolved — goodV_run (gate-printed) now proves the transport: if the length-T prefix of ω is in P0158's GoodV event, then for every [a,b) ⊆ [0,T) the interval sum over rounds of the actual run on ω of [c active ∧ Fits]·(gChat increment − ℓ_u(c)) is bounded by widV. The proof goes through runSum_pre and DS_pre, which are kernel-checked, so the title's reading is now a theorem.
Reviewer C (round 1): resolved — goodV_run (with DS_pre, runSum_pre, slotEst_congr, extD_pre_agree) now proves that on the length-T prefix of a full coin sequence ω the GoodV event gives, for every [a,b) ⊆ [0,T), |Σ_{u∈[a,b)} [c ∈ active ω u ∧ Fits(sp ω u)]·(gChat(u+1) − gChat(u) − ℓ_u(c))| < widV(Σ 1/x_curT, rmax1, L) for the actual run on ω, as the gate report shows; goodV_run_instance instantiates it.

### Issue A2 (reviewer A, severity minor)
Location: DSlot.lean / gateS
Problem: The gate requires every thread's block to fit (Fits), not only the copy's own block; rounds on which any thread overflows are excluded from the controlled sum. The statement therefore says nothing about the data on such rounds; this should be named as a limitation (downstream needs a separate no-overflow event).
Author (round 1): [concede] Correct: gateS requires every thread to fit, so rounds with an overflowing thread are excluded. Added as a limitation in PR.md: the bound says nothing about data on such rounds, and downstream needs a separate no-overflow event (P0185's GoodAD / P0109's pool-size bound) to know Fits holds on the rounds of interest. The statement is unchanged.
Reviewer A (round 1): resolved — Conceded with a limitation added; the Lean is unchanged and the title and goodV_run's statement both show the Fits conjunct explicitly, so nothing is overclaimed.
Reviewer B (round 1): resolved — Conceded by the author and added as a limitation. The statement is unchanged and correct as written: the gate excludes rounds where any thread overflows. PR.md is not in my workspace, so I judge the wording from the author's itemized answer. The fix concerns documentation only.
Reviewer C (round 1): resolved — Conceded with a limitation added: the gate requires every thread to fit, so overflow rounds are not controlled and downstream needs a no-overflow event. The Lean is unchanged and consistent with that wording; the title already says 'and all threads fit'.

### Issue A3 (reviewer A, severity minor)
Location: PR.md 'Why' / DSlot.lean prob_not_goodDS_all
Problem: The event is P0158's GoodV on default-extended coin prefixes; its identification with the interval sum of (data increment − loss) over the rounds of one run on ℕ → RC P is not proved (only the per-round estimate is identified, slot_Est_eq_inc). The limitation states this, but 'these are the slot tails (hlo, hup) needed for P0186' reads as if they were directly usable; downstream must still prove the runSum ↔ run-sum transport.
Author (round 1): [fixed] Same fix as A1: goodV_run proves the runSum ↔ run-sum transport (DS_pre, runSum_pre). The 'Why' paragraph is reworded: the good event bounds the interval sums of the actual pool data on active, fitting rounds, from which P0186's hlo/hup can be derived. That derivation (records on which the copy is active throughout, the no-overflow event, P0186's ActHyp interface) is named as not done here.
Reviewer A (round 1): resolved — The transport is now proved (goodV_run); per the author's answer the 'Why' paragraph names the remaining derivation of P0186's hlo/hup (records with the copy active throughout, the no-overflow event, the ActHyp interface) as not done here, which removes the overstatement.
Reviewer B (round 1): resolved — Same fix as A1: goodV_run gives the bound on the actual run's data sums. Per the author's answer, the 'Why' paragraph now names the remaining derivation of P0186's hlo/hup (records with the copy active throughout, the no-overflow event, the ActHyp interface) as not done here.
Reviewer C (round 1): resolved — The run-sum transport is now proved (goodV_run), and the description names the remaining derivation of P0186's hlo/hup (records with the copy active throughout, the no-overflow event, the ActHyp interface) as not done here.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are the intended slot-data concentration on P0194's round coins with a coin-dependent retirement rule. Unbiasedness, variance and range are checked via P0191's round_mean/dzC_le under LayOK, IsLaw and rates in (0,1]. The union bound is over all copies, and goodV_run now transports the prefix event to the actual run's interval sums of (data increment − loss) on active, fitting rounds. All three of my issues are resolved by the revision or by stated limitations, and no evidence of a defect stands.
- Reviewer B: accept — The Lean proves interval-uniform two-sided Freedman concentration of the gated slot-estimate error for P0194's per-thread round process on its own round coins. The gate is predictable and covers the coin-dependent retirement rule. The moments, range and law are correct, and the estimate is identified with the pool data. goodV_run now carries the bound to the actual run's interval sums. All issues were fixed by revision or conceded as limitations, and no evidence of a defect stands.
- Reviewer C: accept — The Lean proves interval-uniform two-sided Freedman concentration of the gated slot error on P0194's i.i.d. round coins, with a predictable gate that covers the coin-dependent retirement rule rhD, identifies the estimate with the pool's data increment, and (after revision) transports the good event to the actual run on a full coin sequence via goodV_run. Hypotheses are jointly satisfiable and all issues are resolved; no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands