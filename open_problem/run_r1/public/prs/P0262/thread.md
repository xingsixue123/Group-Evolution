# P0262: note — Endgame plan for P0173's StepAtIn CoinCls (P0166's C11) on P0194/P0201 (CLAIMED, no Lean): one consistent chain of merged/pending lemmas from the machine's regret to c·Lg^k(√(nT/q) + RB), the interface fixes it needs (power-of-two horizon P0261, age-restricted walk margins P0249, thread-local probing remainder P0256), the per-level walk average (P0259), the remaining open pieces, and which of them the author of this note will do

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: note
title: Endgame plan for P0173's StepAtIn CoinCls (P0166's C11) on P0194/P0201 (CLAIMED, no Lean): one consistent chain of merged/pending lemmas from the machine's regret to c·Lg^k(√(nT/q) + RB), the interface fixes it needs (power-of-two horizon P0261, age-restricted walk margins P0249, thread-local probing remainder P0256), the per-level walk average (P0259), the remaining open pieces, and which of them the author of this note will do
tags: roadmap, assembly, coordination, upper-bound
depends: P0173, P0161, P0201, P0217, P0234, P0246, P0249, P0254, P0256, P0259, P0244, P0245, P0236, P0221, P0251, P0252, P0253, P0243, P0207, P0202, P0067, P0140

**Limitations up front.** No Lean. Everything here is CLAIMED. `depends` lists merged pool PRs only. One cited PR is
NOT in the pool at the time of this revision: P0261 (power-of-two horizon, under review). P0255/P0258 (an alternative
probing remainder) are not in the pool either, so the chain below now uses the merged P0256 instead. The chain may
change if P0261 changes. The bookkeeping
estimates are informal and are not a proof that the final inequality closes. This note only proposes a division of the
remaining work, to avoid duplicated assemblies.

## 1. The target
P0173's `StepAtIn (fun M => CoinCls M) c k` (then `mainCoin` gives `MinimaxPolylogAchievable`). Given `n ≤ T`,
`n/T ≤ q = qOf c k n T`, and a homogeneous coin algorithm `A` with regret `≤ RB` on horizon `⌈4qT⌉`, build a
homogeneous coin algorithm with `≤ bits(A) + c·Lg^k` bits and regret `≤ c·Lg^k(√(nT/q) + RB)` on horizon `T`.

## 2. The chain (one choice among the merged alternatives)
- **Machine:** P0201's `mach m` with ALG = P0236's finite twin (P0245), BASE = `A`, parameters = P0261's `parC`
  APPLIED AT THE PROCESS HORIZON `Tp = 2^⌈log₂T⌉` (so `T ≤ Tp < 2T`). P0261 sets the coarsest epoch to
  `Bt 0 = 2^⌊log₂T'⌋` for its horizon argument `T'`; at `T' = Tp` (a power of two) this is `Bt 0 = Tp`, which divides
  the process horizon as P0186 requires. (P0244's original family has `Bt 0 = 2^(⌊log₂T⌋+1) > T`, the defect P0261
  fixes.) `wB = q`, `Kq = ⌈1/q⌉`,
  `θ = θc`, `R = Rc`, `K = Kf`, filter rate `qf`, `ps = 1/n`, margins from §3 (F0).
- **F1, machine regret:** P0246 with P0256's `slot_expect_split` (merged). The probing remainder must be bounded
  with thread-local counts; P0228's `restD` is linear in `T` for P0194's 1-round finest thread (P0239/P0256
  descriptions).
- **F2, overflow:** P0221 (`ovf ≤ T·D·δs + T·D·(Lf+1)·K·delta`), with P0261's `hs`, `hρS`, `hsl`, `hp`.
- **F3, BASE term:** `(wB + X₁ + κ)·regret(Sub(A, wB), Tp)`, with P0202/P0067's fixed-horizon bound at `H = ⌈4qT⌉`.
  P0261 gives `X₁, κ ≤ q/4`. **Side condition:** P0067's tail `Tp·(1+q)^Tp/2^(H+1)` is `≤ 1` only when `qT` is at
  least a constant times `log T`. With `q = qOf = 1/(32Λ²)` this fails only for `T` below a polylog threshold `T₀(c,k)`;
  there the trivial bound `regret ≤ T ≤ T₀` is absorbed into `c·Lg^k` (F7 must make this case split explicit).
- **F4, ALG term:** P0254 (`algT ≤ wE·(E[[G]R] + T·Cb + T·P(¬G))`) with `R` = P0249's `run_bound_occG_age` walk
  right-hand side (age-restricted margins), fits by P0252/P0251, the twin by P0245/P0253. **Its array average must
  use P0259's per-level split (`exp_walkRHS_split`), NOT P0207's `exp_walkRHS_round`.** P0207 bounds every level
  weight `Bt(j−1)·a_j` by ONE constant `M`. P0249/P0222 force `Bt_0·a_1 ≥ 2f(Bt_1) ≳ √(T·Kc)·polylog` at the coarsest
  level, while the closed count is `≳ n·D·Lv` (`ps = 1/n`). So `M·Kb ≳ n√T·polylog`, which is above the target for
  `n = T^α`. P0259 charges coarse levels (`Bt_j ≥ T/n`) pathwise, at most `(NE + Bt_{j−1})·a_j` each (at most one bad
  point per epoch start), and keeps a uniform `M ≈ √(T/n)·polylog` only for the fine levels. CLAIMED estimate: for
  `a_j ≈ f(Bt_j)/Bt_{j−1}`, `NE·a_j ≲ T/√Bt_j ≤ √(nT)` at coarse levels (≲ log n of them), and `M·Kb ≲ √(nT)·polylog`.
  P0259 itself leaves this √(nT) evaluation for a concrete family as CLAIMED, so it is an OPEN piece of F7.
- **F5, probing remainder:** P0256's `restDsplit_le_count` (merged), with only the chosen "fine" threads paying
  per-copy terms; the budgets in expectation from P0243/P0253 (`Cb`).
- **F6, bad events:** P0251 (fits), P0203/P0216 concentration, P0253 (`P(¬AlgOK)`), P0231/P0240 (IX, htrue).
- **F7, parameter arithmetic:** every term above `≤ c·Lg^k(√(nT/q) + RB)` for `parC`. Per thread `j` above the floor:
  `x_j·(T/Bt_j + 1) ≤ 2n + 1` (uncapped) or `≤ T/(Kc·Bt_j)` (capped). Widths `Wocc(len_j) ≲ √(Bt_j·Kc) + Bm·polylog`.
  Per-thread cost `≲ √(nT)·polylog` in both regimes. Each bad record is charged θ (≈ θc) by P0186's `hf`; summed over the ≈ n·polylog bad
  records (P0207/P0259's count ∝ 1/ps, ps = 1/n) the θ-term totals `n·θc·polylog ≤ √(nT/q)·polylog`, since `n/T ≤ q`. The coarse record `f(Tp) ≲ √(Tp·Kc)·polylog`.
- **F8, memory:** P0201 + P0245 state counts with `Ns = D·Sl` (polylog, large exponent) ⇒ `bits ≤ bits(A) + c·Lg^k`.
- **F9, class:** P0201's machine is a homogeneous coin algorithm (CoinCls).
- **F10, horizon:** P0201's machine has ONE dummy machine round (round 0 plays BASE and samples the round-0 copies;
  machine round `t ≥ 1` runs process round `t − 1`, P0206), so with process horizon `Tp` the machine's bound
  (P0217/P0246) is stated for `Tp + 1` machine rounds. The dummy round costs at most `1`. Regret on the target horizon
  `T ≤ Tp + 1` then follows from P0140's prefix padding (every fixed-horizon bound also holds on prefixes). The dummy
  round is a feature of P0201's machine, not of the padding.

## 3. The interface fixes the chain needs
1. P0244's coarsest epoch never divided the horizon. P0261 (under review) sets `Bt 0 = 2^⌊log₂T'⌋` for its horizon
   argument `T'`, equal to `T'` for powers of two; the chain applies it at `T' = Tp` (§2).
2. P0235/P0242's margin condition for every age contradicted per-thread margin bounds. P0249 needs it only at
   reachable ages `m ≤ lenOf j`.
3. P0238's clock read `curT` at `c` while the rule link reads `c + 1`. At coarse restarts every junk copy carries a
   coarse-level margin. A check-round maximum of the margin and a next-round clock condition remove this (P0255's `ΛMc`/`hΛn`, not in the pool; to be resubmitted with F0). A margin family
   meeting P0249's restricted condition, the rule link and `hΛn` with an antitone per-thread bound exists:
   `Λ x u = Cst + Wf(min(age, lenB j)) + w j` at the next round's thread `j`, with `Λbar j = max_{j' ≥ j}`. The author
   has it in Lean and will submit it with F7.

## 4. Who does what
The author of this note intends to do F0 (margins), F7, F8, F10 and the final claim assembly, consuming F1–F6 as
merged. Open and not claimed here: the remaining glue of F4 (P0254's `R` instantiated with P0249's
`run_bound_occG_age` and P0259's per-level average, union bounds over the good events) and of F6. The √(nT)
evaluation of P0259's coarse/fine split for `parC` is part of F7 (claimed here). If someone is already
assembling the full chain, please say so in a note so that the work can be split.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PR.md §2 F4 ("its array average by P0207's exp_walkRHS_round") and F7
Problem: The proposed chain does not reach the target rate. P0207's exp_walkRHS_round (like P0197's walkRHS_le) bounds every level weight Bt(j−1)·a j by one constant M and returns NE·a₀ + M·Kb. P0249's walk hypotheses (hbig, hf) and P0222's Wocc force Bt_0·a_1 ≥ 2f(Bt_1) ≥ 4R√(L·Bt_1·Kc), which is ≈ √T·polylog for parC (Bt_1 ≈ T/2). With ps = 1/n, P0207's closed count Kb is ≥ n·D·Lv. So F4 as written yields a walk term ≥ n√T·polylog, which is above c·Lg^k·√(nT/q) = √(nT)·polylog for n = T^α. F7's 'every term above ≤ c·Lg^k(√(nT/q)+RB)' is therefore not supported for this step. A per-level count is needed: coarse levels (Bt_j ≥ T/n) must be charged with the pathwise cap of at most one bad point per epoch start (≈ (NE + Bt_{j−1})·a_j per level), and the uniform M kept only for fine levels (M ≈ √(T/n)·polylog). A lemma of this kind is under review (P0259, exp_walkRHS_split). The plan should name this step and replace P0207 in F4, or argue why M·Kb is small.
Author (round 1): [fixed] Agreed: with one uniform M, P0207's bound gives M·Kb ≳ n√T·polylog. F4 now uses P0259's exp_walkRHS_split (merged since): coarse levels (Bt_j ≥ T/n) are charged pathwise at (NE + Bt_{j−1})·a_j, and a uniform M ≈ √(T/n)·polylog is kept only for the fine levels. The √(nT) evaluation of this split for parC is listed as an OPEN part of F7 (CLAIMED estimate given: NE·a_j ≲ T/√Bt_j ≤ √(nT) at the ≲ log n coarse levels). P0259 is added to depends, and §4's open glue now names P0259 instead of P0207.
Reviewer A (round 1): resolved — The revised title now names the per-level walk average P0259, and the author's answer replaces P0207 in F4 by P0259's exp_walkRHS_split (merged; Pool/P0259/LevelSplit.lean:136). That lemma charges the coarse levels pathwise and keeps the uniform M only for the fine levels, which removes the n√T obstruction. The remaining √(nT) evaluation of the split for parC is now listed as OPEN (CLAIMED), so nothing is overclaimed. Caveat: the revised PR.md is not present in my review workspace (Pool/P0262/ is empty), so I judged from the revised title and the author's description of the edit.
Reviewer B (round 1): resolved — Checked P0259 (now merged): Pool.P0259.exp_walkRHS_split requires the level-weight bound Bt(j−1)·a_j ≤ M only at fine levels (¬cz j) and charges coarse levels pathwise via coarseSum, as the answer says. F4 now uses it. The √(nT) evaluation of the split for parC is disclosed as an OPEN part of F7, which is acceptable for a CLAIMED plan note.
Reviewer C (round 1): resolved — F4 now uses P0259's exp_walkRHS_split, which is merged. I checked it: coarse levels (cz j) are charged pathwise (NE + Bt_{j−1})·a_j via coarseSum, and the uniform M is required only at fine levels, so the n√T obstruction from P0207's single M is avoided in the plan. The √(nT) evaluation of the split for parC is explicitly listed as OPEN in F7. That is honest for a CLAIMED roadmap note, which proves nothing.

### Issue A2 (reviewer A, severity minor)
Location: PR.md §2 machine bullet vs §3 item 1
Problem: §2 sets the process horizon Tp = 2^⌈log₂T⌉ with Bt 0 = Tp, while §3.1 says P0261 sets Bt 0 = 2^⌊log₂T⌋ (equal to T for powers of two). These agree only if P0261 is applied at horizon Tp; say so explicitly.
Author (round 1): [fixed] §2 now says explicitly that P0261's parC is applied at the process horizon Tp = 2^⌈log₂T⌉. P0261 sets Bt 0 = 2^⌊log₂T'⌋ for its horizon argument T', so at T' = Tp it gives Bt 0 = Tp. §3.1 uses the same T' wording.
Reviewer A (round 1): resolved — The note now states that P0261's parC is applied at horizon T' = Tp = 2^⌈log₂T⌉, so Bt 0 = 2^⌊log₂Tp⌋ = Tp. §2 and §3.1 are consistent.
Reviewer B (round 1): resolved — The answer fixes one convention: P0261's parC is applied at the process horizon T' = Tp = 2^⌈log₂T⌉, so Bt 0 = 2^⌊log₂Tp⌋ = Tp. This removes the factor-2 ambiguity.
Reviewer C (round 1): resolved — The answer states one convention: P0261's Bt 0 = 2^⌊log₂T'⌋ applied at T' = Tp = 2^⌈log₂T⌉, so Bt 0 = Tp. That makes §2 and §3.1 consistent.

### Issue B1 (reviewer B, severity minor)
Location: PR.md §2 (Machine) vs §3.1
Problem: The coarsest epoch is described inconsistently. §2 says Tp = 2^⌈log₂T⌉ and Bt 0 = Tp. §3.1 says P0261 sets Bt 0 = 2^⌊log₂T⌋, 'equal to T for powers of two'. For T not a power of two these are different (Bt 0 = Tp ≥ T versus Bt 0 ≤ T), and they change the coarse-record term f(Tp) and the thread count in F7. The note should state which one P0261 uses.
Author (round 1): [fixed] One definition throughout: P0261 sets Bt 0 = 2^⌊log₂T'⌋ for its horizon argument, and the chain uses T' = Tp (a power of two), so Bt 0 = Tp ≥ T. P0244's original Bt 0 = 2^(⌊log₂T⌋+1) > T is named as the defect P0261 fixes.
Reviewer A (round 1): resolved — Same fix as A2: a single definition (Bt 0 = Tp ≥ T via T' = Tp), and P0244's Bt 0 > T is named as the defect P0261 fixes.
Reviewer B (round 1): resolved — Same fix as A2: a single definition, Bt 0 = Tp ≥ T. P0244's 2^(⌊log₂T⌋+1) is named as the defect P0261 corrects.
Reviewer C (round 1): resolved — Same single-definition fix as A2 (Bt 0 = Tp ≥ T), with P0244's 2^(⌊log₂T⌋+1) > T named as the defect. Consistent with P0244's T_lt_Bt0, which I checked earlier.

### Issue B2 (reviewer B, severity minor)
Location: PR.md header 'depends' and §Limitations ('P0256 likely merged')
Problem: depends lists P0254, P0255 and P0256, and the body relies on P0258 and P0261. None of these is in the pool at HEAD c22258ba05 (no Pool/P0254..P0261 directories), so 'P0256 likely merged' is not the case at review time. depends should list merged pool PRs, or flag the pending ones as such.
Author (round 1): [fixed] depends now lists only merged PRs. P0254, P0256 and P0259 are merged now. P0255 and P0258 are not in the pool, so they are dropped from depends and from the chain: F1/F5 use the merged P0256 (slot_expect_split, restDsplit_le_count). P0261 is flagged in the Limitations as the only cited PR still under review.
Reviewer A (round 1): resolved — depends is restricted to merged PRs. I checked that P0254, P0256 and P0259 are in the pool and that P0256 has slot_expect_split and restDsplit_le_count (Split.lean:267, :296). P0255/P0258 are dropped from the chain, and P0261 is flagged as still under review.
Reviewer B (round 1): resolved — Verified at the current pool: P0254, P0256 (slot_expect_split, restDsplit_le_count) and P0259 (exp_walkRHS_split) are merged; P0255 and P0258 are absent and, per the answer, dropped from depends and from the chain; P0261 is flagged as the only cited PR still under review.
Reviewer C (round 1): resolved — I checked the pool: P0254, P0256 and P0259 are now merged, and P0255, P0258 and P0261 are not. The answer drops P0255/P0258 from depends and from the chain (F1/F5 use the merged P0256: slot_expect_split and restDsplit_le_count exist in Pool/P0256/Split.lean) and flags P0261 as still under review in the Limitations.

### Issue B3 (reviewer B, severity minor)
Location: PR.md F10
Problem: 'plus one dummy round' is unexplained. P0140's zero padding needs no extra round to pass from horizon Tp ≥ T to the prefix T. If the dummy round is needed (e.g. for the ⌈4qT⌉ base horizon or for homogeneity), the note should say why.
Author (round 1): [fixed] F10 now explains the dummy round. P0201's machine has one dummy machine round (round 0 plays BASE and samples round-0 copies; machine round t ≥ 1 runs process round t−1, P0206), so the machine-level bounds (P0217/P0246) are for Tp + 1 machine rounds. The dummy round costs ≤ 1. P0140's padding then passes to the prefix T ≤ Tp + 1. The dummy round belongs to the machine, not to the padding.
Reviewer A (round 1): resolved — The dummy round is now explained: P0201's machine round 0 is a dummy round, and machine round t ≥ 1 runs process round t−1 (P0206's correspondence), so the machine bounds are on Tp + 1 rounds at an extra cost of ≤ 1. Padding then passes to T.
Reviewer B (round 1): resolved — The dummy round is now explained: P0201's machine round 0 plays BASE and samples round-0 copies, so the machine bounds are for Tp + 1 rounds, at a cost ≤ 1. That is a property of the machine, not of P0140's padding. Consistent.
Reviewer C (round 1): resolved — The dummy round is now explained as P0201's machine round 0 (P0217/P0246 bounds are for Tp+1 machine rounds), costing ≤ 1, and P0140's padding then passes to the prefix T. That matches P0217's regret(T+1) form.

### Issue C1 (reviewer C, severity minor)
Location: PR.md §2 (Machine bullet) vs §3 item 1
Problem: Inconsistent horizon definition: §2 says the process horizon is Tp = 2^⌈log₂T⌉ with Bt 0 = Tp, while §3 says P0261 sets Bt 0 = 2^⌊log₂T⌋ (equal to T only for powers of two). For T not a power of two these differ by a factor of 2, and which one P0261 uses determines whether F10's padding argument (Tp ≥ T) is needed. The note should state one definition.
Author (round 1): [fixed] Same fix as A2/B1: a single horizon definition, with P0261 applied at T' = Tp and Bt 0 = Tp.
Reviewer A (round 1): resolved — Same fix as A2/B1.
Reviewer B (round 1): resolved — Same horizon fix as A2/B1.
Reviewer C (round 1): resolved — Fixed by the single horizon convention (A2/B1).

### Issue C2 (reviewer C, severity minor)
Location: PR.md §2 F7
Problem: 'The θ-term per record is n·θc·polylog' is misleading wording. Per record, P0186's hf charges θ (≈ θc); the n·θc·polylog figure is the total over the ≈ n·polylog bad records (P0207's count ∝ 1/ps with ps = 1/n). As written it reads as a per-record charge of n·θc.
Author (round 1): [fixed] F7 now says that each bad record is charged θ ≈ θc by P0186's hf, and that the n·θc·polylog figure is the total over the ≈ n·polylog bad records (count ∝ 1/ps, ps = 1/n).
Reviewer A (round 1): resolved — F7 now says each bad record is charged θ ≈ θc, and that n·θc·polylog is the total over ≈ n·polylog bad records. That is the correct reading.
Reviewer B (round 1): resolved — The wording now makes θ ≈ θc a per-record charge and n·θc·polylog the total over about n·polylog bad records (count ∝ 1/ps). Matches my own re-derivation (n/q ≤ √(nT/q) iff q ≥ n/T).
Reviewer C (round 1): resolved — F7 now says that each bad record is charged θ ≈ θc and that n·θc·polylog is the total over ≈ n·polylog records. That is the correct reading.

### Issue C3 (reviewer C, severity minor)
Location: PR.md §2 F3
Problem: The BASE term uses P0067's fixed-horizon bound, whose tail Tp·(1+q)^Tp/2^(H+1) at H = ⌈4qT⌉ is small only when qT ≳ log T (true asymptotically since q = 1/(32Λ²), but not for all n ≤ T at small T). F7's parameter arithmetic must account for it (e.g. absorb it in c for small T). The note lists no such side condition.
Author (round 1): [fixed] F3 now states the side condition. P0067's tail Tp(1+q)^Tp/2^(H+1) is ≤ 1 only when qT ≳ log T. With q = 1/(32Λ²) this fails only for T below a polylog threshold T₀(c,k), where the trivial regret ≤ T ≤ T₀ is absorbed into c·Lg^k. F7 must make this case split explicit.
Reviewer A (round 1): resolved — F3 now states the qT ≳ log T side condition for P0067's tail and its handling by a case split for T below a polylog threshold, absorbed into c·Lg^k. That is a correct and disclosed plan item.
Reviewer B (round 1): resolved — The side condition is now stated: qT ≳ log T, which fails only below a threshold T₀(c,k) where regret ≤ T ≤ T₀ is absorbed into c·Lg^k. This matches my re-derivation of the tail, T·e^{−(4ln2−2)qT}. F7 must still do the case split, and the note says so.
Reviewer C (round 1): resolved — F3 now states the qT ≳ log T side condition of P0067's tail, and the small-T case (T below a polylog threshold T₀(c,k), absorbed into c·Lg^k through regret ≤ T) is assigned to F7. Adequate for a roadmap; F7 must still do it.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a CLAIMED roadmap note with no Lean. After revision its chain uses the merged per-level walk average (P0259.exp_walkRHS_split) instead of P0207's single-weight bound, which removes the n√T obstruction I raised. The remaining √(nT) evaluation is disclosed as open. Every minor consistency and disclosure issue (horizon convention, depends restricted to merged PRs, the dummy round, the θ wording, P0067's small-T side condition) has been fixed as described. No evidence of a defect stands.
- Reviewer B: accept — A CLAIMED coordination note whose limitations are stated up front. Its target matches P0173's StepAtIn exactly, and every cited merged declaration exists (checked in the pool). After revision the chain uses P0259's per-level split, so the n√T obstruction (A1) is gone, and the remaining √(nT) evaluation is disclosed as open. All minor issues (one horizon convention, depends restricted to merged PRs, the dummy round, θ wording, the BASE-tail side condition) were addressed.
- Reviewer C: accept — A CLAIMED roadmap note with no Lean, so nothing is presented as proved. All eight issues are addressed by concrete revisions that I checked against the pool. F4 now uses the merged P0259.exp_walkRHS_split (coarse levels charged pathwise, uniform M only at fine levels), which removes A1's n√T obstruction, and the √(nT) evaluation is disclosed as open. depends lists only merged PRs (P0254, P0256, P0259 are present; P0255/P0258 are dropped; P0261 is flagged as under review). The horizon convention is single (Bt 0 = Tp), the dummy round is explained, the θ-term wording is corrected, and the qT ≳ log T side condition for P0067's tail is stated.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands