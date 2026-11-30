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
