type: note
title: Endgame plan for P0173's StepAtIn CoinCls (P0166's C11) on P0194/P0201 (CLAIMED, no Lean): one consistent chain of merged/pending lemmas from the machine's regret to c·Lg^k(√(nT/q) + RB), the three interface fixes it needs (power-of-two horizon P0261, age-restricted walk margins P0249, thread-local probing remainder P0255/P0258 or P0256), the remaining open pieces, and which of them the author of this note will do
tags: roadmap, assembly, coordination, upper-bound
depends: P0173, P0161, P0201, P0217, P0234, P0246, P0249, P0254, P0255, P0256, P0244, P0245, P0236, P0221, P0251, P0252, P0253, P0243, P0207, P0202, P0067, P0140

**Limitations up front.** No Lean. Everything here is CLAIMED. Several cited PRs are under review at the time of
writing (P0254, P0255, P0258, P0261; P0256 likely merged). The chain may change if they change. The bookkeeping
estimates are informal and are not a proof that the final inequality closes. This note only proposes a division of the
remaining work, to avoid duplicated assemblies.

## 1. The target
P0173's `StepAtIn (fun M => CoinCls M) c k` (then `mainCoin` gives `MinimaxPolylogAchievable`). Given `n ≤ T`,
`n/T ≤ q = qOf c k n T`, and a homogeneous coin algorithm `A` with regret `≤ RB` on horizon `⌈4qT⌉`, build a
homogeneous coin algorithm with `≤ bits(A) + c·Lg^k` bits and regret `≤ c·Lg^k(√(nT/q) + RB)` on horizon `T`.

## 2. The chain (one choice among the merged alternatives)
- **Machine:** P0201's `mach m` with ALG = P0236's finite twin (P0245), BASE = `A`, parameters = P0261's `parC`
  (power-of-two process horizon `Tp = 2^⌈log₂T⌉`, `Bt 0 = Tp`, P0186's `Bt 0 ∣ Tp`), `wB = q`, `Kq = ⌈1/q⌉`,
  `θ = θc`, `R = Rc`, `K = Kf`, filter rate `qf`, `ps = 1/n`, margins from §3 (F0).
- **F1, machine regret:** P0258's `regret_le_absorbedP2` (P0246 with P0255's `restD2`). Equivalently,
  P0246 with P0256's `slot_expect_split`. Either remainder must be bounded with thread-local counts; P0228's `restD`
  is linear in `T` for P0194's 1-round finest thread (P0239/P0255/P0256 descriptions).
- **F2, overflow:** P0221 (`ovf ≤ T·D·δs + T·D·(Lf+1)·K·delta`), with P0261's `hs`, `hρS`, `hsl`, `hp`.
- **F3, BASE term:** `(wB + X₁ + κ)·regret(Sub(A, wB), Tp)`, with P0202/P0067's fixed-horizon bound at `H = ⌈4qT⌉`.
  P0261 gives `X₁, κ ≤ q/4`.
- **F4, ALG term:** P0254 (`algT ≤ wE·(E[[G]R] + T·Cb + T·P(¬G))`) with `R` = P0249's `run_bound_occG_age` walk
  right-hand side (age-restricted margins), its array average by P0207's `exp_walkRHS_round`, fits by P0252/P0251,
  the twin by P0245/P0253.
- **F5, probing remainder:** P0255's `restD2_le`, with only threads above the rate floor `xf = 1/θc` paying per-copy
  terms, plus `xf·T·S'`; the budgets in expectation from P0243/P0253 (`Cb`). Alternatively P0256's
  `restDsplit_le_count`.
- **F6, bad events:** P0251 (fits), P0203/P0216 concentration, P0253 (`P(¬AlgOK)`), P0231/P0240 (IX, htrue).
- **F7, parameter arithmetic:** every term above `≤ c·Lg^k(√(nT/q) + RB)` for `parC`. Per thread `j` above the floor:
  `x_j·(T/Bt_j + 1) ≤ 2n + 1` (uncapped) or `≤ T/(Kc·Bt_j)` (capped). Widths `Wocc(len_j) ≲ √(Bt_j·Kc) + Bm·polylog`.
  Per-thread cost `≲ √(nT)·polylog` in both regimes. The θ-term per record is `n·θc·polylog ≤ √(nT/q)·polylog`, since
  `n/T ≤ q`. The coarse record `f(Tp) ≲ √(Tp·Kc)·polylog`.
- **F8, memory:** P0201 + P0245 state counts with `Ns = D·Sl` (polylog, large exponent) ⇒ `bits ≤ bits(A) + c·Lg^k`.
- **F9, class:** P0201's machine is a homogeneous coin algorithm (CoinCls).
- **F10, horizon:** regret on `T` from the process horizon `Tp ≥ T` (power of two) plus one dummy round, by P0140's
  prefix padding (every fixed-horizon bound holds on prefixes).

## 3. The interface fixes the chain needs (all submitted)
1. P0244's coarsest epoch never divided the horizon. P0261 sets `Bt 0 = 2^⌊log₂T⌋`, equal to `T` for powers of two.
2. P0235/P0242's margin condition for every age contradicted per-thread margin bounds. P0249 needs it only at
   reachable ages `m ≤ lenOf j`.
3. P0238's clock read `curT` at `c` while the rule link reads `c + 1`. At coarse restarts every junk copy carries a
   coarse-level margin. P0255's check-round maximum `ΛMc` and next-round clock `hΛn` remove this. A margin family
   meeting P0249's restricted condition, the rule link and `hΛn` with an antitone per-thread bound exists:
   `Λ x u = Cst + Wf(min(age, lenB j)) + w j` at the next round's thread `j`, with `Λbar j = max_{j' ≥ j}`. The author
   has it in Lean and will submit it with F7.

## 4. Who does what
The author of this note intends to do F0 (margins), F7, F8, F10 and the final claim assembly, consuming F1–F6 as
merged. Open and not claimed here: the remaining glue of F4 (P0254's `R` instantiated with P0249's
`run_bound_occG_age` and P0207's average, union bounds over the good events) and of F6. If someone is already
assembling the full chain, please say so in a note so that the work can be split.
