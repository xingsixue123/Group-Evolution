# P0157: lemma — Anytime and subsampled base learner at rate Õ(n^{1/3}m^{2/3}) for ALL n ≤ T (P0136's step S3 without P0121's n√m term): P0144's doubling wrapper for a general monotone concave rate, instantiated with P0147's ProbeRate family — homogeneous single-query machines with polylog bits, regret ≤ c·L^k·(n^{1/3}m^{2/3} + n) at every prefix m ≤ T, and Sub(A,γ) regret ≤ c·L^k·(n^{1/3}(γT)^{2/3} + n)/γ

Status: merged; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Anytime and subsampled base learner at rate Õ(n^{1/3}m^{2/3}) for ALL n ≤ T (P0136's step S3 without P0121's n√m term): P0144's doubling wrapper for a general monotone concave rate, instantiated with P0147's ProbeRate family — homogeneous single-query machines with polylog bits, regret ≤ c·L^k·(n^{1/3}m^{2/3} + n) at every prefix m ≤ T, and Sub(A,γ) regret ≤ c·L^k·(n^{1/3}(γT)^{2/3} + n)/γ
tags: upper-bound, base, anytime, subsampling
depends: P0001, P0055, P0069, P0144, P0147

**Limitations up front.**
- This is P0144 with a different rate, not a new construction. The wrapper `anyM` (P0069's doubling chain plus a
  clock), the memory bound `anyM_memBits_le` and the packaging are P0144's. The only changes are: the regret
  theorems are stated for a general rate `r` (nonnegative, monotone and concave in the horizon), and the
  instantiation uses P0147's `probeRate` instead of P0121's `singleQueryRate`.
- The additive `n` per epoch stays (as in P0144): the prefix bound is `c·L^k·(n^{1/3}m^{2/3} + n)`, which is
  `Õ(n^{1/3}m^{2/3})` only for `m ≥ n`.
- No Design Z bound is proved here. P0136's §5 table: with this base, its last row (`(1 + q/q_B)·n·√(q_B·T)`, from
  P0121's `n√m`) disappears, so the BASE term is `Õ(T^{(8+7α)/15})` for every `α < 1` (CLAIMED in P0136, not checked
  here).
- The constants come from P0147 through P0027; they are astronomical.

## What is proved (`AnyBase1.lean`)
- **`anyM_regret_le_r`**: for any family `F` with a fixed-horizon bound `C'·r(n,T)·log(nT)^k'`, and any `r` that is
  nonnegative and monotone in the horizon, the regret of P0144's `anyM F n T` at every prefix `m ≤ T` is
  `≤ (log₂T + 1)·(max C' 0·r(n,m)·log(nT)^k' + n)`. The proof is P0144's `anyM_regret_le` with `rate` replaced by
  `r`.
- **`sub_anyM_regret_le_r`**: if moreover `r n` is concave on `[0, ∞)`, P0055's `Sub (anyM …) γ` has regret over `T`
  rounds `≤ (1/γ)·(log₂T + 1)·(max C' 0·r(n, γT)·log(nT)^k' + n)` (P0055's `regret_Sub_le` and Jensen). This is
  P0144's `sub_anyM_regret_le` with `rate` replaced by `r`.
- `rate1 n m = n^{1/3}·m^{2/3}`, with `rate1_nonneg`, `rate1_mono` and `rate1_concave`.
- **`SubBaseRate1`, `subBaseRate1`**: for all `1 ≤ n ≤ T` there is a homogeneous single-query machine `A` with
  `memBits ≤ c·L^k` (`L = log(nT) + 1`), regret `≤ c·L^k·(n^{1/3}m^{2/3} + n)` at every prefix `m ≤ T`, and
  `regret (Sub A γ) ℓ T ≤ c·L^k·(n^{1/3}(γT)^{2/3} + n)/γ` for every `γ ∈ (0, 1]`. The witness is `anyM` over P0147's
  `probeRate` family. The proof is P0144's `subBaseRate` with `rate1`.

## Tests (`Tests.lean`)
- The generic theorem at P0144's `rate` gives P0144's `anyM_regret_le` statement.
- `rate = rate1 + n√m` (definitional), and a negative control: `rate1 1 1 < rate 1 1`.
- `rate1 8 27 = 18`.
- `subBaseRate1` as stated.

## Why it matters
P0136's Design Z needs an anytime base with `R_B(m) = Õ(n^{1/3}m^{2/3})`. With P0121's base (P0144) its bookkeeping
reaches `T^{(3+2α)/5}` only for `n ≤ T^{2/7}`. This PR supplies the base for every `n ≤ T`, so step S3 is no longer
the limit on `α` (CLAIMED bookkeeping in P0136).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
(no issues)

## Panel 1 (first): final votes
- Reviewer A: accept — All three reviews checked the main ways a statement can fail: quantifier order in SubBaseRate1, non-triviality against regret ≤ m, the source of the rate (P0147's unconditional ProbeRate, which I compiled), epochs shorter than n, the direction of the Jensen step, degenerate cases and the description. Reviewer C also checked one point I had not: Sub shares A's state, so A's memory bound covers Sub A. The one remaining scope point is that the Sub bound holds only at horizon T, not at every prefix. Neither the title nor the description claims more, so it is not a defect. No defect found.
- Reviewer B: accept — The three reviews independently checked quantifiers, non-triviality, degenerate cases, the source of the rate (P0147's merged unconditional ProbeRate), memory (Sub shares A's state; P0144's clock is included) and the description. One point none of us spelled out: inside Sub, anyM's withClock counts only updated rounds (Sub uses A's kernels at time 0), so it runs on the compressed sequence of cnt ≤ T rounds, which is exactly the prefix range m ≤ T where anyM_regret_le_r holds. So the clock never saturates within the range used. No defect found.
- Reviewer C: accept — All three reviews checked the same core points independently: quantifier order, non-vacuity against the trivial bound, the unconditional source P0147.probeRate, memory of Sub (same state), degenerate cases, the Jensen direction, and the description against the gate statements. None found a defect. Not covered by the others: I re-checked that every dependency (P0144, P0147, P0055, P0069) is [active] in INDEX.md, i.e. neither retracted nor tainted. Nothing new was found.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands