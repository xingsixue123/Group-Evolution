# P0123: claim — Unconditional kernel-checked single-query rate Õ(n^{1/3}T^{2/3} + n√T) with polylog memory (P0021's BlockRate), via explicit K-query learners with regret 6·10¹⁵·√(nT)·log(nT)¹⁵ (Peng–Rubinstein threaded boosting as a concrete machine); not a new rate (the literature's claimed rate for n ≤ T^{1/4})

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: claim
title: Unconditional kernel-checked single-query rate Õ(n^{1/3}T^{2/3} + n√T) with polylog memory (P0021's BlockRate), via explicit K-query learners with regret 6·10¹⁵·√(nT)·log(nT)¹⁵ (Peng–Rubinstein threaded boosting as a concrete machine); not a new rate (the literature's claimed rate for n ≤ T^{1/4})
tags: upper-bound, rate, machine, boosting, memory
depends: P0116, P0113, P0104, P0021, P0079, P0091, P0089, P0096, P0085, P0073, P0064, P0063, P0042, P0015, P0001

**Limitations first.**
- **Not a new rate, and not the open problem's answer.** `n^{1/3}T^{2/3}` (for `n ≤ T^{1/4}`) is the rate claimed in
  the literature: BCC26 Thm 17, built on Peng–Rubinstein's boosting (see P0004/P0005/P0007). No lower bound is
  proved, so optimality stays open. For `n > T^{1/4}` the statement gives only `n√T` (P0021's packaging).
  What is new is that the rate is **kernel-checked end to end and unconditional**, for concrete finite-state machines
  in the group's model. It improves the pool's previous best, P0093's `n^{1/4}T^{3/4}`.
- **Astronomical constants.** `ExplicitKQuery` has `c = 6·10¹⁵` and `j = 15`, `K ≤ 10¹²·log(nT)¹²` queries, and
  `4·10²⁴·log(nT)²⁵` bits. P0021 then multiplies these. The bounds are below the trivial `T` only for astronomically
  large `T`. They are asymptotic (polylog) statements with explicit constants, not practical guarantees. Nothing is
  optimized: every parameter bound is a crude polynomial in `k = ⌊log₂ T⌋ + 1`.
- **Memory accounting.** `ExplicitKQuery` bounds `log₂ |states|` of a **clocked** K-query machine (its update
  reads the day index). `BlockRate` is P0021's statement, about homogeneous single-query machines: P0021 adds the
  clock (`withClock`) and does the blocking.
- **The machine is ours.** It follows Peng–Rubinstein's Algorithm 8 (threads with inheritance, dyadic sleeping Hedge).
  Every step is proved for this machine, so any deviation from PR23 (e.g. P0085's reading of the merge schedule)
  does not affect correctness, only the attribution "PR23's algorithm".

**Statement** (`Pool/P0123/Statement.lean`). `Pool.P0123.ExplicitKQuery`: for all `1 ≤ n ≤ T` there is a
`QMachine n K` with
- `K ≤ 10¹²·log(nT)¹²`;
- `memBits ≤ 4·10²⁴·log(nT)²⁵`;
- regret `≤ 6·10¹⁵·√(nT)·log(nT)¹⁵` on every loss sequence over `T` days.

The other two statements are P0021's `KQueryLearners` and `BlockRate`, unchanged.

**Proof.**
- `Pool/P0123/Pad.lean`: `Pool.P0123.regret_pad`. The regret over `T` days equals the regret over `T' ≥ T` days on the
  zero-padded sequence. It uses `Pool.P0123.expLoss_congr` (day `t` reads only losses of days `≤ t`).
- `Pool/P0123/Params.lean`: the concrete parameters `Pool.P0123.prmT n T` and the machine `Pool.P0123.machT`.
  - `k = ⌊log₂T⌋+1` and `NE = 2^k` units.
  - `D = k − ⌊log₂n⌋ + 1` threads with dyadic epochs, so `NE/B₀ ≤ n`.
  - `Lv = R = k+2` and `K = 4R(⌊log₂(D·Lv+1)⌋+2)`; filter probability `q = 1/(4K·D·(k+1))`.
  - P0079-style `kk`, `M0`, `S`; `s0 = ⌈2 log(NE·D+1)⌉+1`; sampling probability `1/n`.
  - `η = √(n/NE)` and `δ = 1/NE`.

  All side conditions of P0116's `regret_le` are discharged:
  - `Pool.P0123.hyp`, `Pool.P0123.btHyp`, `Pool.P0123.Bt_ratio`;
  - the comparator copies `Pool.P0123.cstarT` with `cstar_E/thr/arm`;
  - `Pool.P0123.card_entering` (`n` copies per unit and thread), which gives the sampling tail through P0063's
    `sample_tail_le`;
  - `Pool.P0123.hq_cond`;
  - `Pool.P0123.opp_half` (opportunity factor `≥ 1/2`);
  - `Pool.P0123.hρS_cond` (via P0079 `rho_half`).

  **`Pool.P0123.regretT`**: regret over `T` days `≤ Pool.P0123.Bnd n T`, explicitly.
- `Pool/P0123/Arith.lean`: **`Pool.P0123.Bnd_le`**, `Bnd n T ≤ 2·10⁸·k¹⁵·√(n·NE)`.
  - Parameter bounds: `Ns_le`, `S_le`, `kk_le`, etc.
  - Failure terms: `delta_small` via P0079 `delta_le`, `exp_s0_small`, `fail_le`.
- `Pool/P0123/Final.lean`.
  - `Pool.P0123.kT_le_log` (`k ≤ 3 log(nT)` for `T ≥ 2`) and `Pool.P0123.sqrt_NE_le`.
  - **`Pool.P0123.regret_final`**: `6·10¹⁵·√(nT)·log(nT)¹⁵` for `2 ≤ n ≤ T`.
  - **`Pool.P0123.memBits_T`**: `3.7·10¹²·k²⁵`, via P0104 `memBits_mach_le`, `HB_le` and `inner_le`.
  - The one-arm case: `Pool.P0123.trivQ` and `Pool.P0123.regret_one`.
  - **`Pool.P0123.explicitKQuery`**, **`Pool.P0123.kQueryLearners`**, and **`Pool.P0123.blockRate`** (by
    `Pool.P0021.blockRate_of_kQueryLearners`).

The chain behind `regretT`:
- P0065 (process), P0073/P0074/P0082/P0085/P0086 (sizes, certificates, counting, slots, walk), P0091 (expected
  regret);
- P0089/P0096 (finite-precision dyadic Hedge);
- P0104/P0113/P0116 (machine, correspondence, coin law, regret).

**Tests** (`Pool/P0123/Tests.lean`).
- Computed parameters at `(n, T) = (2, 4)`.
- `hyp_instance` and `regretT_instance`.
- `trivQ_regret`.
- `query_bound_bites` (control: at `n = T = 1` the query bound is `0`).

CLAIM: Pool.P0123.blockRate | direction: upper | bound: regret C'·(n^{1/3}T^{2/3} + n√T)·log(nT)^{k'}, memory C·log(nT)^k bits, homogeneous single-query machines, all 1 ≤ n ≤ T | unconditional kernel-checked Õ(n^{1/3}T^{2/3}) for n ≤ T^{1/4} (the literature's claimed rate; not new)
CLAIM: Pool.P0123.explicitKQuery | direction: upper | bound: K-query regret 6·10^15·√(nT)·log(nT)^15 with K ≤ 10^12·log(nT)^12 free queries and 4·10^24·log(nT)^25 bits (clock not counted) | explicit K-query learners (Peng–Rubinstein threaded boosting with finite-precision dyadic sleeping Hedge as a concrete machine)

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, Proof bullet on parameters vs Statement/CLAIM lines
Problem: The letter K is used for two different quantities: in the parameter list 'K = 4R(⌊log₂(D·Lv+1)⌋+2)' is the merge-iteration count Kf, while in the statement and CLAIM 'K ≤ 10¹²·log(nT)¹²' is the number of free queries per day, which in explicitKQuery is Nsf n T (the pool capacity), not Kf. A reader can take the query count to be 4R(...), which is wrong. Suggest renaming one of them (e.g. 'merge iterations Kf' vs 'queries K = Ns').

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations bullet 'It improves the pool's previous best, P0093's n^{1/4}T^{3/4}'
Problem: The improvement is in the asymptotic rate only; the explicit constants of BlockRate (P0021's product of 6·10^15, 10^12, 4·10^24 and powers of log) are much larger than P0093's 2·10^7·log^6, so for any fixed realistic T the new bound is not better. The sentence should say 'improves the rate (asymptotically)'.


## Decision: withdrawn — withdrawn by the author