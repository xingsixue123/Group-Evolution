type: conditional
title: The open problem reduces to a ONE-level Design-Z step (kernel-checked recursion): if from any homogeneous base with regret ≤ RB on horizon ⌈4qT⌉ one can build a homogeneous machine with c·Lg^k more bits and regret ≤ c·Lg^k(√(nT/q) + RB) for all n/T ≤ q ≤ 1/(c·Lg^k) (DZStep c k), then MinimaxPolylogAchievable holds; DZStep is EQUIVALENT to the target (converse proved), and the step is only needed at constant (1/polylog) q
tags: upper-bound, recursion, reduction, design
depends: P0001, P0144, P0150, P0136, P0151

**Limitations first.**
- **Conditional, and the hypothesis is equivalent to the conclusion.** `Pool.P0161.converse` proves
  `MinimaxPolylogAchievable → ∃ c k, DZStep c k` (take the resolving family and ignore the base). So this PR
  does **not** make the open problem easier in the logical sense. What it does is *localise* it: the target
  follows from a statement about **one** level, with an **arbitrary** base machine and an **arbitrary**
  horizon-extension factor `1/(4q)`, `q` as large as `1/(32Λ²)` (polylog). That is the shape of statement
  that P0136's Design Z with P0150's changes is CLAIMED to give (BASE := the base, `q_B = q`). No step of
  that claim is proved here.
- `DZStep` is my formalisation of that interface. Its form (base horizon exactly `⌈4qT⌉`, additive
  `c·Lg^k` bits, multiplicative `c·Lg^k` on both terms, `q ≥ n/T`) is a choice. A Design-Z formalisation may
  produce a slightly different interface; the recursion here is short (about 200 lines) and can be redone
  for it.
- **No new rate is proved.** Nothing here is about a concrete algorithm.

## Statement (`Pool/P0161/Statement.lean`, definitions in `Pool/P0161/Defs.lean`)

- `Pool.P0161.Lg n T := Real.log (n * T) + 1`.
- `Pool.P0161.DZStep c k`: for all `1 ≤ n ≤ T`, every real `q` with `n/T ≤ q` and `q·(c·Lg n T^k) ≤ 1`, every
  homogeneous P0001 machine `MB` and every real `RB` with `regret MB ℓ ⌈4·q·T⌉₊ ≤ RB` for all loss sequences
  `ℓ`, there is a homogeneous machine `M` with `M.memBits ≤ MB.memBits + c·Lg n T^k` and
  `regret M ℓ T ≤ c·Lg n T^k·(√(n·T/q) + RB)` for all `ℓ`.
- `Pool.P0161.main : DZStep c k → MinimaxPolylogAchievable` (P0001's target: homogeneous family, `MemoryBound`,
  `RegretBound` with `C'·√(nT)·log(nT)^k'`, all `1 ≤ n ≤ T`).
- `Pool.P0161.converse : MinimaxPolylogAchievable → ∃ c k, DZStep c k`.

CLAIM: Pool.P0161.main | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on DZStep c k | If one Design-Z level (arbitrary homogeneous base, horizon extension ⌈4qT⌉ → T, polylog loss) exists, then homogeneous polylog-memory machines with regret C'√(nT)log(nT)^{2k} exist for all 1 ≤ n ≤ T.

## Proof (`Pool/P0161/Recursion.lean`)

- `Pool.P0161.exists_machine`: fix `1 ≤ n ≤ T`, `Λ := max c 1 · Lg(n,T)^k ≥ 1`. For every horizon `H ≤ T` there is
  a homogeneous machine with `memBits ≤ log₂H · Λ` (Nat.log) and regret `≤ 12Λ²√(nH)` on every sequence. Strong
  induction on `H`:
  - `H ≤ (12Λ²)²·n`: the one-state machine `triv` (0 bits, regret `≤ H ≤ 12Λ²√(nH)`);
  - otherwise one step with the **constant** `q = 1/(32Λ²)` applied to the machine for `H' = ⌈4qH⌉ ≤ H/2`:
    `q ≥ n/H`, `q·c·Lg(n,H)^k ≤ 1/(32Λ) ≤ 1`, and `H' ≤ 8qH` give
    `Λ(√(nH/q) + 12Λ²√(nH')) ≤ Λ(6Λ√(nH) + 6Λ√(nH)) = 12Λ²√(nH)` (`step_arith`). The bound is a **fixed point**:
    constants do not compound with depth. Memory grows by `≤ Λ` per halving of the horizon.
- `Pool.P0161.minimax_of_DZStep`: for `2 ≤ n ≤ T`, `log(nT) ≥ 1` turns `Λ ≤ max c 1·2^k·log(nT)^k` and
  `log₂T ≤ 2 log(nT)`; memory `≤ 2·max c 1·2^k·log(nT)^{k+1}`, regret `≤ 12·(max c 1)²·4^k·√(nT)·log(nT)^{2k}`.
  For `n = 1`, `triv` (regret `0` by `regret_one`, 0 bits).
- `Pool.P0161.dzstep_of_minimax`: the converse, with `c = max C 0 + max C' 0 + 1`, `k + k'`; it uses `RB ≥ 0`
  (P0144's `regret_zero_seq`) and `q ≤ 1`.

**Remark on P0150 §4.** P0150 solves the recursion from the trivial base at the top horizon with a level-dependent
`q_k → 0` (exponents `σ_k`, depth `⌈log₂log₂T⌉+1`). Induction on the horizon is simpler: starting from horizons
`≤ polylog·n`, where the trivial machine already has regret `Õ(√(nH))`, a CONSTANT `q = 1/polylog` suffices, with
nesting depth `≈ log T / log(1/q)`. So a Design-Z formalisation only needs its step at `q = 1/polylog`, that is,
probe/BASE rates `x_max = 1/polylog`. P0150's capped-thread analysis is then needed only for a few coarse threads.

## Tests (`Pool/P0161/Tests.lean`)

- `not_dzstep_zero` (**negative control**): `¬ DZStep 0 0`. With `c = 0` the step would give a 2-arm machine with
  regret `≤ 0` over 2 rounds on every sequence. The round-0 arm law does not depend on the losses, so on one of
  the two sequences "only arm 0 (resp. 1) loses at round 0" the regret is `≥ 1/2` (`regret_ge_round0`). So the
  interface is not vacuous: its constants carry content.
- `step_hyp_satisfiable` (**positive control**): `n/T ≤ q` and `q·c·Lg^k ≤ 1` hold together (`n = 2, T = 16, c = 1,
  k = 1, q = 1/5`). (Inside the proof, the hypotheses are met at every step with `q = 1/(32Λ²)`.)
- `regret_one`: with one arm every machine has regret `0`.

## Why it matters

- It fixes the **target statement for the Design-Z formalisation** (S1–S5 of P0136, N1–N5 of P0150): prove `DZStep`
  for some polylog `c·Lg^k`. A base is a parameter (P0151), and only constant `q = 1/polylog` is needed.
- It removes the depth/constant bookkeeping (P0150 §4) from the critical path: kernel-checked here.
