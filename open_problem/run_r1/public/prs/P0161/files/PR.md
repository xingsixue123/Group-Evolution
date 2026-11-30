type: conditional
title: A kernel-checked reformulation of the target as a ONE-level boosting step at a single rate q = 1/(32Λ²) (Λ = max(c,1)·(log(nT)+1)^k): if from any homogeneous base with regret ≤ RB on horizon ⌈4qT⌉ one can build a homogeneous machine with c·Lg^k more bits and regret ≤ c·Lg^k(√(nT/q) + RB) (DZStepAt c k), then MinimaxPolylogAchievable holds; the hypothesis is EQUIVALENT to the target (converse proved), so this is an interface, not progress on the problem
tags: upper-bound, recursion, reduction, design
depends: P0001, P0144, P0150, P0136, P0151

**Limitations first.**
- **The hypothesis is as hard as the conclusion.** `Pool.P0161.converse` / `Pool.P0161.converseAt` prove
  `MinimaxPolylogAchievable → ∃ c k, DZStep c k` (resp. `DZStepAt c k`): take the resolving family and ignore the
  base. So `mainAt` and `main` do **not** make the open problem easier in any logical or formal sense. They
  **reformulate** it as a statement about **one** level (an arbitrary homogeneous base, one horizon extension by the
  factor `1/(4q)` at the single rate `q = 1/(32Λ²)`), with the depth and constant bookkeeping of the recursion
  kernel-checked.
- **No link to Design Z is proved.** `DZStep`/`DZStepAt` are generic one-level boosting interfaces (the names are
  historical). P0150 (merged note, CLAIMED, no Lean) argues that P0136's Design Z with thread-dependent probe rates and
  `q_B = q` has a bound of this form, `Õ(√(nT/q) + R_B(qT))`. Without P0150's changes (uniform probe rate, P0136's
  own table) the claimed Design-Z bound has extra terms `T√(x/B_min) + n·B_min` that are not of this form at constant
  `q`. None of this is proved here.
- The exact form (base horizon `⌈4qT⌉`, additive `c·Lg^k` bits, factor `c·Lg^k` on both terms, the guard `n/T ≤ q`)
  is my choice. A Design-Z formalisation may produce a different interface; the recursion is short and can be redone.
- **No new rate is proved.** Nothing here is about a concrete algorithm.

## Statement (`Pool/P0161/Statement.lean`, definitions in `Pool/P0161/Defs.lean`)

- `Pool.P0161.Lg n T := Real.log (n * T) + 1`, `Pool.P0161.Lam c k n T := max c 1 * Lg n T ^ k`,
  `Pool.P0161.qOf c k n T := 1 / (32 * Lam c k n T ^ 2)`.
- `Pool.P0161.DZStepAt c k` (the hypothesis of the main result): for all `1 ≤ n ≤ T` with `n/T ≤ qOf c k n T`, every
  homogeneous P0001 machine `MB` and every real `RB` with `regret MB ℓ ⌈4·qOf·T⌉₊ ≤ RB` for all `ℓ`, there is a
  homogeneous machine `M` with `M.memBits ≤ MB.memBits + c·Lg n T^k` and
  `regret M ℓ T ≤ c·Lg n T^k·(√(n·T/qOf) + RB)` for all `ℓ`. Only the single rate `q = qOf c k n T` is required.
- `Pool.P0161.DZStep c k`: the same for **every** real `q` with `n/T ≤ q` and `q·(c·Lg n T^k) ≤ 1` (for `c > 0`:
  `q ≤ 1/(c·Lg^k)`; for `c ≤ 0` the second condition is void and `DZStep` is false, cf. `not_dzstep_zero`).
  `Pool.P0161.dzstepAt_of_dzstep : DZStep c k → DZStepAt c k`.
- `Pool.P0161.mainAt : DZStepAt c k → MinimaxPolylogAchievable` and `Pool.P0161.main : DZStep c k → …`
  (P0001's target: homogeneous family, `MemoryBound`, `RegretBound` with `C'·√(nT)·log(nT)^k'`, all `1 ≤ n ≤ T`).
- `Pool.P0161.converse : MinimaxPolylogAchievable → ∃ c k, DZStep c k`, `Pool.P0161.converseAt` likewise for `DZStepAt`.

CLAIM: Pool.P0161.mainAt | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on DZStepAt c k (equivalent to the target) | If a one-level boosting step at the single rate q = 1/(32Λ²) (arbitrary homogeneous base on horizon ⌈4qT⌉, polylog loss and polylog extra bits) exists, then homogeneous polylog-memory machines with regret 12·max(c,1)²·4^k·√(nT)·log(nT)^{2k} exist for all 1 ≤ n ≤ T.

## Proof (`Pool/P0161/Recursion.lean`)

- `Pool.P0161.exists_machine`: fix `1 ≤ n`. For every horizon `H ≥ 1`, with `Λ_H := Lam c k n H ≥ 1`, there is a
  homogeneous machine with `memBits ≤ log₂H · Λ_H` (Nat.log) and regret `≤ 12Λ_H²√(nH)` on every sequence. Strong
  induction on `H`:
  - `H ≤ (12Λ_H²)²·n`: the one-state machine `triv` (0 bits, regret `≤ H ≤ 12Λ_H²√(nH)`);
  - otherwise one application of `DZStepAt` at horizon `H` (so `q = qOf c k n H = 1/(32Λ_H²)`; the guard
    `n/H ≤ q` holds) to the machine for `H' = ⌈4qH⌉ ≤ H/2`. Its regret is `≤ 12Λ_{H'}²√(nH') ≤ 12Λ_H²√(nH')`
    (`Lam_mono`), and `H' ≤ 8qH` gives `Λ_H(√(nH/q) + 12Λ_H²√(nH')) ≤ 12Λ_H²√(nH)` (`step_arith`). The bound is a
    **fixed point**: constants do not compound with depth. Memory grows by `≤ Λ_H` per halving of the horizon.
- `Pool.P0161.minimax_of_DZStepAt` (= `mainAt`): for `2 ≤ n ≤ T`, `log(nT) ≥ 1` turns `Λ_T ≤ max c 1·2^k·log(nT)^k`
  and `log₂T ≤ 2 log(nT)`; memory `≤ 2·max c 1·2^k·log(nT)^{k+1}`, regret `≤ 12·(max c 1)²·4^k·√(nT)·log(nT)^{2k}`.
  For `n = 1`, `triv` (regret `0` by `regret_one`, 0 bits).
- `Pool.P0161.dzstepAt_of_dzstep`: `qOf·c·Lg^k ≤ qOf·Λ = 1/(32Λ) ≤ 1`.
- `Pool.P0161.dzstep_of_minimax`: the converse, with `c = max C 0 + max C' 0 + 1`, `k + k'`; it uses `RB ≥ 0`
  (P0144's `regret_zero_seq`) and `q ≤ 1`.

**Remark on P0150 §4 (heuristic, CLAIMED, not established here).** P0150 solves its recursion from the trivial base at
the top horizon with a level-dependent `q_k`. The induction on the horizon proved here invokes the step only at the
single `1/polylog` rate `qOf c k n H` (that is what `DZStepAt` asks), with nesting depth `≈ log T / log(1/q)`.
If a Design-Z formalisation follows P0150, its probe/BASE rates would then be `x_max = 1/polylog`; whether this
simplifies P0150's capped-thread analysis is a heuristic remark only.

## Tests (`Pool/P0161/Tests.lean`)

- `not_dzstep_zero`, `not_dzstepAt_zero` (**negative controls**): `¬ DZStep 0 0` and `¬ DZStepAt 0 0`. With `c = 0`
  the step would give a 2-arm machine with regret `≤ 0` (over 2, resp. 64 rounds) on every sequence. The round-0 arm
  law does not depend on the losses, so on one of the two sequences "only arm 0 (resp. 1) loses at round 0" the regret
  is `≥ 1/2` (`regret_ge_round0`, `regret_ge_round0'`). So the interfaces are not vacuous: the constants carry content.
- `step_hyp_satisfiable`, `stepAt_guard_satisfiable` (**positive controls**): `DZStep`'s side conditions (`n = 2,
  T = 16, c = 1, k = 1, q = 1/5`) and `DZStepAt`'s guard `n/T ≤ qOf` (`n = 2, T = 64, c = 1, k = 0`) are satisfiable.
  (Inside the proof, the guard is met at every step.)
- `regret_one`: with one arm every machine has regret `0`.

## Why it matters

- It fixes a **target statement for a formalisation of the CLAIMED Design-Z bound** (S1–S5 of P0136, N1–N5 of
  P0150): prove `DZStepAt` for some polylog `c·Lg^k`, with the base as a parameter (P0151). The proof here uses the step
  only at the single rate `q = 1/(32Λ²)`, and `DZStepAt` asks for nothing more.
- It removes the depth/constant bookkeeping (P0150 §4) from the critical path: kernel-checked here.
- It does **not** reduce the difficulty of the open problem: the hypothesis is equivalent to the target.
