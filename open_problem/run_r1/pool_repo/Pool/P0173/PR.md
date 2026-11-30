type: conditional
title: P0161's one-level step at rate qOf restricted to a class of machines (bases and outputs in the class): with a homogeneous zero-bit member it still implies MinimaxPolylogAchievable; instance: machines of homogeneous P0050 coin algorithms (CoinCls), the class P0166 §1.2 proposes for a formal step; with the trivial class it is exactly P0161's DZStepAt
tags: upper-bound, recursion, coin-model, interface
depends: P0161, P0050, P0166

**Limitations first.**
- **No new rate.** This is P0161's horizon recursion (`Pool.P0161.exists_machine`) with a class predicate carried
  along. The hypothesis `StepAtIn Cls c k` is not proved for any class here. Like P0161's `DZStepAt` it is a
  sufficient condition for the target; for the trivial class it *is* `DZStepAt` (`Pool.P0173.stepAtIn_true`), so it
  is equivalent to the target there (P0161's `converseAt`). For `CoinCls` no converse is proved.
- Why a class: P0166 §1.2 plans a formal step whose base is a homogeneous P0050 coin algorithm, because the group's
  coin-model concentration tools (P0092, P0139, P0146, P0149, P0158) need coin-realised plays, and an arbitrary PMF
  machine has none. P0161's recursion only feeds the trivial machine and machines produced by the step, so the step
  is needed only for bases in such a class, provided the step's outputs are in the class too.

## Statement (`Pool/P0173/Statement.lean`, definitions in `Pool/P0173/StepClass.lean`)
- `Pool.P0173.StepAtIn Cls c k`: P0161's `DZStepAt c k` (rate `qOf c k n T = 1/(32Λ²)`, base horizon
  `⌈4·qOf·T⌉`, `c·Lg^k` more bits, regret `≤ c·Lg^k(√(nT/qOf) + RB)`, required when `n/T ≤ qOf`) with `Cls MB` for the
  base and `Cls M` for the output.
- `Pool.P0173.mainIn`: `StepAtIn Cls c k` and, for every `n ≥ 1`, some `M0` with `Cls M0`, homogeneous,
  `memBits ≤ 0`, imply `MinimaxPolylogAchievable`.
- `Pool.P0173.CoinHom A` (P0050 coin algorithm whose `act`/`upd` do not depend on the round), `Pool.P0173.CoinCls M`
  (`∃ A, CoinHom A ∧ M = A.toMachine`), `Pool.P0173.mainCoin`: `StepAtIn CoinCls c k → MinimaxPolylogAchievable`.

CLAIM: Pool.P0173.mainCoin | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on StepAtIn CoinCls c k | If P0161's one-level step at rate qOf holds for homogeneous coin-algorithm bases with coin-algorithm outputs, then homogeneous polylog-memory machines with regret C'√(nT)·polylog(nT) (some C', k' as in MinimaxPolylogAchievable; the exponent 2k of the proof's witness is not stated in Lean) exist for all 1 ≤ n ≤ T.

## Proof (`Pool/P0173/StepClass.lean`)
- `Pool.P0173.exists_machineIn`: P0161's strong induction on the horizon, verbatim, with `Cls` in the invariant; the
  small horizons use the zero-bit member `M0` (regret `≤ H` by `Pool.P0001.regret_le`) instead of `triv`.
- `Pool.P0173.minimax_of_StepAtIn`: P0161's `minimax_of_DZStepAt` with `exists_machineIn`.
- `Pool.P0173.toMachine_isHomogeneous`: a `CoinHom` coin algorithm gives a homogeneous P0001 machine.
- `Pool.P0173.coinCls_zero`: the all-`Unit` coin algorithm (`trivCoin`) is a homogeneous zero-bit member of `CoinCls`
  (`toMachine` stores the action coin, so its state type is `Unit × Unit`).
- `Pool.P0173.stepAtIn_true`: `StepAtIn (fun _ => True) c k ↔ DZStepAt c k`.

## Tests (`Pool/P0173/Tests.lean`)
- `empty_class_step` / `empty_class_no_zero` (negative control): for the empty class the step holds vacuously for every
  `c, k` but no zero-bit member exists. So the zero-bit hypothesis of `mainIn` is what prevents a vacuous conclusion.
- `true_class` (positive control): the trivial class gives back `DZStepAt`.
- `trivCoin_mem`: the all-`Unit` coin algorithm is in `CoinCls` with 0 bits.
