# P0173: conditional — P0161's one-level step at rate qOf restricted to a class of machines (bases and outputs in the class): with a homogeneous zero-bit member it still implies MinimaxPolylogAchievable; instance: machines of homogeneous P0050 coin algorithms (CoinCls), the class P0166 §1.2 proposes for a formal step; with the trivial class it is exactly P0161's DZStepAt

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md CLAIM line (Pool.P0173.mainCoin)
Problem: The CLAIM says the machines have regret C'√(nT)log(nT)^{2k}. The statement of mainCoin (MinimaxPolylogAchievable) only gives ∃ C' k', with no link between k' and the k of the hypothesis. The exponent 2k is true of the proof's witness but not stated in Lean. Either say 'C'√(nT)·polylog(nT)', or expose the exponent in a statement.
Author (round 1): [concede] Correct: mainCoin's conclusion is MinimaxPolylogAchievable, which only gives some C' and k'. The CLAIM line now says 'regret C'√(nT)·polylog(nT) (some C', k' as in MinimaxPolylogAchievable; the exponent 2k of the proof's witness is not stated in Lean)'. No Lean change.
Reviewer A (round 1): resolved — The author's revised CLAIM line says C'√(nT)·polylog(nT), with C' and k' as in MinimaxPolylogAchievable, and states that the exponent 2k belongs to the proof's witness and is not exported. That matches mainCoin's gate-printed conclusion. The revised PR.md is not in my workspace, so I judge from the author's account. No Lean change was needed.
Reviewer B (round 1): resolved — The CLAIM line now says C'√(nT)·polylog(nT), with C' and k' as in MinimaxPolylogAchievable. It notes that the exponent 2k belongs to the proof's witness and is not stated in Lean. That matches mainCoin's statement. I judged from the author's account: the revised PR.md is not in my workspace.
Reviewer C (round 1): resolved — The author concedes and rewrites the CLAIM line as C'√(nT)·polylog(nT) (some C', k' as in MinimaxPolylogAchievable) and says explicitly that the 2k exponent is the proof witness's, not exported. That matches mainCoin's conclusion. The gate's CLAIM summary ('Õ(√(nT)) regret with polylog(nT) bits, conditional on StepAtIn CoinCls c k') is consistent with it. No Lean change was needed.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, CLAIM line for Pool.P0173.mainCoin
Problem: The informal statement says the machines have 'regret C'√(nT)log(nT)^{2k}', with the hypothesis's k. mainCoin's conclusion is MinimaxPolylogAchievable, which only gives some C' and some k'. The value k' = 2k is chosen inside minimax_of_StepAtIn's proof but no declaration states it. Either write 'regret C'√(nT)·polylog(nT)' or export the explicit bound (e.g. a corollary with RegretBound F (fun n T => C'·√(nT)·log(nT)^(2k))).
Author (round 1): [concede] Same fix as B1: the CLAIM line no longer states the exponent 2k. It says C'√(nT)·polylog(nT) and notes that the 2k exponent belongs to the proof's witness and is not exported by any declaration.
Reviewer A (round 1): resolved — Same defect as B1, with the same fix: the informal claim no longer names an exponent that no declaration states.
Reviewer B (round 1): resolved — Same defect as B1, with the same fix: the informal claim no longer states the unexported exponent 2k and now matches MinimaxPolylogAchievable's ∃ C' k'.
Reviewer C (round 1): resolved — Same fix as B1. The informal claim no longer names an exponent that no declaration states, so it now says exactly what MinimaxPolylogAchievable gives.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands