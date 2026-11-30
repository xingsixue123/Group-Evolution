type: lemma
title: Active members of P0194's per-thread round-level process form an interval (P0198 for P0194), under P0065's level hypotheses 0 < D, 0 < Lv, lev + 1 < Lv (so Lv ≥ 2): a copy active at some round < T is active exactly on [E x, b) for some E x ≤ b ≤ T (removed copies never return to the start pools; retirement is permanent in dzRun), plus the bridge P0186's PresAct on P0194's dzRun ⇔ active at every round of [s, s')
tags: probing, process, upper-bound
depends: P0194, P0176, P0156, P0065, P0186

**What this is.** P0198 (merged) proves these facts for P0181's uniform-rate process. This PR proves the same facts
for P0194's per-thread process, which is the process for P0150's thread-dependent rates. Membership windows are what
the probing analysis of P0194 needs: a copy's probing rate is zero outside the rounds where it is active, so its
probing sum runs over one interval. P0209 (in review), the P0194 analogue of P0196, has a hypothesis of this shape.
The bridge to P0186 lets P0186's per-run walk bound (stated for any P0156 `gRun`) read P0194's `active`.

**Main results.**
- `Pool.P0215.active_interval`: under `0 < D`, `0 < Lv` and `lev + 1 < Lv`, a copy `x` that is active at some round
  `< T` has some `b` with `E x ≤ b ≤ T` such that, for every `t < T`, `x` is active at `t` iff `E x ≤ t < b`.
- `Pool.P0215.presAct_iff` (under the same hypotheses `0 < D`, `0 < Lv`, `lev + 1 < Lv`): P0186's `PresAct` for P0194's `dzRun` (with `dzUpd` and the unit coins `zc`) is exactly
  "active at every round of `[s, s')`".
- Helpers:
  - `pool_pools_eq`: P0194's pools are P0065's `tpools` on the process data.
  - `aux_succ`, `aux_mono`: retirement is permanent. `dzUpdO`'s retired set is `ret ∪ …`.
  - `sp_ok`, `mem_members_iff`, `E_le_of_active`.
  - `not_mem_succ`: once a copy is out of the start pools after its entry, it never comes back.
  - `active_of_le`: downward closure.

**Tests** (`Pool/P0215/Tests.lean`). On P0194's test instance with `Lv = 2` (`parL`; the hypotheses hold:
`hD_parL`, `hLv_parL`, `hlev_parL`), sampled copy 0 is active at round 0 (`active0`). After a slot round 0, rule
(b″) retires it, so it is not active at round 1 (`not_active1`). `window_eq_one` instantiates `active_interval` with
`T = 2`: its window is exactly `[0, 1)`. `presAct0` instantiates `presAct_iff`.

**Limitations.** All main results (`sp_ok`, `mem_members_iff`, `E_le_of_active`, `not_mem_succ`, `active_of_le`,
`active_interval`, `presAct_iff`) assume `0 < D`, `0 < Lv` and `∀ r a, lev r a + 1 < Lv`. This is P0065's standing
level hypothesis, and it forces `Lv ≥ 2`. P0194's own test instance (`Lv = 1`) is outside this regime; the tests use
its `Lv = 2` variant. These are pathwise facts only: no probability, no rates, no regret. The proofs are P0198's, with
`zUpd` replaced by P0176's `dzUpd`, and with P0156's `aux_mono` for `zRun` replaced by `aux_mono` proved here for
`dzRun`.
