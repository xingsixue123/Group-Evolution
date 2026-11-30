type: definition
title: The round-level process of P0166's one-level step on P0176's PER-THREAD process dzRun (units = rounds, so P0150's thread-dependent probe rates are expressible, unlike P0181): round kinds BASE / exploitation / slot k of thread j with weights wB, wE, x_j; BASE and its estimate B̂; the pool = dzRun (B = 1, fake increment Bm = 1) with rule (b″) gated to multiples of B_min reading B̂; abstract ALG; the plays; causality and the per-round identity C1 for the weighted round loss condLoss = wB·bPol + wE·aPol + Σ_s x_{thread s}·slotVal_s (condLoss = E[loss_u | past] only when the round weights form a law, ParD.IsLaw; then condLoss ∈ [0,1])
tags: definition, process, threads, upper-bound
depends: P0176, P0181, P0156, P0065, P0050, P0092, P0173

**Why.** P0181 (merged) defines the round-level process on P0156's `zRun`. Its layout `occ` has no unit argument, so a
member's observation rate cannot depend on its current thread, and P0181's PR.md says P0150's thread-dependent rates
are not expressible. They are needed: with one rate `x` for all threads, a junk member of a fine thread is probed at
rate `x` for its whole life, and summing over threads gives a probing cost of order `D·x·T` (P0150 §1).
P0176 (merged) defines the per-thread process `dzRun` (slot `k` of thread `j` observed with weight `x_j`), and the recent
analyses are for it (P0185 bad count, P0191 concentration, P0176 in-law step). This PR is P0181 for `dzRun`. BASE,
ALG and the plays are added, so that C1 and the machine (P0166's C10) have a concrete process.

**Limitations first.**
- **Units are rounds** (`dzRun` with `B = 1`). The fake increment of a retired copy is `Bm = 1`. This satisfies P0176's
  domination note `Bm ≥ B`, but nothing here uses it. The copy losses are `ℓr u x = ℓ_u(arm x)` (fixed, oblivious).
  (b″) is checked only at multiples of `Bmin` (gate `Bmin ∣ u + 1`), as in P0181.
- **Weights and intended parameters are NOT fields of `ParD`.** `wB`, `wE`, `x_j` are free reals; `condLoss` is the
  expected loss of round `u` given the past only under `Pool.P0194.ParD.IsLaw` (`wB, wE, x_j ≥ 0`,
  `wB + wE + Σ_j sl_j·x_j = 1`); for other weights it is just a weighted sum (reviewers' evidence: `wB = 2` gives
  `condLoss = 2`). C1 holds for all weights. Likewise the slot data `ℓ/x_j` are unbiased loss estimates only when each
  member holds at most one slot of its thread (`ParD.OneSlot`; with `m` slots their mean is `m·L`), `B̂` is unbiased
  for BASE's policy loss only for `cB = 1/wB`, and BASE is run with its round-0 rules, which is its own behaviour only
  if it is homogeneous (P0173's `CoinHom`). `Pool.P0194.ParD.Intended` bundles these four conditions; downstream
  steps must assume it.
- **Retirement rule.** `rhD` reads BASE's estimate `Bh`, which depends on the round coins (BASE rounds and BASE's
  coins). P0176/P0185's lemmas are stated for a FIXED rule. Using them here needs a conditioning step, as for
  P0181/P0170. Not done here.
- No regret bound, no machine, no coin law over prefixes, no ALG instance, no link `bPol` ↔ P0055 (P0189 does C2 for
  P0181's process; its analogue here is not done).

**Definitions (`Pool/P0194/Proc.lean`).**
- `Pool.P0194.ParD n ι`: pool parameters (`E thr0 θ R K D Lv Bt lev`), slots per thread `sl`, slot weight per thread
  `xr`, per-thread layout `lay` (P0176's type), `arm`, round weights `wB` `wE`, B̂'s factor `cB`, `Bmin`, margins `Λ`,
  BASE `AB : Pool.P0050.CoinAlg n` (rules at round `0`; meant to be homogeneous), ALG (`N`, `σA`, `sA0`, `draw`, `updA`). Two Prop fields:
  `lay_mem` (the layout places only members of the given set) and `draw_mem` (ALG draws only from its active set or
  the meta-arm).
- Round kinds `Pool.P0194.Kd P = Option (Pool.P0176.RT D sl)`: `none` = BASE round, `some none` = exploitation round,
  `some (some ⟨j, k⟩)` = slot `k` of thread `j`. Round coins `Pool.P0194.RC P = Kd × Fin N × AB.Y × AB.Z`.
  `isB`, `isE`.
- `sB`, `bAct`, `Bh` (BASE, updated on BASE rounds; `Bh` adds `cB·ℓ_u(bAct u)` on BASE rounds).
- `ℓr`, `zc` (P0176's slot coin of unit `u`: `κ.getD none`, so BASE and exploitation rounds are P0176's `none`),
  `rhD` (rule (b″): `E x ≤ u`, `Bmin ∣ u+1`, `Λ x u ≤ (data since entry) − (Bh since entry)`).
- **`Pool.P0194.pool`** = P0176's `dzRun Lv sl 1 1 xr ℓr rhD E thr0 θ R K Bt lev lay zc ωs φ`; `sp` (start pools),
  `active` (start-pool members not retired), `armOf`, `sA` (ALG, updated on exploitation rounds with its draw and the
  played loss), `algCh`, `occAtS` (the active occupant of slot `s`), **`play`**:
  - BASE round: BASE's action;
  - exploitation round: ALG's draw (`none` = BASE's action);
  - slot round: the active occupant's arm, else BASE's action.

- Well-formedness predicates (not imposed): `Pool.P0194.ParD.IsLaw` (the round weights form a law),
  `Pool.P0194.ParD.OneSlot` (at most one slot per member in each thread layout), `Pool.P0194.ParD.Intended`
  (`IsLaw ∧ cB·wB = 1 ∧ OneSlot ∧ CoinHom AB`).

**Proved.**
- Causality, with `Agree P ω ω' u` (coins agree before `u`): `sB_congr`, `Bh_congr`, `pool_congr` (via P0181's
  `gRun_congr_upd`), `sp_congr`, `active_congr`, `sA_congr`, `occAtS_congr` (state before `u` reads coins `< u`), and
  `bAct_congr`, `armOf_congr`, `algCh_congr`, `play_congr` (round-`u` quantities read coins `≤ u`).
- `Pool.P0194.play_update`: the play at round `u` with the round-`u` coin redrawn, in closed form.
- **`Pool.P0194.condLoss_eq` (C1).** With `wR rc = wK(κ)·(1/N)·μ(yB)·ν(zB)` (`wK` = `wB`, `wE`, `x_j`) and `N > 0`:
  `condLoss = wB·bPol + wE·aPol + Σ_s x_{s.1}·slotVal s`. Here `bPol` is BASE's policy loss, `aPol` is ALG's policy
  loss (average over the draw coin and BASE's action coin), and `slotVal s` is the active occupant's loss of slot `s`,
  or `bPol` if the slot is empty or retired. This is an identity for all weights.
- Under `ParD.IsLaw` (and `N > 0`): `Pool.P0194.wR_nonneg`, **`Pool.P0194.sum_wR`** (the round-coin weights sum to
  `1`, i.e. form a probability law; via `Pool.P0194.sum_wK`), and **`Pool.P0194.condLoss_mem_Icc`**
  (`0 ≤ condLoss ≤ 1`), so `condLoss` is then the expected loss of round `u` given the earlier coins.

**Tests (`Pool/P0194/Tests.lean`).** One copy (arm `0`), one thread with one slot holding it when it is a member,
`x = 1/2`, `wB = wE = 1/4`, `cB = 1/wB = 4`, constant BASE on arm `1`, ALG always choosing the meta-arm, margin `−1`.
- `base_round`, `exploit_meta` (positive controls): BASE and exploitation(meta-arm) rounds play BASE's arm `1`.
- `slot_member` (positive control): a slot round 0 plays the member's arm `0`. Its data after round 0 are the played
  loss divided by `x = 1/2` (P0176's importance weight).
- `retire_fires` (positive control): after a slot round 0, (b″) fires (margin `−1`, no BASE round) and the copy is
  retired at round 1.
- `retired_not_played` (negative control): a slot round 1 then plays BASE's arm `1`, not the retired copy's `0`.
- `slot_unsampled` (negative control): if the copy is not sampled, a slot round plays BASE's arm `1`.
- `par_intended` (positive control): the test instance satisfies `ParD.Intended`; hence `condLoss_test`
  (`condLoss ∈ [0, 1]`). `not_law` (negative control): the same instance with `wB = 2` is not a law.
- `no_retire_offgrid` (negative control for the `Bmin` gate): with `Bmin = 2`, after the same slot round 0 as in
  `retire_fires` the copy is NOT retired at round 1 (`¬ 2 ∣ 1`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
