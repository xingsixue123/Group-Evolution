type: lemma
title: An integer twin of P0225's self-rounding ALG (abstract, still unbounded numbers): state = learner time, grid index kL, last present experts and per level (integer IX loss since wake, kL at wake); its marginal EQUALS the ALG's marginal and its integer IX losses are G × the ALG's, and one exploitation round preserves the correspondence, given that new active copies were never present before and learner time < 2^L; no finite type, no process, no memory bound yet
tags: learner, finite-state, design-z, hedge, upper-bound
depends: P0225, P0212, P0102, P0089, P0134, P0179, P0019

**Why.** P0201's machine needs a finite ALG state (P0212's `AState` stores real sequences). P0225 showed that a twin
needs a perturbation that sees the round's losses, and gave the self-rounding rule `ρ⋆`. This PR proves the
mathematical half of the twin: the ALG `withAlgG … (ρStar …)` (with `G ≥ 1`) can be run from integer data. Every
quantity it uses (the marginal, hence the draw, and the IX data) is a function of the learner time, one integer grid
index `kL`, and, for each expert present at the last learner time and each level `ℓ ≤ L`, two integers. A bounded
encoding into a finite type, and the process-level simulation, are the next step (separate PR).

**Limitations first.**
- Abstract: no `ParD`, no process run, no finite type, no bounds on the stored integers here. `TS` has `ℕ` fields and
  a function `dat`. The finite encoding (at most `|active| + 1` entries, capped integers) and its memory count are
  not done.
- Two run-level hypotheses are taken as arguments, not discharged:
  - `HentV σ V`: active copies that were not present at the previous learner time were never present before.
    For P0194's process this should follow from P0215 (active sets are intervals), not done here.
  - `σ.k < 2^L` (learner time below the dyadic horizon).
- `G ≥ 1` is needed (`0 < G`): the grid losses `ixA = ⌊G·x⌋₊/G` are then exactly integer multiples of `1/G`.
- The twin is proved only for P0225's `ρ⋆` ALG; other perturbation rules (for example P0212's draw-blind `ρr`) are
  not covered. The negative control `not_inv_pos` shows only that a state recording a positive perturbation violates
  `Inv` (self-rounding perturbations are `≤ 0`).

**Core (`Core.lean`).**
- `Pool.P0230.pw_scale`: P0089's weights read `η` and the losses only through their products.
- `Pool.P0230.cR b G = b/G`, and `kLr`, `lwr` (P0102's explicit integer run `stS` with learning rate `η/G` and
  integer losses `b`).
- **`Pool.P0230.selfRound_eq`**: if a perturbation sequence is self-rounding (P0225's `selfRho` of P0089's own weights
  and the round's data) at learner times `< K ≤ 2^L`, and copies never come back, then it IS P0102's rounding error
  `rho` of the integer run.
- **`Pool.P0230.selfRound_pw`**: then P0089's weights at every `t ≤ K` (`t < 2^L`) and present copy/level are
  P0102's integer weights `mw (η/G) ε kL lw`. `selfRound_awakeMass`: the awake mass is P0102's `mA`.
- `Pool.P0230.stS_congr`: P0102's run at time `u` reads the data of times `< u` only.

**The twin (`Twin.lean`).** `Pool.P0230.TS` (fields `k`, `kL`, `ent`, `dat`), `Pk V` (meta-arm and active copies),
`lwOf` (carried data if present at the last learner time and no new level-`ℓ` block, else `(0, kL)`: P0102's
`stepS`), `mwT = exp(−(η/G)·C + ε(kL − kw))`, `mAT`, `pmargT`, `drawOf` (P0179's draw of a marginal; `drawA_eq_drawOf`
is `rfl`), `bOfP`/`bT` (integer IX losses; `ixA_eq_bOfP`), `mA'T`, `incT`, `updT`, `t0`.

**Correspondence (`Corr.lean`).**
- `Pool.P0230.prH`, `prX`, `bH` (the ALG state's presence sets and integer losses), `Inv` (grid data,
  self-rounding perturbations, copies never come back), `HentV`, and `Rel σ τ` (same learner time; `τ.kL` and
  `lwOf τ f ℓ` for `ℓ ≤ L` are P0102's run of `σ`'s data at `σ.k`).
- **`Pool.P0230.pmargT_eq`**: `Inv σ`, `Rel σ τ`, `HentV σ V`, `σ.k < 2^L`, `0 < G` ⟹
  `pmargT … τ V = pmarg η L σ V`.
- **`Pool.P0230.drawOf_pmargT`**: the twin's draw is `drawA`. **`Pool.P0230.ixA_eq_bT`**: `ixA … = bT …/G`.
- **`Pool.P0230.inv_upd`** and **`Pool.P0230.rel_upd`**: under the same hypotheses, for every draw coin `d`, draw `ch`
  and loss bit `bit`, the ALG's update `P0225.updAG … (P0225.ρStar …)` and the twin's update `updT` preserve `Inv`
  and `Rel`.
- `Pool.P0230.inv_s0A`, `rel_s0A`: the initial states. Helpers: `hent_prX`, `self_prX`, `aw_prX_lt`, `cR_bH_lt`,
  `prH_upd_lt`, `prH_upd_k`, `bH_upd_lt`, `bH_upd_k`, `c_upd_k`, `floor_mul_div`.

**Tests (`Tests.lean`).**
- `pmargT_t0` (positive): at the start with no active copy, the twin puts mass `1` on the meta-arm.
- `pmargT_inactive` (negative): an inactive copy has twin marginal `0`.
- An `example` instance of `pmargT_eq` at the initial states, every hypothesis discharged.
- An `example`: one exploitation round from the start preserves `Inv` and `Rel` (`inv_upd`, `rel_upd`, with
  `ε = 1/8`, `G = 1`, `L = 1`).
- `not_inv_pos` (negative): a state whose recorded perturbation is `1 > 0` violates `Inv`, because self-rounding
  perturbations are `≤ 0`.
- Two chained rounds, the second from learner time 1. `Inv.self` has content there; `HentV` is discharged only
  trivially (at `k = 1` its conclusion is its hypothesis). No test has `k ≥ 2`, where `HentV` can fail:
  - `hentV1`: at learner time 1, `HentV` holds (trivially) for every active set;
  - `pmargT_eq_round2`: the correspondence at learner time 1 for any second-round active set;
  - `two_rounds`: `inv_upd` and `rel_upd` applied twice keep `Inv` and `Rel`;
  - instances for a copy entering at learner time 1 (`∅` then `{0}`) and for a copy active in both rounds (`{0}`
    twice), which exercises `lwOf`'s carried branch.
