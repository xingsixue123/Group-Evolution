type: lemma
title: A FINITE-state ALG for P0194's process (P0230's twin, encoded as (capped learner time, capped grid index, ≤ S entries of capped per-level integer pairs)), with an explicit state count, and on every run where each active set before T has ≤ S − 1 copies (T ≤ 2^L, T ≤ KM, P0215's level hypotheses) its ALG choices, plays and ALG policy losses before T EQUAL those of P0225's self-rounding ALG; generic ALG-swap simulation lemma for P0194; not yet plugged into P0201/P0217
tags: finite-state, machine, design-z, learner, upper-bound
depends: P0230, P0225, P0212, P0102, P0194, P0215, P0179

**Why.** P0201's machine needs `Fintype P.σA`. P0212's ALG state (and P0225's) stores real sequences. P0230 proved
that P0225's self-rounding ALG `withAlgG … (ρStar …)` is computed exactly by an integer twin. This PR makes that twin
finite, with an explicit state count, and proves at the level of P0194's process that the finite twin plays exactly
as the self-rounding ALG on every run where the active sets fit. So P0201's machine can be instantiated with an ALG
that has a polylog-size state and the same plays as an ALG with a proven learner inequality (P0225's `learner_hyp`).

**Limitations first.**
- **Fitting runs only.** The equalities need, before `T`, `|active u| + 1 ≤ S` at every round (hypothesis `hfit`),
  `T ≤ 2^L`, `T ≤ KM`, and P0215's `0 < D`, `0 < Lv`, `lev + 1 < Lv`. `hfit` is not derived here from P0201's pool caps
  or P0217's `FitP`; that is a downstream step. Off fitting runs the twin's draws can differ, and the difference has
  to be paid by an overflow-probability term. **No bound on the probability of the fitting event, and no bound on the
  twin's loss off it, is given here**, so the finite machine's regret is not yet tied to the self-rounding ALG's.
- **Not plugged in.** No `MPar` is built with `withTwin`, and P0217's `algT` is not rewritten here. That needs the
  equality of `aPol` on the coin paths that fit, which is `aPol_twin`, plus an overflow term.
- **Most of the ALG line is for P0212's `withAlg`, not for this ALG.** P0224, P0226, P0227 are stated for
  `withAlg P … ρr` with a draw-blind `ρr`. The self-rounding rule reads the round's draw and bit, so those results do
  not apply verbatim to `PG = withAlgG … ρStar`. P0220 has been generalized to `withAlgG` (P0231). The others are not
  generalized here.
- **Memory is counted as a state count (`card_withTwin`), not in bits.** In bits it is
  `log₂(KM+1) + log₂(KLM+1) + S·log₂((|ι|+1)·((CM+1)(KLM+1))^{L+1} + 1)`, with `CM = KM·Bmx`, `KLM = KM·Imx`,
  `Bmx = ⌊G/(wE·γ)⌋₊`, `Imx = ⌊(η/G)·Bmx/ε⌋₊`. This is polylog when `S`, `L` are polylog and `KM`, `|ι|`, `G`, `1/γ`,
  `1/wE`, `1/ε` are polynomial. That last sentence is informal arithmetic, not a Lean statement.

**Generic ALG swap (`Swap.lean`).** `Pool.P0236.swapA P σ2 s2 dr up hm`: `P` with another ALG.
- `sB_swap`, `bAct_swap`, `Bh_swap`, `rhD_swap`, `pool_swap`, **`active_swap`**, `armOf_swap`, `occAtS_swap`: BASE, the
  pool and the active sets do not depend on the ALG (proved by induction: the recursive definitions are not
  definitionally equal for a variable round).
- **`Pool.P0236.sA_sim`**: if a relation `R` holds at the start, makes the draws agree and is preserved by the updates
  at every round where `Good` holds, and `Good` holds at every round `< T` of the run, then the two ALG states are
  related at every round `≤ T`. **`algCh_sim`**, **`play_sim`**, **`aPol_sim`**: then the ALG choices, the plays and the
  ALG policy losses agree at every round `< T`.

**Bounds and encoding (`Enc.lean`).**
- `logRatio_le'`, `inc_le'`, **`Pool.P0236.stS_le`**: P0102's integer run with losses `≤ Bm` before `u` has
  `kL u ≤ u·⌊η·Bm/ε⌋₊`, stored loss since wake `≤ u·Bm`, wake index `≤ kL u` (P0102's bounds were for losses `≤ 1`).
- **`Pool.P0236.bOfP_le`**: the integer IX losses are `≤ ⌊G/(wE·γ)⌋₊` (`γ, wE > 0`).
- `XE`, **`FS ι L S KM KLM CM`** (`Fin (KM+1) × Fin (KLM+1) × {s : Finset XE // s.card ≤ S}`), `capN`, `dec`,
  `entry`, `enc`. **`Pool.P0236.dec_enc`**: if `|ent| ≤ S` and nothing exceeds its cap, `dec (enc τ)` has `τ`'s learner
  time, grid index and level-`≤ L` data (`lwOf`). `rel_congr`: P0230's `Rel` only reads those.
- `card_small_le` (finsets of `≤ S` elements inject into `Fin S → Option X`), **`Pool.P0236.card_FS`**:
  `card FS ≤ (KM+1)(KLM+1)((|ι|+1)((CM+1)(KLM+1))^{L+1} + 1)^S`.

**The finite ALG (`Machine.lean`).**
- `card_Pk`, `drawOf_mem` (the twin draws only active copies or the meta-arm).
- `Bmx`, `Imx`, **`Pool.P0236.withTwin P η ε L N G γ wE S KM`** := `swapA` of `withAlgG … (ρStar …)` with state
  `FS ι L S KM (KM·Imx) (KM·Bmx)`, start `enc t0`, draw `drawOf N (pmargT … (dec φ) V)`, update
  `enc (updT … (dec φ) V ch bit)`. **`card_withTwin`**: its state count.
- `RelF` (P0230's `Inv`, P0230's `Rel` for the decoded state, integer losses `≤ Bmx`), `GoodF` (P0230's `HentV`,
  learner time `< 2^L`, `|V| + 1 ≤ S`, learner time `+ 1 ≤ KM`). `relF_start`, **`draw_sim`**, **`upd_sim`** (one
  exploitation round preserves `RelF`, with `0 < G`, `0 < γ`, `0 < wE`, `0 < ε`, `0 ≤ η`).

**Runs (`Run.lean`).** `PG` (abbrev for `withAlgG … ρStar`), `kE_le`.
- **`Pool.P0236.pr_written`**: the presence recorded at learner time `v` is `presOf` of the active set at the
  exploitation round of learner time `v`.
- **`Pool.P0236.hentV_run`**: under P0215's hypotheses `0 < D`, `0 < Lv`, `lev + 1 < Lv`, P0230's `HentV` holds at
  every round of every run (from P0215's `active_interval`).
- `good_run`, and the main statements **`Pool.P0236.algCh_twin`**, **`Pool.P0236.play_twin`**,
  **`Pool.P0236.aPol_twin`**: under `hfit`, `T ≤ 2^L`, `T ≤ KM`, P0215's hypotheses and the parameter signs, for every
  round `u < T`, `algCh`, `play` and `aPol` of `withTwin …` equal those of `PG …`, for the same coins.

**Tests (`Tests.lean`).**
- An `example` of `card_withTwin` at small parameters.
- A full instance of `play_twin` on P0215's test instance `parL` at horizon `T = 1` (`L = 0`, `S = 2`, `KM = 1`):
  round 0 only, from the start states, so no update step is exercised. Every hypothesis is discharged, including
  `hfit` (one copy).
- **Multi-round instances** of `play_twin` and `aPol_twin` on `parL` at horizon `T = 3`, round `u = 2` (`L = 2`,
  `S = 2`, `KM = 3`), for every coin path: up to two ALG updates have happened, so the run-level simulation through
  `upd_sim` (enc/dec) is used. Every hypothesis is discharged.
- `enc_drops` (negative): with `S = 0` the encoding drops a nonempty set of present experts, so `dec_enc`'s size
  hypothesis is needed.
- An `example` (negative): an inactive copy is never drawn by the twin.
