type: lemma
title: Concentration of BASE's estimate B̂ in P0194's per-thread round-level process (the BASE half of the (b″) check bound; P0203 is the slot half): with cB·wB = 1 under a law of round kinds, B̂'s increments are unbiased for bPol whatever the pool does, and with probability ≥ 1 − 2(T+1)²e^{−L} over P0194's round coins, for every interval [a,b) ⊆ [0,T), |Σ_{[a,b)} (B̂ increment − bPol)| < widV((b−a)·cB, max(1, cB), L); B̂ only, no combination with the slot data yet
tags: concentration, probing, upper-bound
depends: P0194, P0203, P0158

**Why.** P0209 (merged) bounds P0194's probing term pathwise under a check hypothesis: a copy's true gap since
entry (Σ (ℓ_u(x) − bPol_u)) is ≤ M x at the (b″) check boundaries. Rule (b″) compares the copy's data since entry
with BASE's estimate B̂ since entry. Discharging the check hypothesis therefore needs concentration of two things:
- the slot data around ℓ, which P0203 (merged) provides;
- B̂ around Σ bPol, which this PR provides.

**Main results** (`Pool/P0216/BConc.lean`).
- `Pool.P0216.incBD`: B̂'s increment at round `u`: `cB·ℓ_u(bAct_u)` on BASE rounds, else `0`.
  `Pool.P0216.Bh_sum`: `Bh m − Bh a = Σ_{[a,m)} incBD` (pathwise).
- `Pool.P0216.sum_wR_baseD`: averaging a BASE-only quantity of BASE's action coin over P0194's round-coin weights
  gives `wB · Σ_y μ(y)·G(y)`.
- `Pool.P0216.cB_ge_one`: under `ParD.IsLaw` and `cB·wB = 1`, we have `cB ≥ 1` and `wB > 0`.
- `Pool.P0216.incrV_DB`: the centred increments `DB = incBD − bPol` (on coin prefixes, P0203's `extD`) satisfy P0158's
  `IncrV` with range `cB` and second moment `≤ cB`, and `DB ≥ −cB`. No gate is needed: B̂ is unbiased at every
  round, so the mean-zero step holds on every prefix.
- `Pool.P0216.mean_DB`: for any `cB` (no `cB·wB = 1`), the conditional mean of `DB` given the prefix is
  `(cB·wB − 1)·bPol`, so `DB` is centred exactly when `cB·wB = 1` (or `bPol = 0`).
- `Pool.P0216.prob_not_goodB`: P0158's two-sided all-interval good event `GoodV` for `DB` (gate `true`, variance
  proxy `cB`, range `rmax1 = max(1, cB)`) fails with probability `≤ 2(T+1)²e^{−L}` under P0203's PMF `nuD`.
- `Pool.P0216.goodB_run`: on the good event of the prefix `pre ω T` (P0203's `pre`) of a full coin sequence, for
  every `a ≤ b ≤ T`, `|Σ_{u∈[a,b)} (incBD ω u − bPol ω u)| < widV(Σ_{[a,b)} cB, rmax1 (fun _ => cB) a b, L)`. It
  uses `DB_pre` (the prefix increment equals the run's own quantity).

**Tests** (`Pool/P0216/Tests.lean`). On P0194's test instance (`wB = 1/4`, `cB = 4`):
- `cB_ge_one_par`.
- `goodB_instance`: `prob_not_goodB` at `L = 1`. This is a **joint satisfiability check only**: the bound
  `2(T+1)²e^{−1}` is ≥ 1.
- `goodB_large` (**informative**): at `L = 2·log(T+1) + 5` the good event fails with probability ≤ 2e^{−5} < 1 for
  every `T` (`bound_large`, `two_exp_neg_five_lt_one`).
- `goodB_run_par`: `goodB_run` instantiated (interval `[0, T)`).
- Negative control. `mean_DB` (in `BConc.lean`, for any `cB`) computes the conditional mean of the centred increment
  as `(cB·wB − 1)·bPol`. On `par1` = the instance with `cB = 1` (`hcw_fails`: `cB·wB = 1/4 ≠ 1`) and all losses
  equal to 1:
  - `bias_par1` shows this mean is `−3/4` at every round, so `B̂` is biased.
  - `not_incrV_par1` shows that P0158's `IncrV` (its mean-zero field) fails for every range and variance.

**Limitations.** This is B̂ only. Combining it with P0203 into P0209's check bound needs three more steps, none done
here: (b″) did not fire at the check, the two good events, and the identification of the rule's data with the slot
estimate (P0203's `slotEst_eq_inc`). The range `cB = 1/wB` enters the width linearly (`2·cB·L`), which is the
natural scale of a single BASE observation.
