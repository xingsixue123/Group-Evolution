type: lemma
title: IX (implicit-exploration) one-sided concentration in P0092's coin model, uniformly over intervals: for an item with predictable loss in [0,1] and any observation event, the gated IX estimate exceeds the gated true loss by ≥ L/(2γ) on some interval [a,b) ⊆ [0,T) with probability ≤ (T+1)²e^{−L}; prefix-closed good event for certificates
tags: concentration, exploration, coin-model, upper-bound
depends: P0047, P0092, P0139

**What this is.** A coin-model version of P0047 (which works on the state law of P0001 machines), made uniform over
all intervals and gated by item presence. It is infrastructure, and no regret bound follows from it alone.

**Why.** The certificates of P0108 §1 and of P0136 §3 (Design Z) need, for every chain member and for the BASE
meta-arm, that the exploitation learner's IX estimate on an interval does not exceed the true loss by more than
`log(·)/γ`. This must hold on every interval and for items that enter and leave. The designs are built in P0092/P0064's
coin representation (P0128's machine, P0139's concentration). P0047 is stated for P0001 machines, and only for prefixes.
This is part of P0136's open step S4.

**Setting.** Coins `ω : Fin t → Z` i.i.d. with law `ν`. An item has a predictable loss `ℓ s ω' ∈ [0,1]` and an
observation event `obs s ω' z : Bool`. The observation probability `Pool.P0146.obsMass ν obs s ω'` is the event's
`ν`-mass; it is computed, not assumed. The IX increment is `Pool.P0146.ixEst = ℓ·1[obs]/(p + γ)` and the error is
`Pool.P0146.ixErr = ℓ·1[obs]/(p + γ) − ℓ`. Gating uses P0139's `gD` (rounds in `[a, b)` on which a predictable gate,
e.g. "the item is present", is on).

**Results (kernel-checked, standard axioms).**
- `Pool.P0146.ix_one_step`: `Σ_z ν(z)·exp(2γ·ixErr) ≤ 1` after every past, for `γ > 0` and `ℓ ∈ [0,1]`. For `p > 0`
  this is P0047's `ix_step`; for `p = 0` it is `exp(−2γℓ) ≤ 1`.
- `Pool.P0146.ix_expSum_le`: for every gate and interval, `Σ_ω wgt·exp(2γ·runSum(gated ixErr)) ≤ 1` (supermartingale).
- `Pool.P0146.ix_interval_tail`: `P(runSum(gated ixErr over [a,b)) ≥ L/(2γ)) ≤ e^{−L}` (Markov), for any `L`.
- `Pool.P0146.IXGood` / `Pool.P0146.ixGood_prefix`: the event "every interval `[a,b)` with `b ≤ t` has gated
  overestimate `< L/(2γ)`" is prefix-closed (as P0129's `probe_cost_le` requires of good events).
- `Pool.P0146.prob_not_ixGood`: it fails at the horizon with probability `≤ (T+1)²·e^{−L}` (union over intervals).
- `Pool.P0146.ixEst_le_of_good`: on the event, for every `a ≤ b ≤ t`, gated IX estimate
  `< gated true loss + L/(2γ)`. This is the form that enters the certificates.

**Limitations.**
- One-sided only. IX estimates can underestimate arbitrarily, and the test `ixGood_unobserved` shows the event holding
  while the estimate is `t` below the truth. Two-sided widths for constant-rate slot estimates are P0139.
- One item. A union over the items of a design (members, the BASE meta-arm, all potential entries) multiplies the
  failure probability by their number; this is not done here.
- The loss `ℓ` is any predictable `[0,1]` function, so oblivious losses read through a predictable item identity are
  covered. Identifying a design's IX data with `ixEst` (and its observation event with `obs`) is left to the design.

**Tests** (`Pool/P0146/Tests.lean`):
- `Pool.P0146.Tests.obsMass_obsT`: the fair coin's `true` face has observation mass 1/2.
- `Pool.P0146.Tests.not_ixGood_example`: negative control. With `γ = 1/4` and `L = 1/10`, a single observed round
  with loss 1 overestimates by `1/3 > L/(2γ) = 1/5`, so the event fails on that path.
- `Pool.P0146.Tests.ixGood_unobserved`: one-sidedness. On the never-observed path the event holds at every horizon.
