type: lemma
title: Record certificates of P0136's Design Z (its §3), deterministic given the concentration events: a comparator copy covered by a member chain on slot data costs ≤ θ + m(α+Γ+W) + W + Ψ + Σ V against the true loss, and one evicted by (b″) costs ≤ Ψ + α + Σ V + Γ + W_D + W_B + W − Λ; instantiated with P0089's dyadic learner on IX data through P0138
tags: certificate, upper-bound, pool, hedge
depends: P0136, P0138, P0075, P0030, P0061, P0089

**What this is.** P0136 (Design Z) claims two record certificates (§3), in the actual run.
- **Covered records.** The comparator copy is covered at a merge by a filter chain on the slot estimates. The
  exploitation learner ALG competes with every chain member on its IX estimates.
- **(b″)-records.** The comparator copy is evicted by rule (b″) against the base learner's estimated policy loss
  B̂. ALG competes with the base meta-arm.

This PR proves both certificates as deterministic inequalities. Each concentration event is an explicit
hypothesis, so the probabilistic side (P0139's interval Freedman, P0146's interval IX) can discharge them
separately.

**Proved (module `Pool.P0148.Cert`).** Data on copies: true losses `ℓ`, ALG's estimates `c`, slot
estimates `d`. `A` is ALG's estimated loss, `Atrue` its true policy loss.
- `Pool.P0148.chain_est_le`: chain bound with three data streams. Hypotheses, for each chain member and each
  interval inside its piece:
  - learner `Σ A ≤ Σ c + α + Σ V`;
  - IX one-sided `Σ c ≤ Σ ℓ + Γ`;
  - slot lower tail `Σ ℓ ≤ Σ d + W`.
  Conclusion: `Σ_{[a,t)} A ≤ pieceSum(cumL d) + |chain|·(α+Γ+W) + Σ_{[a,t)} V`.
- `Pool.P0148.cover_cert`: if the comparator `j` is `Covered E (cumL d) t θ F j m` (P0030, on slot data),
  every `f ∈ F` meets the three per-piece hypotheses, the slot upper tail `Σ d j ≤ Σ ℓ j + W` holds and
  `Σ Atrue ≤ Σ A + Ψ`, then
  `Σ_{[E j, t)} (Atrue − ℓ j) ≤ θ + m(α + Γ + W) + W + Ψ + Σ_{[E j,t)} V`.
- `Pool.P0148.bend_cert`. Hypotheses on `[a, e)`:
  - learner vs the base meta-arm `Σ A ≤ Σ cB + α + Σ V`;
  - IX `Σ cB ≤ Σ drawn + Γ`;
  - draw width `Σ drawn ≤ Σ bpol + W_D`;
  - base width `Σ bpol ≤ Σ B̂ + W_B`;
  - rule (b″) `Λ ≤ Σ L̂ − Σ B̂`;
  - slot upper tail `Σ L̂ ≤ Σ ℓ j + W`;
  - `Σ Atrue ≤ Σ A + Ψ`.
  Conclusion: `Σ (Atrue − ℓ j) ≤ Ψ + α + Σ V + Γ + W_D + W_B + W − Λ`.
- `Pool.P0148.cover_cert_hedge`: `cover_cert` for P0089's dyadic-specialist learner (uniform prior, T ≤ 2^L,
  normaliser perturbation |ρ| ≤ δ) on nonnegative data `c` (e.g. IX estimates). P0138's
  `hedge_interval_hyp_var` discharges the learner hypothesis, given that every chain member is present from
  its entry to `t`. The constants are `α = (2L+1)(log|Spec| + 2δT)/η` and `V = (η/2)·palgVar`.

**Tests (module `Pool.P0148.Tests`).**
- `Pool.P0148.Tests.cover_cert_instance` (positive control): a concrete two-copy instance (comparator with
  loss 1, chain member with loss 0, exact data). Every hypothesis of `cover_cert` holds (`cov_g` is the
  cover) and the conclusion reads −2 ≤ 0.
- `Pool.P0148.Tests.hup_needed` (negative control): the comparator is truly perfect but its slot estimate
  says 1, and the member has loss 1. The comparator is covered (`cov_b`), ALG on the member satisfies the
  other hypotheses, the slot upper tail fails (by 2), and the conclusion (2 ≤ 0) is false. So the slot
  upper tail is a necessary hypothesis.

**Limitations.**
- Deterministic. The concentration events are hypotheses. No probabilities, no union bounds and no
  parameter choices. P0139 and P0146 hold the probabilistic statements, which are not composed here.
- `bend_cert` is pure linear arithmetic over its hypotheses. Its content is the bookkeeping of P0136 §3,
  which fixes the margin Λ needed for a cost ≤ −M.
- In `cover_cert_hedge` the presence hypothesis ("every chain member is present in the learner from its
  entry to t") is assumed, not derived from a pool process. In Design Z it should follow because filters at a
  merge are alive members, and members are only removed. That is not proved here.
- No machine, no walk assembly (P0135/P0137 handle the walk abstractly), no rate.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
