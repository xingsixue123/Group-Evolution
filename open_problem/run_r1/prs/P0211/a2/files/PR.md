type: lemma
title: Rule (b″) did not fire, for P0194's per-thread process (P0196's estGap_lt for dzRun): one-round retirement (mem_aux_succ), and a copy active at c and c+1 with E x ≤ c, Bmin ∣ c+1 has estimated gap since entry against B̂ below Λ x c; with concentration (true ≤ estimated + W) its true gap at every check boundary of its active window is < Λ + W (the check hypothesis of P0196/P0209-type probing bounds)
tags: probes, rules, upper-bound
depends: P0194, P0196, P0176, P0156

**Limitations first.** Deterministic and pathwise. Concentration (slot data via P0203, B̂ separately) is a hypothesis
of `check_le`. The active window is a hypothesis (no P0198 analogue for P0194 here).

**Why.** P0196 derives "rule (b″) did not fire ⇒ estimated gap < Λ" for P0181's zRun (`estGap_lt`). P0194's
per-thread process uses P0176's dzRun, for which this step was missing. It turns the check hypothesis of P0209's
`probe_totalD_le` (and of a P0196-type bound for P0194) into concentration plus the margin.

**Proved** (`Pool/P0211/RuleD.lean`).
- `Pool.P0211.mem_aux_succ`: x is retired at u+1 iff it was retired at u, or it is a start-pool member at u and
  `rhD u x ((pool (u+1)).est x)` holds. The proof unfolds dzRun's update.
- `Pool.P0211.estGapD ω x m`: `est x m − est x (E x) − (B̂ m − B̂ (E x))`, read from the pool at m.
- `Pool.P0211.estGapD_lt`: if `x ∈ active c`, `x ∈ active (c+1)`, `E x ≤ c` and `Bmin ∣ c+1`, then
  `estGapD x (c+1) < Λ x c`.
- `Pool.P0211.check_le`: suppose x is active at every t ∈ [E x, b) and m is a check boundary
  (E x < m < b, Bmin ∣ m). If `Σ_{[E x, m)} (ℓr t x − bPol t) ≤ estGapD x m + W`, then that sum is
  `< Λ x (m − 1) + W`.

**Tests** (`Pool/P0211/Tests.lean`, on P0194's test instance with margin −1).
- `rule_fired`: after a slot round 0, `mem_aux_succ` shows that the retirement comes from the rule firing.
- Negative control `estGap_ge`: there the estimated gap is not below the margin. So `estGapD_lt`'s hypothesis
  "active at c+1" cannot be dropped.
- Positive controls (namespace `Pool.P0211.Tests.Pos`). They use the instance `parP`: P0194's instance with
  epochs of length 2, so there is no merge at the end of round 0, and margin 100.
  - After a BASE round 0 the copy is active at rounds 0 and 1 (`act0`, `act1`).
  - So `estGapD_lt` applies (`estGap_pos`). The gap is computed: `estGap_val` gives −4·ℓ₀(1), and `estGap_pos`
    states the strict inequality `< 100`.
  - `check_le` applies on [0, 2) at the check boundary 1 (`check_pos`).
  - Hence the hypotheses of both theorems are jointly satisfiable.
  - Remark: on P0194's own instance (Lv = 1, epochs of length 1) a copy is never active at round 1. The merge at
    the end of round 0 moves it to level 1, which `members` does not count. That is why `parP` changes the epoch
    length.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
