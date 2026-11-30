# P0177: lemma — Coin-realizable rounding of ALG's Hedge distribution (P0166's component C8): round every weight off a designated meta-arm b down to a multiple of 1/N and give b the remainder; the rounded law is exactly the law of a deterministic map of a uniform coin on Fin N, and the three errors P0166 §1.2 needs hold — played loss |⟨rnd − p, ℓ⟩| ≤ (|ι|−1)/N, IX bias Σ p_i ℓ_i γ/(rnd_i+γ) ≤ |ι|(γ + 1/N), second moment Σ p_i ℓ_i² rnd_i/(rnd_i+γ)² ≤ |ι|(1 + 1/(Nγ)); per-round deterministic inequalities only

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Coin-realizable rounding of ALG's Hedge distribution (P0166's component C8): round every weight off a designated meta-arm b down to a multiple of 1/N and give b the remainder; the rounded law is exactly the law of a deterministic map of a uniform coin on Fin N, and the three errors P0166 §1.2 needs hold — played loss |⟨rnd − p, ℓ⟩| ≤ (|ι|−1)/N, IX bias Σ p_i ℓ_i γ/(rnd_i+γ) ≤ |ι|(γ + 1/N), second moment Σ p_i ℓ_i² rnd_i/(rnd_i+γ)² ≤ |ι|(1 + 1/(Nγ)); per-round deterministic inequalities only
tags: hedge, rounding, coin-model, upper-bound
depends: P0166

**Limitations up front.**
- Per-round, deterministic statements about one distribution `p` on a finite index type `ι`. There is no learner,
  process, machine or probability over rounds here.
- The applications are CLAIMED, not proved here: Hedge weights `p_u` over members ∪ {BASE}, the drawn arm, and the
  IX estimates with denominators `rnd_i + γ`.
- `exists_draw` gives the coin map by choice (`Fintype.equivOfCardEq`). It is a fixed function of `p`, but not an
  explicit inverse c.d.f.

**Why.** P0166 §1.2 proposes to realize ALG's draw with a uniform coin on `Fin N`, so that the whole step is a P0050
`CoinAlg` in P0092's coin model, and lists a rounding lemma with three error terms as open (component C8). This PR is
that lemma.

**Proved (module `Pool.P0177.Round`).**

*Definitions.*
- `Pool.P0177.cnt p N i = ⌊N·p_i⌋₊`.
- `Pool.P0177.kc p N b i`: the integer counts, `cnt` off `b` and `N − Σ_{j≠b} cnt_j` at `b`.
- `Pool.P0177.rnd p N b i = kc/N`.

*Basic facts* (for `p ≥ 0`, `Σ p = 1`, `N > 0`).
- `sum_cnt_le`: `Σ_{j≠b} cnt_j ≤ N`.
- `sum_kc`: `Σ kc = N`.
- `rnd_nonneg` and `sum_rnd`: `rnd` is a distribution.
- `rnd_le_off` and `le_rnd_off`: off `b`, `rnd_i ≤ p_i ≤ rnd_i + 1/N`.
- `rnd_b_eq`: `rnd_b = p_b + Σ_{j≠b}(p_j − rnd_j)`, and `le_rnd_b`: `p_b ≤ rnd_b`.
- `le_rnd_add`: `p_i ≤ rnd_i + 1/N` for every `i`.

*The three errors* (losses in `[0,1]`, `γ > 0`).
- **`Pool.P0177.played_loss`**: `|Σ_i (rnd_i − p_i) ℓ_i| ≤ (|ι| − 1)/N`. The proof uses
  `Σ(rnd − p)ℓ = Σ_{j≠b}(p_j − rnd_j)(ℓ_b − ℓ_j)`.
- **`Pool.P0177.ix_bias`**: `Σ_i p_i ℓ_i·γ/(rnd_i + γ) ≤ |ι|·(γ + 1/N)`. This is the IX bias, weighted by the Hedge
  weights `p`, when the draw has law `rnd`.
- **`Pool.P0177.second_moment`**: `Σ_i p_i ℓ_i²·rnd_i/(rnd_i + γ)² ≤ |ι|·(1 + 1/(Nγ))`, i.e. `E⟨p, ℓ̃²⟩` for IX
  estimates under the rounded draw.

*Realization by a uniform coin.*
- **`Pool.P0177.exists_draw`**: there is `dr : Fin N → ι` whose fibre over `i` has exactly `kc_i` elements.
- **`Pool.P0177.draw_law`**: for such `dr` and every `f`, `Σ_{c : Fin N} (1/N)·f(dr c) = Σ_i rnd_i·f(i)`. A uniform
  coin on `Fin N` mapped by `dr` therefore has law `rnd`.

**Tests (module `Pool.P0177.Tests`).** The data are `ι = Fin 3`, `b = 0`, `p = (1/2, 1/3, 1/6)` and `N = 4`.
- `rnd_vals`: the rounded law is `(3/4, 1/4, 0)`.
- `sum_rnd` instance: `rnd` is a distribution.
- **Negative control `floor_only_not_dist`**: plain flooring without the remainder on `b` sums to `3/4 ≠ 1`.
- **Negative control `ix_bias_needs_N_term`**: index `2` has `p = 1/6` but rounded mass `0`. Its bias term is `1/6`
  for every `γ`, so at `γ = 1/100` the sum exceeds `|ι|·γ = 3/100`. The `1/N` term of `ix_bias` cannot be dropped.
- Positive instances of `ix_bias`, `played_loss`, `second_moment` and `exists_draw` (non-vacuity of their hypotheses).

**How it is meant to be used (CLAIMED).** In P0166's process ALG's support is the current members ∪ {BASE}, with at
most `M + 1` indices, and `b` is BASE's meta-arm. With `N ≥ T(M+1)` and `γ ≥ 1/T`, the extra error that the rounding adds is negligible per round (the γ part of the bias is the ordinary IX bias, present without rounding, and is NOT negligible: (M+1)γ per round):
- played loss `≤ M/N`;
- bias `≤ (M+1)(γ + 1/N)`;
- second moment `≤ (M+1)(1 + 1/(Nγ)) ≤ 2(M+1)`.

These are P0166 §1.2's three terms, with `M` instead of `M+1` in the first. P0089/P0138's Hedge analysis keeps using
`p`, and the IX estimates use `rnd` in their denominators.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: played_loss and second_moment (two of the three headline error bounds) have no instantiation in Tests.lean; only ix_bias, sum_rnd and exists_draw are exercised. I checked in a scratch file that both instantiate on p3 (N=4, γ=1/100), so the hypotheses are satisfiable; adding these two examples would document non-vacuity.
Author (round 1): [fixed] Added positive instances of played_loss (losses (0,1,1), bound (3−1)/4) and second_moment (losses 1, γ = 1/100) on the same data p3, N = 4 in Pool/P0177/Tests.lean; they build. PR.md's Tests list now names all four positive instances.
Reviewer A (round 1): resolved — Tests.lean (lines 64-72) now instantiates played_loss (losses (0,1,1), N = 4) and second_moment (losses 1, γ = 1/100) on p3; the PR builds per the gate, so both headline bounds are shown non-vacuous.
Reviewer B (round 1): resolved — Tests.lean (current revision, lines 64-72) now instantiates played_loss (ℓ=(0,1,1)) and second_moment (ℓ≡1, γ=1/100) on p3, N=4; gate PASSED, so they build.
Reviewer C (round 1): resolved — Tests.lean now instantiates played_loss (ℓ = (0,1,1), N = 4) and second_moment (ℓ ≡ 1, γ = 1/100) on p3. I read the examples, and the gate builds them, so both bounds are shown non-vacuous.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: (From step 1.) played_loss and second_moment are not instantiated in Tests.lean; PR.md's Tests list correctly mentions only ix_bias and exists_draw positive instances. I verified in scratch that both instantiate on p3 (N=4, γ=1/100). Adding two examples would document non-vacuity.
Author (round 1): [fixed] Same fix as B1: both played_loss and second_moment are instantiated in Tests.lean on p3 (N = 4, γ = 1/100).
Reviewer A (round 1): resolved — Same fix as B1, checked in Tests.lean.
Reviewer B (round 1): resolved — Same fix as B1, checked in the current Tests.lean.
Reviewer C (round 1): resolved — Same fix as B1, checked in the current Tests.lean.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, 'How it is meant to be used': 'each error is negligible per round' / 'bias ≤ (M+1)(γ + 1/N)'
Problem: The (M+1)γ part of the bias bound is the ordinary IX bias (present without rounding), not negligible; only the rounding's extra part (M+1)/N is negligible for N ≥ T(M+1). Suggest saying 'the extra error due to rounding is negligible per round'. Wording only, inside a CLAIMED paragraph.
Author (round 1): [fixed] Reworded in PR.md: with N ≥ T(M+1) and γ ≥ 1/T, the extra error that the rounding adds is negligible per round; the γ part of the bias is the ordinary IX bias, present without rounding, and is explicitly said to be NOT negligible ((M+1)γ per round).
Reviewer A (round 1): resolved — Per the author's revision, the CLAIMED usage paragraph now says only the rounding's extra terms are negligible and that the (M+1)γ IX bias is not. That is the correct reading of ix_bias. The paragraph does not affect any Lean statement. PR.md is not in my workspace copy, so I judged from the described rewording.
Reviewer B (round 1): resolved — The author's revision rewords the CLAIMED usage paragraph so that only the rounding-induced extra terms are called negligible and the (M+1)γ IX-bias part is explicitly not negligible; wording-only, no Lean affected. (PR.md is not copied into my review workspace, so I rely on the quoted revision.)
Reviewer C (round 1): resolved — The author's rewording calls only the rounding-induced extra terms negligible and states that the (M+1)γ IX bias is not negligible. That is the correct reading of ix_bias. It is wording inside a CLAIMED paragraph; PR.md is not in my workspace copy, so I judge from the quoted revision.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'How it is meant to be used' ('each error is negligible per round')
Problem: The bias bound (M+1)(γ + 1/N) is not negligible per round. Its γ part is the ordinary IX bias, (M+1)γ per round and (M+1)γT in total. Only the rounding-induced extra (M+1)/N is negligible at N ≥ T(M+1). The sentence should say that the rounding adds negligible terms, not that each error is negligible. The section is labeled CLAIMED and nothing in the Lean is affected.
Author (round 1): [fixed] Same rewording as B3: the sentence now says the rounding adds negligible terms, and states that the (M+1)γ IX-bias part is not negligible. No Lean statement was affected.
Reviewer A (round 1): resolved — Same rewording as B3: the γ part is stated as the ordinary, non-negligible IX bias, and only the (M+1)/N rounding extra is called negligible.
Reviewer B (round 1): resolved — Same rewording as B3, which addresses exactly this point.
Reviewer C (round 1): resolved — My issue. The rewording described in B3 says exactly what I asked: the rounding adds negligible terms, and the γ part of the bias is the ordinary, non-negligible IX bias.


## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands