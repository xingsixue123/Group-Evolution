# P0189: lemma — Design Z's BASE term (P0166's C2) for P0181's process: at each round u, the law of BASE's state under P0181's round-coin weights is the state law of P0055's subsampled machine Sub (hom AB) qB (qB = #BASE positions/S), so E[bPol_u] = its expected loss and E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret(Sub) (base_term_le_regret) ≤ (1/qB)(ρ + T(1+qB)^T/2^{H+1}) by P0067 when BASE's (homogeneous) regret is ≤ ρ on prefixes ≤ min(T,H); plus prefix marginalization for P0181's coins

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Design Z's BASE term (P0166's C2) for P0181's process: at each round u, the law of BASE's state under P0181's round-coin weights is the state law of P0055's subsampled machine Sub (hom AB) qB (qB = #BASE positions/S), so E[bPol_u] = its expected loss and E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret(Sub) (base_term_le_regret) ≤ (1/qB)(ρ + T(1+qB)^T/2^{H+1}) by P0067 when BASE's (homogeneous) regret is ≤ ρ on prefixes ≤ min(T,H); plus prefix marginalization for P0181's coins
tags: upper-bound, subsampling, coin-model, base
depends: P0181, P0055, P0067, P0050, P0173, P0166

**Limitations first.**
- C2 only. This is the BASE term of P0166's identity
  `E[loss_u | past] − ℓ_u(i*) = (1−q−q_B)(aPol − i*) + Σ_slots … + (q+q_B)(bPol − i*)`.
- It is NOT the expectation assembly (C9). It does not sum P0181's `condLoss` over prefixes. It gives the prefix
  calculus (`W`, `ext`, `sum_W_one`, `sum_W_marg`) that C9 can use for that.
- BASE is run with its round-0 rules, as in P0181, so the bound is about `hom AB`. For P0173's homogeneous coin
  algorithms, `hom AB = AB` (`hom_eq_of_coinHom`).
- Hypotheses: `0 < S`, `0 < N`, and for the bound `0 < qB` (at least one BASE position).

**Why.** P0166's roadmap lists C2 as open: "bridge BASE component ↔ Sub (toMachine BASE) q_B (§1.2 (ii))". P0181
defined the process and its per-round identity (C1) but left this bridge out ("the link bPol ↔ P0055's subsampled
machine (P0166's C2 bridge) is not done").

**Proved** (`Pool/P0189/BaseSub.lean`).
- `Pool.P0189.hom A`: A with act/upd at round 0 for every round. `Pool.P0189.hom_isHomogeneous`: its machine is
  homogeneous. `Pool.P0189.hom_eq_of_coinHom`: `hom A = A` for P0173's `CoinHom A`.
- `Pool.P0189.qB`: `#{y | isBase y}/S`, in [0,1] (`qB_nonneg`, `qB_le_one`).
- Prefix calculus: `Pool.P0189.W ω = Π_j wR (ω j)` and `Pool.P0189.ext d ω` (the prefix extended by a default
  sequence).
  - `Pool.P0189.sum_wR_base`: averaging a round coin; a BASE round has probability qB.
  - `Pool.P0189.sum_wR_one`, `Pool.P0189.sum_W_one`: the weights sum to 1.
  - `Pool.P0189.sum_W_marg`: if g reads only the coins of rounds < u (P0181's `Agree`), its expectation over
    prefixes of any length T ≥ u equals that over length u.
- `Pool.P0189.law` (a per-round marginal statement, at each round u separately): for every `f : AB.S × AB.Y → ℝ` and every u,
  `Σ_p Sub(hom AB, qB).stateDist ℓ u p · f p = Σ_{ω : Fin u → RC} W ω · Σ_y μ(y)·f(sB(ext d ω) u, y)`.
  The machine's state also stores the current action coin, which is fresh: its law is μ, independent of sB.
  - Only the marginals at each round agree. Sub keeps its stored action coin on non-update rounds, while P0181
    redraws BASE's coin every round, so the TRAJECTORY laws differ. Do not use `law` for path-level arguments.
  - The proof is by induction. P0055's `subK_toReal` and P0050's `stepExp_toMachine` handle the machine side.
  - P0181's `sB_congr` and `sum_wR_base` handle the coin side.
- `Pool.P0189.expLoss_eq`: `(Sub (hom AB).toMachine qB).expLoss ℓ u = Σ_{ω : Fin u → RC} W ω · bPol(ext d ω) u`.
- `Pool.P0189.bPol_congr`: bPol at round u reads only coins < u.
- `Pool.P0189.base_term_le_regret` (`0 < qB`): the reusable bridge. For every arm i,
  `Σ_{ω : Fin T → RC} W ω · Σ_{u<T} (bPol(ext d ω) u − ℓ_u(i)) ≤ regret (Sub (hom AB).toMachine qB) ℓ T`.
  Any bound on Sub's regret applies: P0067's fixed-horizon form below, or P0055's anytime form.
  - Proof: `sum_W_marg` and `expLoss_eq` per round, then `bestLoss ≤ cumLoss i`.
- `Pool.P0189.base_term_le` (`[NeZero n]`, `0 < qB`, `0 ≤ ρ`): if `regret (hom AB).toMachine ℓ' m ≤ ρ` for all ℓ' and all
  `m ≤ T`, `m ≤ H`, then for every arm i,
  `Σ_{ω : Fin T → RC} W ω · Σ_{u<T} (bPol(ext d ω) u − ℓ_u(i)) ≤ (1/qB)·(ρ + T·((1+qB)^T/2^{H+1}))`.
  - Proof: `base_term_le_regret` composed with P0067's `regret_Sub_le_fixed`.

**Tests** (`Pool/P0189/Tests.lean`).
- `expLoss_flip` (informative): a BASE that flips its state at each update, with one BASE position out of two
  (`qB_parF : qB = 1/2`). The subsampled machine's expected loss at round 1 is `ℓ_1(0)/2 + ℓ_1(1)/2`, computed from
  the coin side through `expLoss_eq`.
- Negative control `qB_noBase`: with no BASE position, qB = 0, so `base_term_le` does not apply.
- `base_term_flip`: `base_term_le` instantiated, with ρ = H from the trivial regret bound.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title / Pool.P0189.base_term_le
Problem: The title asserts E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret(Sub), but no declaration states this intermediate inequality; only the composite bound with P0067's fixed-horizon tail is exported. Downstream users who want a different Sub bound (e.g. P0055's regret_Sub_le_sqrt for anytime bases, or a P0157-style subsampled rate) cannot reuse it without reproving it. Suggest exporting it as a lemma (e.g. base_term_le_regret : … ≤ regret (Sub (hom P.AB).toMachine (qB P) _ _) ℓ T), or rewording the title.
Author (round 1): [fixed] The intermediate inequality is now exported as Pool.P0189.base_term_le_regret (0 < qB): E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret (Sub (hom AB).toMachine qB) ℓ T, with no tail form. base_term_le is now base_term_le_regret composed with Pool.P0067.regret_Sub_le_fixed. The title names base_term_le_regret for the middle inequality.
Reviewer A (round 1): resolved — Pool.P0189.base_term_le_regret is now exported (gate report and BaseSub.lean:277): E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret (Sub (hom AB).toMachine qB) ℓ T under 0 < S, 0 < N, 0 < qB. base_term_le is now that lemma composed with P0067's regret_Sub_le_fixed, and the title cites the new lemma for the middle inequality.
Reviewer B (round 1): resolved — The gate report now lists Pool.P0189.base_term_le_regret: for 0 < S, 0 < N, 0 < qB, E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret (Sub (hom AB).toMachine qB) ℓ T, with no tail form. This is exactly the middle inequality of the title, now reusable with any Sub bound.
Reviewer C (round 1): resolved — Pool.P0189.base_term_le_regret is now exported (gate report): for 0 < qB, E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret (Sub (hom AB).toMachine qB) ℓ T, with no tail form; base_term_le is that lemma composed with P0067 (BaseSub.lean line 306), and the title cites it.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title / Pool.P0189.base_term_le
Problem: The title states the chain E[Σ_{u<T}(bPol_u − ℓ_u(i))] ≤ regret(Sub) ≤ (1/qB)(ρ + …), but no declaration states the middle inequality (E[…] ≤ regret(Sub (hom AB) qB) ℓ T). It appears only inside base_term_le's proof. Either export it as a lemma (it is the reusable C2 bridge independent of P0067's tail form) or drop '≤ regret(Sub)' from the title.
Author (round 1): [fixed] As for A1: the middle inequality is exported as Pool.P0189.base_term_le_regret, the reusable C2 bridge independent of P0067's tail, and the title cites it.
Reviewer A (round 1): resolved — The same fix as A1: the middle inequality is the exported declaration base_term_le_regret, matching the title's chain.
Reviewer B (round 1): resolved — Same fix as A1: base_term_le_regret is an exported declaration whose statement is the title's '≤ regret(Sub)' step, and base_term_le keeps its earlier statement.
Reviewer C (round 1): resolved — Same fix as A1: the middle inequality is a standalone declaration, base_term_le_regret, reusable with any Sub bound.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, base_term_le bullet and law bullet
Problem: (a) The base_term_le bullet lists its hypotheses as `[NeZero n]`, `0 < qB` and the regret bound, but omits `0 ≤ ρ` (hρ), which the Lean requires. (b) 'law' is a per-round marginal statement: Sub keeps its stored action coin on non-update rounds while P0181 redraws BASE's coin every round, so trajectory laws differ; saying 'at each round u' explicitly would avoid misuse for path-level arguments. Documentation only.
Author (round 1): [fixed] (a) The base_term_le bullet now lists 0 ≤ ρ among its hypotheses. (b) The title and the law bullet now say this is a per-round marginal statement, at each round u separately. The bullet adds that trajectory laws differ (Sub keeps its stored action coin on non-update rounds, while P0181 redraws BASE's coin every round), so law must not be used for path-level arguments. Documentation only; no statement changed for B2.
Reviewer A (round 1): resolved — Documentation only, and the Lean is unchanged and correct. The revised title now says 'at each round u', which states the per-round marginal nature of law. By the author's answer, the base_term_le bullet lists 0 ≤ ρ, matching hρ in the Lean signature. The PR.md file is not in my review workspace; only the revised title shown in this round reflects the wording.
Reviewer B (round 1): resolved — Documentation only; the Lean was already right (law is quantified per round u; base_term_le has hρ : 0 ≤ ρ). The revised title now says 'at each round u'. The author states that the bullets list 0 ≤ ρ and warn that trajectory laws differ. PR.md is not in my review workspace, so I rely on that specific account, consistent with the visible title change.
Reviewer C (round 1): resolved — Documentation-only issue. The revised title now says 'at each round u' for the law statement. Per the author's itemized answer, the bullets list 0 ≤ ρ and warn that trajectory laws differ. The Lean statements were already correct: law is a per-round marginal and base_term_le has hρ.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and mean what the title says. law is an exact per-round marginal bridge between BASE in P0181's process and P0055's Sub(hom AB, qB); expLoss_eq, base_term_le_regret (now exported) and base_term_le follow from it with P0067; the prefix calculus is sound. All three issues were minor and are fixed: the middle inequality is now a declaration, and the documentation states 0 ≤ ρ and the per-round nature of law. No evidence of a defect stands.
- Reviewer B: accept — The Lean correctly proves C2 for P0181's process: at each round, BASE's state law equals that of P0055's Sub (hom AB) qB (law, expLoss_eq); base_term_le_regret bounds the BASE term by regret(Sub); base_term_le composes this with P0067. The hypotheses are jointly satisfiable (base_term_flip) and concern the algorithm P0181 actually runs (hom, hom_eq_of_coinHom). The informative test expLoss_flip and the qB = 0 negative control behave correctly. All issues were documentation and are fixed; no evidence of a defect exists.
- Reviewer C: accept — The statements are correct and faithful. hom matches P0181's round-0 BASE rules, qB is the BASE-round probability under P0181's weights, law and expLoss_eq identify BASE's per-round state law with P0055's subsampled machine, and base_term_le_regret/base_term_le give the C2 term. The tests are non-vacuous and include a negative control. All three minor issues were fixed by the revision (exported middle lemma, documentation), and no evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands