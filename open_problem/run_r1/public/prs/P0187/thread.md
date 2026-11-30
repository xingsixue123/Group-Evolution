# P0187: lemma — Summed regret identity for P0181's round-level process (P0166's C9, first step): over i.i.d. round coins (law wR as a PMF) and for fixed sampling/filter bits, E[total loss over T rounds] = Σ_t E_{coins < t}[(1/S)·Σ_y posVal], and against any fixed arm i the expected regret splits exactly into (nExp/S)·Σ_t E[aPol − ℓ_t(i)] + (nSB/S)·Σ_t E[bPol − ℓ_t(i)] + (1/S)·Σ_t E[Σ_y probeVal] (ALG term, BASE term, probing term); no bound on any of the three terms

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Summed regret identity for P0181's round-level process (P0166's C9, first step): over i.i.d. round coins (law wR as a PMF) and for fixed sampling/filter bits, E[total loss over T rounds] = Σ_t E_{coins < t}[(1/S)·Σ_y posVal], and against any fixed arm i the expected regret splits exactly into (nExp/S)·Σ_t E[aPol − ℓ_t(i)] + (nSB/S)·Σ_t E[bPol − ℓ_t(i)] + (1/S)·Σ_t E[Σ_y probeVal] (ALG term, BASE term, probing term); no bound on any of the three terms
tags: upper-bound, accounting, coin-model, process
depends: P0181, P0129, P0092, P0166

**What this is.** P0181 defines the round-level process of P0166's one-level step and proves the per-round identity
`condLoss_eq` (C1): given the earlier coins, the expected loss of round `u` is `(1/S)·Σ_y posVal y`. P0181 leaves
"the rearrangement and its summation over rounds and coins" to C9. This PR does both, for fixed sampling and filter
bits `ωs`, `φ`. Averaging over those bits (P0091's coin law) is linear and is not done here.

**Declarations (`Pool/P0187/Identity.lean`).**
- `Pool.P0187.nu`: P0181's round-coin weight `wR` as a `PMF (RC P)` (needs `0 < S`, `0 < N`), with
  `Pool.P0187.nu_toReal : (nu rc).toReal = wR rc`, `Pool.P0187.wR_nonneg` and `Pool.P0187.sum_wR`.
- `Pool.P0187.ext rc0 ω`: a finite coin prefix `ω : Fin t → RC P` extended to `ℕ → RC P` by a default coin `rc0`.
  `Pool.P0187.ext_snoc_agree` and `Pool.P0187.ext_init_agree` are P0181 `Agree` facts used with `play_congr`.
- `Pool.P0187.lossD` and `Pool.P0187.runSum_lossD`: the loss increment of round `s` on a prefix of length `s + 1`.
  Its P0092 `runSum` is the total loss `Σ_{u<t} ℓ_u(play u)` of the extended run (by causality).
- `Pool.P0187.avg_lossD`: averaging the round-`t` loss over a fresh coin gives P0181's `condLoss` at the prefix.
- **`Pool.P0187.expected_loss_eq`**:
  `expect nu T (Σ_{u<T} ℓ_u(play u)) = Σ_{t<T} expect nu t ((1/S)·Σ_y posVal t y)`.
  This is P0129's `expect` (weights `Π wR`), proved by induction with P0129's `expect_runSum_succ`, then `avg_lossD`
  and P0181's `condLoss_eq`.
- `Pool.P0187.probeVal`: on an occupied active slot position, the occupant's loss minus BASE's policy loss `bPol`.
  Elsewhere it is `0`. `Pool.P0187.nExp` (exploitation positions) and `Pool.P0187.nSB` (slot or BASE positions),
  with `Pool.P0187.nExp_add_nSB : (nExp : ℝ) + nSB = S`.
- `Pool.P0187.posVal_split`: `posVal y = (aPol if y is an exploitation position, else bPol) + probeVal y`.
- **`Pool.P0187.posVal_decomp`**: for any real `g`,
  `(1/S)·Σ_y posVal − g = (nExp/S)(aPol − g) + (nSB/S)(bPol − g) + (1/S)·Σ_y probeVal`.
  This is P0166's identity with `1 − q − q_B = nExp/S` and `q + q_B = nSB/S`.
- **`Pool.P0187.expected_regret_eq`**: for a fixed arm `i`,
  `expect nu T (Σ_{u<T} ℓ_u(play u)) − Σ_{u<T} ℓ_u(i)
   = Σ_{t<T} expect nu t ((nExp/S)(aPol − ℓ_t(i)) + (nSB/S)(bPol − ℓ_t(i)) + (1/S)·Σ_y probeVal)`.

**How C9 continues (CLAIMED, not done here).** Each term is bounded separately.
- ALG term: the walk (P0135/P0168/P0184/P0153), certificates (P0148/P0160) and bad counts (P0164/P0170).
- BASE term: P0055/P0067 through the C2 bridge.
- Probing term: P0174/P0175 together with the credit lemmas P0154/P0162 (constant rate here).

One caution for the ALG term. P0168's walk outcomes are read from forced runs at every opportunity, including
sampled ones, while P0164/P0170 count only unsampled opportunities. A sampled comparator copy that is never removed
is an actual member until T, so its record needs the "present member" certificate (ALG vs a member present
throughout), not the bad-point count.

**Limitations.** Fixed `ωs`, `φ`. No bound on any term. No machine: the link between P0181's coin process and a P0001
machine's `expLoss` is C10. `nu` exists only for `0 < S` and `0 < N`.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: PR.md, bullet on probeVal/nExp/nSB; Identity.lean
Problem: The description states `nExp + nSB = S` as a fact next to the declarations, but no declaration of the PR proves it (it is a local `have hcard` inside posVal_decomp's proof). True, but downstream users who need it must reprove it; either export it as a lemma or say it is internal to posVal_decomp.
Author (round 1): [fixed] Exported as Pool.P0187.nExp_add_nSB : (nExp P : ℝ) + nSB P = P.S. posVal_decomp now uses it, and PR.md names it in the declarations list. No other change.
Reviewer A (round 1): resolved — Pool.P0187.nExp_add_nSB : (nExp P : ℝ) + nSB P = P.S is now an exported theorem (in the gate report; Identity.lean lines 117–122). posVal_decomp uses it, so the description's fact is backed by a named declaration.
Reviewer B (round 1): resolved — The revision exports Pool.P0187.nExp_add_nSB : (nExp P : ℝ) + nSB P = P.S (printed in the current gate report), posVal_decomp uses it, and PR.md names it, so the description's fact now points to a declaration whose statement says exactly that.
Reviewer C (round 1): resolved — The revision exports Pool.P0187.nExp_add_nSB : (nExp P : ℝ) + nSB P = P.S (in the gate report), posVal_decomp uses it, and PR.md names it; the description's claim now points to a declaration.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements say exactly what the description claims. They give the summed loss identity and the exact three-term regret split (ALG, BASE, probing) against a fixed arm, over i.i.d. round coins and for fixed sampling and filter bits. The only hypotheses (0 < S, 0 < N) are satisfiable, the default coin is irrelevant by causality, and the limitations are stated up front. The only issue (C1) was fixed by exporting nExp_add_nSB.
- Reviewer B: accept — The Lean proves the stated summed loss identity and the exact three-term regret split against a fixed arm, over the i.i.d. round-coin law wR (as a PMF) and for fixed sampling/filter bits; the hypotheses (0 < S, 0 < N) are non-vacuous, the default-coin extension does not leak by causality, and the description's limitations (fixed ωs/φ, no bounds, no machine link) are stated. The only issue (C1) is fixed by the exported nExp_add_nSB.
- Reviewer C: accept — The summed regret identity is exact, non-vacuous (instantiated on P0181's occupied-slot instance with a non-zero probing term) and matches P0166's C1 split; the description and title match the Lean and state the limitations (fixed ωs, φ; no bounds; no machine link). My only issue C1 was fixed in the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands