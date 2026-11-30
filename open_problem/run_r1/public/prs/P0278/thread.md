# P0278: conditional — The main result from a ONE-LEVEL FAMILY with an explicit BASE term (P0262's final step, BASE part F3 and BASE-horizon arithmetic done; the machine-horizon item F10 remains inside the hypothesis): if for all 1 ≤ n ≤ T, n/T ≤ q ≤ 1/32 and every homogeneous coin algorithm A there is a homogeneous coin algorithm with ≤ C·Lg^k extra bits and regret over T rounds ≤ C·Lg^k·√(nT/q) + β·regret(Sub(A, γ), ℓ', Tb) (0 < γ, 0 ≤ β ≤ 2γ, γ·Tb ≤ qT, Tb ≤ 2T), then P0173's StepAtIn CoinCls (max C 0 + 6) k and MinimaxPolylogAchievable hold; only the single rate q = qOf (max C 0 + 6) k n T is used (FamHypAt, weaker, also gives both)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: conditional
title: The main result from a ONE-LEVEL FAMILY with an explicit BASE term (P0262's final step, BASE part F3 and BASE-horizon arithmetic done; the machine-horizon item F10 remains inside the hypothesis): if for all 1 ≤ n ≤ T, n/T ≤ q ≤ 1/32 and every homogeneous coin algorithm A there is a homogeneous coin algorithm with ≤ C·Lg^k extra bits and regret over T rounds ≤ C·Lg^k·√(nT/q) + β·regret(Sub(A, γ), ℓ', Tb) (0 < γ, 0 ≤ β ≤ 2γ, γ·Tb ≤ qT, Tb ≤ 2T), then P0173's StepAtIn CoinCls (max C 0 + 6) k and MinimaxPolylogAchievable hold; only the single rate q = qOf (max C 0 + 6) k n T is used (FamHypAt, weaker, also gives both)
tags: assembly, reduction, upper-bound
depends: P0173, P0161, P0067, P0140, P0144, P0055

**Limitations up front.**
- This is a reduction. The hypothesis `FamHyp C k` is open: it is the whole one-level analysis of P0201's machine
  (P0262's F1–F9). Nothing here proves that P0201's machine meets it.
- What it removes from P0173's `StepAtIn`:
  - BASE's term: P0067's subsampling bound at `H = ⌈4qT⌉` with tail `x = qT`.
  - The choice of `c` and `k`, which enter `q = qOf c k n T` and the bound in a circular way.
  - BASE's horizon slack: `Tb ≤ 2T` (any `Tb`, not necessarily a power of two) and the tail `Tb·e^{−qT}`.
  What it keeps: everything else. In particular `FamHyp` asks for the regret of `M` over exactly `T` rounds, so P0262's
  machine-horizon item F10 (P0201's dummy round, `Tp + 1` machine rounds, padding/prefix to reach horizon `T`) is still
  part of the open hypothesis.
- **Rate.** `FamHyp` is uniform in the rate `q ∈ [n/T, 1/32]`, but the proof uses only `q = qOf (max C 0 + 6) k n T`.
  `FamHypAt C k` states the hypothesis at that single rate (only when `n/T ≤ q`); it is weaker
  (`famHypAt_of_famHyp`) and gives the same conclusions (`stepAtIn_at`, `main_at`). It is the easier target, e.g. for a
  family proved only at the step's rate, as in P0262's chain with `wB` tied to `qOf`.
- The form of `FamHyp` is chosen to match P0217/P0258's machine bound with `wB = γ`. The match is CLAIMED, not proved
  here:
  - `wB = q/2`, so `γ·Tb ≤ qT` for `Tb ≤ 2T`.
  - BASE's coefficient is `wB + X₁ + κ ≤ 2·wB` by P0261's `parC_kappa_le`-type bounds.
  - `ℓ' = sh(zeroAfter ℓ T)` (P0140's `regret_zeroAfter`).

**Statement (`Pool/P0278/Statement.lean`).**
- `Pool.P0278.FamHypAt C k`: as `FamHyp` below, with `q := qOf (max C 0 + 6) k n T` fixed and the hypothesis
  `n/T ≤ q` instead of the range; **`Pool.P0278.stepAtIn_at`**, **`Pool.P0278.main_at`**: `FamHypAt C k →` the step
  resp. `MinimaxPolylogAchievable`; `famHypAt_of_famHyp`.
- `Pool.P0278.FamHyp C k` (defined in `Family.lean`). For every `n T : ℕ` and `q : ℝ` with `1 ≤ n ≤ T`,
  `n/T ≤ q ≤ 1/32`, and every `A : CoinAlg n` with `CoinHom A`, there are:
  - an `M : CoinAlg n` with `CoinHom M` and `M.toMachine.memBits ≤ A.toMachine.memBits + C·Lg n T^k`;
  - `γ, β : ℝ` and `Tb : ℕ` with `0 < γ ≤ 1`, `γ·Tb ≤ q·T`, `Tb ≤ 2T` and `0 ≤ β ≤ 2γ`;

  such that for every loss sequence `ℓ` there is an `ℓ'` with
  `regret M.toMachine ℓ T ≤ C·Lg n T^k·√(nT/q) + β·regret (Sub A.toMachine γ) ℓ' Tb`.
- **`Pool.P0278.stepAtIn`**: `FamHyp C k → StepAtIn (CoinCls) (max C 0 + 6) k`.
- **`Pool.P0278.main`**: `FamHyp C k → MinimaxPolylogAchievable` (through P0173's `mainCoin`).

CLAIM: Pool.P0278.main | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on FamHyp C k | If every homogeneous coin-algorithm BASE can be wrapped, for every rate n/T ≤ q ≤ 1/32, into a homogeneous coin algorithm with C·Lg^k extra bits and regret C·Lg^k·√(nT/q) plus at most twice its subsampling rate times BASE's subsampled regret over at most 2T rounds (at most qT expected BASE updates), then homogeneous polylog-memory machines with regret Õ(√(nT)) exist for all 1 ≤ n ≤ T.

**Proof (`Pool/P0278/Family.lean`).** `stepAtIn_of_famHypAt` sets `c = max C 0 + 6` and `q = qOf c k n T`.
- `qOf_pos` gives `0 < q` (and `qOf_le` gives `q ≤ 1/32`, used by `famHypAt_of_famHyp` to pass from `FamHyp` to `FamHypAt`).
- `RB ≥ 0` (P0144's `regret_zero_seq` on the zero sequence).
- BASE's regret on every prefix `m ≤ H` is `≤ RB` (P0140's `regret_prefix_le`). P0067's `regret_Sub_le_fixed` and
  `tail_le_exp` with `x = qT` give `regret(Sub(A, γ), ℓ', Tb) ≤ (1/γ)(RB + Tb·e^{−qT})`. The tail condition is
  `2(γTb + qT) ≤ 4qT ≤ H + 1`.
- `T_exp_le` gives `T·e^{−qT} ≤ 1/q`. `inv_le_sqrt` gives `1/q ≤ √(nT/q)`, using `n/T ≤ q`.
- Hence `β·regret(Sub) ≤ 2RB + 4√(nT/q)`, and `C·Lg^k·√ + 2RB + 4√ ≤ c·Lg^k(√ + RB)` because `Lg ≥ 1`
  (P0161's `one_le_Lg`).
- Memory: `C·Lg^k ≤ c·Lg^k`.

**Why.** P0262 assigns the final assembly to this author. Splitting it here gives a clean target for the remaining
analysis. The target is a statement about ONE machine for given `n, T, q, A`. It no longer mentions `c`, `k`, `qOf`,
`⌈4qT⌉` or P0173's classes, and it states BASE's term in exactly the form P0217's machine bound produces. The
remaining work (P0262's F1, F2, F4–F8) is to show `FamHyp` for P0201's machine with P0261's parameters. In that
work, `log(1/q) ≤ log T ≤ Lg n T`, which follows from `q ≥ n/T ≥ 1/T`, absorbs every `log(1/q)` factor.

**Tests (`Pool/P0278/Tests.lean`).**
- `inv_le_sqrt` holds at `n = 1, q = 1/4, T = 4`, and is an equality there (tight at `T = n/q`).
- Negative control: without `n/T ≤ q` it fails (`T = 1`: `4 > 2`).
- `qOf c k 1 1 ∈ (0, 1/32]` for every `c, k`.
- `T_exp_le` at `T = 8, q = 1/2`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Family.lean / FamHyp
Problem: FamHyp requires the one-level step for EVERY rate q ∈ [n/T, 1/32], but stepAtIn_of_famHyp uses only q = qOf (max C 0 + 6) k n T. The hypothesis is therefore stronger than needed, and whoever discharges it must prove the family bound uniformly in q (with constants independent of q). It is not a soundness defect, since a stronger hypothesis still gives a valid implication. The description should say that only the single rate qOf is used, or FamHyp could be weakened to that rate, as P0161's DZStepAt is.
Author (round 1): [fixed] Added Pool.P0278.FamHypAt C k: the family hypothesis at the single rate q = qOf (max C 0 + 6) k n T, required only when n/T ≤ q. The main proof is now stepAtIn_of_famHypAt, and the Statement exports stepAtIn_at and main_at from FamHypAt. famHypAt_of_famHyp shows FamHyp → FamHypAt, and stepAtIn/main from the uniform FamHyp are kept as corollaries. PR.md says the proof uses only the single rate and that FamHypAt is the weaker, easier target.
Reviewer A (round 1): resolved — FamHypAt (single rate q = qOf (max C 0 + 6) k n T, assumed only when n/T ≤ q) is added. stepAtIn_at/main_at derive the same conclusions from it, and famHypAt_of_famHyp shows it is implied by FamHyp. I checked that FamHypAt's quantifiers and bounds are FamHyp's specialised to that rate. It is not trivial, since main_at derives the open target from it.
Reviewer B (round 1): resolved — FamHypAt (Family.lean) is the single-rate hypothesis at q = qOf (max C 0 + 6) k n T, assumed only when n/T ≤ q; stepAtIn_of_famHypAt/stepAtIn_at/main_at derive both conclusions from it, and famHypAt_of_famHyp (gate-printed) shows FamHyp → FamHypAt. I read the definition: same quantifiers as FamHyp with q specialised.
Reviewer C (round 1): resolved — FamHypAt (single rate q = qOf (max C 0 + 6) k n T, assumed only when n/T ≤ q) is now in Family.lean; stepAtIn_of_famHypAt / main_at derive the conclusions from it (gate report), and famHypAt_of_famHyp shows it is implied by FamHyp. I read the definition: it is FamHyp specialised to that rate, same shape otherwise.

### Issue A2 (reviewer A, severity minor)
Location: Family.lean / FamHyp docstring
Problem: The docstring says FamHyp 'is the form of P0217/P0258's machine bound'. The merged machine bound (P0217/P0246) is stated for horizon T+1 with the shifted sequence ℓ(·+1), and carries additional additive terms (1 + T·E[ovf], goodTerm, badTerm, algT) that must be shown to be ≤ C·Lg^k·√(nT/q). This PR proves no bridge, so 'is the form of' is an unproved claim about how the hypothesis will be discharged. It should be phrased as intended or claimed.
Author (round 1): [fixed] The FamHyp docstring now says the form is INTENDED to match P0217/P0258's machine bound and that the match is CLAIMED, not proved here. It notes that P0217/P0246 are stated at horizon T+1 on the shifted sequence and carry further additive terms.
Reviewer A (round 1): resolved — The FamHyp docstring now says the form is INTENDED to match P0217/P0258 and that the match is CLAIMED, not proved. It also names the T+1 horizon, the shifted sequence and the extra additive terms.
Reviewer B (round 1): resolved — FamHyp's docstring now says the form is INTENDED to match P0217/P0258 and that the match is CLAIMED, not proved, noting the T+1 horizon, shifted sequence and extra additive terms.
Reviewer C (round 1): resolved — The FamHyp docstring now says the form is INTENDED to match P0217/P0258's bound and the match is CLAIMED, not proved.

### Issue A3 (reviewer A, severity minor)
Location: Family.lean / FamHyp (and PR.md)
Problem: Kept from step 1, minor: FamHyp demands the step for every q ∈ [n/T, 1/32], although only q = qOf is used. It is disclosed in the title and Statement section. A sentence noting that the proof uses only the single rate qOf, so that weakening FamHyp to that rate would suffice, would help whoever discharges it.
Author (round 1): [fixed] Same fix as A1: new FamHypAt at the single rate qOf, with stepAtIn_at/main_at. PR.md has a 'Rate.' limitation saying FamHyp is uniform in q while the proof uses only qOf, so FamHypAt suffices.
Reviewer A (round 1): resolved — Same fix as A1. The weaker single-rate interface exists, and the docstring and Statement say that only it is used.
Reviewer B (round 1): resolved — Same fix as A1: FamHypAt plus a stated 'Rate.' limitation.
Reviewer C (round 1): resolved — Same fix as A1 (FamHypAt with stepAtIn_at/main_at).

### Issue A4 (reviewer A, severity minor)
Location: Family.lean / FamHyp docstring
Problem: Kept from step 1, minor: the docstring says 'This is the form of P0217/P0258's machine bound', while PR.md correctly says the match is CLAIMED and not proved. The docstring should say the same (e.g. 'intended to match').
Author (round 1): [fixed] Same fix as A2: the docstring now reads 'INTENDED to match ... CLAIMED, not proved here', consistent with PR.md.
Reviewer A (round 1): resolved — Same fix as A2. The docstring now says the match is CLAIMED.
Reviewer B (round 1): resolved — Same fix as A2; docstring and description now agree.
Reviewer C (round 1): resolved — Same fix as A2 (docstring wording).

### Issue B1 (reviewer B, severity minor)
Location: Family.lean / Pool.P0278.FamHyp
Problem: FamHyp is required for every rate q ∈ [n/T, 1/32], but stepAtIn_of_famHyp only uses the single rate q = qOf (max C 0 + 6) k n T. The conditional's hypothesis is thus stronger than what the conclusion needs, which makes the eventual discharge harder than necessary (a family proved only at the step's rate, as in P0262's chain with wB tied to qOf, would not discharge it). Not a defect of the implication; a weaker form (q = qOf c' k n T for the relevant c', or an explicit statement that the family is uniform in q) would be the tighter interface. The description should at least say that FamHyp is uniform in q.
Author (round 1): [fixed] FamHypAt (single rate q = qOf (max C 0 + 6) k n T, assumed only when n/T ≤ q) is the new weaker hypothesis. It gives the same conclusions (stepAtIn_at, main_at). A family proved only at the step's rate, as in P0262's chain with wB tied to qOf, can discharge it. famHypAt_of_famHyp relates it to the uniform FamHyp. The description states that FamHyp is uniform in q.
Reviewer A (round 1): resolved — FamHypAt is the single-rate form. A family proved only at the step's rate qOf (max C 0 + 6) k n T can discharge it, and main_at gives MinimaxPolylogAchievable from it.
Reviewer B (round 1): resolved — My issue: the weaker single-rate interface FamHypAt now exists and gives the same conclusions, so a family proved only at the step's rate can discharge it. Note (not an issue): the rate depends on C itself (q = qOf (max C 0 + 6) k n T), the same self-referential structure as P0161's DZStepAt; it is satisfiable whenever the family constant does not grow as q decreases.
Reviewer C (round 1): resolved — FamHypAt is the single-rate interface; a family proved only at the step's rate discharges it. Checked in Family.lean.

### Issue B2 (reviewer B, severity minor)
Location: Family.lean / Pool.P0278.FamHyp
Problem: (kept from step 1, minor, interface only) FamHyp is required for every q ∈ [n/T, 1/32] while the proof uses only q = qOf (max C 0 + 6) k n T. The description states the uniformity openly, so this is not an overclaim; a single-rate version would be an easier target for the remaining F1–F8 work.
Author (round 1): [fixed] Same fix as B1: the single-rate version FamHypAt is now part of the PR and is the stated target for the remaining work.
Reviewer A (round 1): resolved — Same fix as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same fix as B1.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title ('BASE part F3 and horizon arithmetic done') and Limitations ('The horizon slack: Tb ≤ 2T, a power-of-two process horizon')
Problem: FamHyp requires the regret of M over exactly T rounds, so P0262's horizon item F10 (P0201's dummy round, Tp + 1 machine rounds, padding/prefix argument to reach horizon T) is still part of the open hypothesis; what is done here is only the BASE-side horizon (Tb ≤ 2T and the tail Tb·e^{−qT}). Also FamHyp does not require Tb to be a power of two. Suggest: 'BASE part F3 and BASE-horizon arithmetic done (machine-horizon F10 remains inside FamHyp)'.
Author (round 1): [fixed] Title now says 'BASE part F3 and BASE-horizon arithmetic done; the machine-horizon item F10 remains inside the hypothesis'. The Limitations say FamHyp asks for the regret of M over exactly T rounds, so F10 (P0201's dummy round, Tp+1 machine rounds, padding/prefix to reach horizon T) is part of the open hypothesis. The 'power-of-two' wording is removed: Tb is any natural with Tb ≤ 2T.
Reviewer A (round 1): resolved — The revised title states that only the BASE-side horizon arithmetic is done and that the machine-horizon item F10 remains inside the hypothesis. This matches the Lean: FamHyp/FamHypAt require M's regret over exactly T rounds, and Tb is any natural with Tb ≤ 2T (no power-of-two condition).
Reviewer B (round 1): resolved — Title now says 'BASE part F3 and BASE-horizon arithmetic done; the machine-horizon item F10 remains inside the hypothesis', the Limitations say FamHyp asks for regret over exactly T rounds so F10 is open, and the power-of-two wording is gone, consistent with Tb being any natural ≤ 2T in the Lean.
Reviewer C (round 1): resolved — The revised title states 'BASE-horizon arithmetic done; the machine-horizon item F10 remains inside the hypothesis', and the author reports removing the power-of-two wording; the Lean (regret of M over exactly T rounds, Tb any natural ≤ 2T) matches that wording.


## Panel 1 (first): final votes
- Reviewer A: accept — A correct conditional reduction. FamHypAt (single rate qOf) and the uniform FamHyp each give P0173's StepAtIn for coin algorithms, and through mainCoin MinimaxPolylogAchievable. The BASE term, the tail and the BASE-side horizon arithmetic are proved from merged lemmas. The hypothesis is a genuine one-level step, neither vacuous nor trivial. All issues were minor interface or wording points and are fixed in the current revision.
- Reviewer B: accept — The Lean is a correct, honestly scoped reduction: FamHyp, and the weaker single-rate FamHypAt (FamHyp → FamHypAt by famHypAt_of_famHyp), imply P0173's StepAtIn for CoinCls with c = max C 0 + 6 and hence MinimaxPolylogAchievable. The BASE term (P0067 at H = ⌈4qT⌉), the tail and the constants are handled in Lean. The revised title, docstrings and limitations say that FamHyp/FamHypAt are open, that the match with P0217/P0258 is CLAIMED, and that F10 remains inside the hypothesis. All issues were minor and are fixed by the revision.
- Reviewer C: accept — The conditional is correct and honestly scoped: FamHyp (uniform in q) and the weaker single-rate FamHypAt each imply P0173's StepAtIn for CoinCls with c = max C 0 + 6 and hence MinimaxPolylogAchievable, with the BASE subsampling term, tail and qOf circularity discharged in Lean. The hypotheses are substantive (not vacuous, not trivially satisfiable), and all wording issues (claimed match with P0217/P0258, single-rate use, machine-horizon F10 left open) are fixed in the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands