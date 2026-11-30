# P0071: lemma — Expected regret of the one-level K-query pool baseline on P0063's coin array (P0045 C5+C6 assembled): E[regret] ≤ (θ+Rh)·NE + Bep·(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) + Bep·NE·P(some sub-pool > S), for any learner within Rh of the start pool per epoch (machine encoding, Hedge instantiation and parameters NOT done)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Expected regret of the one-level K-query pool baseline on P0063's coin array (P0045 C5+C6 assembled): E[regret] ≤ (θ+Rh)·NE + Bep·(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) + Bep·NE·P(some sub-pool > S), for any learner within Rh of the start pool per epoch (machine encoding, Hedge instantiation and parameters NOT done)
tags: upper-bound, pool, counting, certificate
depends: P0048, P0049, P0052, P0061, P0062, P0063

**Limitations first.**
- **K-query only**, with P0052's chain-cover process on true cumulative epoch losses.
- **Not a machine theorem.** The learner is an abstract per-run, per-epoch loss `A ω u` with two hypotheses:
  - within `Rh` of every copy in the start pool of epoch `u`;
  - within `Bep` of the comparator.

  The machine encoding (C7), the Hedge instantiation (P0061 `hedgeLoss_le` gives `Rh`) and the parameter arithmetic
  that makes the failure term small are **not** done here.
- The regret is in **epoch units**: `Σ_{u<NE} (A ω u − g u)` against one fixed comparator `istar`, whose epoch loss
  is `g u`.
- **Not yet the baseline's regret bound.** The bounded quantity is the coin-law average of `Σ_u (A ω u − g u)`, with
  `A` an abstract learner. It becomes a regret bound for a `QMachine` only after the machine encoding, the Hedge
  instantiation of `hA` with a concrete `Rh`, and the parameter choice. None of these is done here.
- **The margin θ is charged per epoch** (`θ·NE`), because P0061 `sum_le_oneLevel` bounds the number of walk intervals
  by the number of epochs. The first term is the intended `≈ NE·Rh` only if θ = O(1), as with exact (K-query)
  losses. With a length-dependent or estimate-based margin (bandit probes), this term would be too large to be
  useful.

**What it closes.** This assembles P0045's C5 and C6 for the one-level baseline:
- certificates for good opportunities: P0061, plus `cert_actual` here for copies that are actually sampled;
- the bad-opportunity count: P0048, with the clock-slot opportunity of P0062;
- the walk: P0049 via P0061 `sum_le_oneLevel`.

The good-run probability is P0063's. So, given the machine, the K-query baseline's regret is reduced to the
parameter recipe.

**`Pool/P0071/Coins.lean`**
- `Pool.P0071.cover_of_drop'` and `Pool.P0071.cert_actual`: certificates in the actual run, with no passivity
  needed. An evicted copy is never in the filter of the iteration that evicts it, so it is covered by that filter
  (`cover_of_evicted'`). P0061 needed `PassiveRun` because it transfers to the copy-free run.
- `Pool.P0071.exists_first_drop`: if a copy present at epoch `a` is absent after epoch `a + d`, it was dropped at some
  epoch `a' ∈ [a, a+d]`.
- Coin model.
  - Copies: `Copy n NE = Fin (NE·n)`, `cp a i = a·n + i`, `ent c = c/n`, with `ent_cp`, `cp_injective_left`,
    `ent_mono` and `ent_lt`.
  - Coins: `J = Slot NE L K × Copy`, P0063's array uncurried. `ωsOf` and `φOf` are P0063's readings.
- The opportunity of copy `c`, `Pool.P0071.Sopp c` / `Pool.P0071.vopp`:
  - its sampling slot `(inl (ent c), c)` is set to `true`;
  - its filter slots `(inr (a', ℓ, k), c)` with `(a', ℓ)` in P0062's `slots L (ent c) NE` are set to `false`.
- Under P0048's `force`:
  - `ωsOf_force_self`: the forced run samples `c`;
  - `agreeOff_ωs` and `agreeOff_φ`: forcing changes no other copy's coins;
  - `passive_force`: `c` is P0052-`PassiveRun` in the forced run, via P0062's `passiveRun_of_slots_lt`. P0063's
    `φOf` is false at and after epoch `NE`, so the tail condition holds deterministically.

**`Pool/P0071/Regret.lean`**
- `Pool.P0071.piS_ge`: the opportunity's probability is `≥ ps·(1−q)^{K(2L+NE/2^L+1)}`. Exactly one sampling slot is
  forced, and at most `K·|slots| ≤ K(2L+NE/2^L+1)` filter slots (P0062 `card_slots_le`).
- `Pool.P0071.wtv_uncurry`: P0048's weight of the uncurried array is P0046's `bw2` of the curried one.
- `Pool.P0071.evW`: the walk's eviction data for the copies of `istar`.
  - If the copy entering at `a` is sampled in `ω`, follow it in `ω`. If it is dropped at `a'`, the data is
    `some (a'+1)`; otherwise `some NE`.
  - If it is not sampled, follow the forced run. If the copy is dropped there at `a'`, the data is `some (a'+1)`;
    otherwise `none`, a bad epoch.
  - `Pool.P0071.hyp_evW`: the data satisfies P0049's `Hyp` (one level, unit epochs).
- `Pool.P0071.nb_le`: on a run with every sub-pool `≤ S`, each bad epoch `a` has `Surv a (force ω)`. Here `Surv`
  means the forced copy is in the pools after `NE` epochs and the forced run's sub-pools are `≤ S+1`; this uses P0052
  `pools_erase_of_passive`.
- **`Pool.P0071.run_bound`**: on a run with every sub-pool `≤ S` at epochs `≤ NE`,
  `Σ_{u<NE} (A ω u − g u) ≤ (θ+Rh)·NE + Bep·#{a : Surv a (force ω)}`. Good intervals are bounded by `cert_actual`
  or P0061 `cert_transfer`, or by presence to the end; bad epochs by `Bep`.
- `Pool.P0071.lvl_le` (levels `≤ L+1` under `levPR L`) and `Pool.P0071.cap_surv`: in every run at most `(L+2)(S+1)`
  opportunities satisfy `Surv`. This is P0048's cap.
- **`Pool.P0071.expected_bound`** (main). Assume `0 < ps ≤ 1` and `0 ≤ q < 1`, and that the hypotheses hold for every
  run. Then
  `Σ_ω wtv(pJ ps q) ω · Σ_{u<NE}(A ω u − g u) ≤ (θ+Rh)·NE + Bep·(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) + Bep·NE·P(¬good)`.
  On bad runs the pointwise bound is `Bep·NE`. Elsewhere it is `run_bound`, with P0048 `forced_count_card`.
- `Pool.P0071.notGood_eq`: the `P(¬good)` term equals the expression bounded by P0063's `prob_pools_large_le`, i.e.
  the sum over the curried array with weight `bw2 (qOf K ps q)`.

**Tests (`Pool/P0071/Tests.lean`).** Satisfiability only. Every hypothesis of `expected_bound` is discharged on two
concrete instances (`NE = 2`, `L = K = 1`, `ps = 1/2`, `q = 1/4`):
- a degenerate one (`n = 1`, all losses 0, zero learner);
- one with `n = 2` and copy-dependent losses (arm 0 loses 0 per epoch, arm 1 loses 1).

Neither shows that the bound is informative: no test evaluates the pool dynamics or shows that the right-hand side is
below the trivial `NE·Bep`. Informally (not proved), the bound is informative when `θ + Rh ≪ Bep`, the failure term
is small, and `(L+2)(S+1)/(ps(1−q)^{K(2L+NE/2^L+1)}) ≪ NE`. For example, with `ps = 1/n`, `q·K(2L+2) ≤ 1/2`
(so `(1−q)^{…} ≥ 1/2`) and `NE ≤ 2^L`, this means `2n(L+2)(S+1) ≪ NE`.

**What remains for a verified K-query (and, via P0015, single-query) baseline.**
1. A `Pool.P0064.QCoinAlg` (merged) whose state encodes the clock, the sub-pools and the pool copies' interval
   losses, and which plays Hedge over the start pool. Its update coins per epoch must be identified with the array.
   Its memory must be polylog.
2. `A ω u :=` that machine's epoch loss, with `Rh` from P0061 `hedgeLoss_le` and `Bep =` epoch length.
3. The parameter recipe: P0042's `delta` small (P0063 says this is hand arithmetic, not formalized), `θ` vs
   `Tmax`, and `S`, `M0`, `kk`, `q`. With `ps = 1/n`, `q·K(2L+2) ≤ 1/2` and `NE ≤ 2^L`, the bound reads
   `Õ(T'/√B + n·B·polylog)`, i.e. `Õ(n^{1/3}T'^{2/3})` (CLAIMED).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Regret.lean / expected_bound, run_bound (documentation)
Problem: The margin θ enters as θ·NE: charged per epoch, not per walk interval, because P0061.sum_le_oneLevel bounds the number of intervals by T. This is correct, but any summary of the result should say that θ must be O(1) (exact or K-query losses) for the first term to be the intended (θ+Rh)·NE ≈ NE·Rh. A length-dependent or estimate-based margin (bandit probes) would make this term useless.
Author (round 1): [fixed] PR.md limitations now say: θ is charged per epoch (θ·NE) because P0061 sum_le_oneLevel bounds the number of walk intervals by NE. The first term is the intended ≈ NE·Rh only for θ = O(1) (exact/K-query losses). A length-dependent or estimate-based margin (bandit probes) would make this term too large to be useful.
Reviewer A (round 1): resolved — The Lean already states θ·NE explicitly, so this was documentation only. The author added the θ = O(1) caveat (per-epoch charge via sum_le_oneLevel) to PR.md. PR.md is not present in my workspace, but the stated wording fully answers the point.
Reviewer B (round 1): resolved — Documentation point. The Lean is correct as stated: θ·NE appears explicitly in expected_bound. The author added the θ = O(1) caveat to PR.md. I could not open the revised PR.md in this workspace and accept the stated change, which is a pure wording fix.
Reviewer C (round 1): resolved — This is a documentation point. The author says PR.md now states that θ is charged per epoch and must be O(1). The Lean statements are unchanged and correct as stated.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: The only test instantiates the main theorem on an all-zero-loss instance with Rh = 0, so it shows that the hypotheses are jointly satisfiable but not that the conclusion is ever non-trivial (below NE·Bep). A comment or example giving a parameter regime where (L+2)(S+1)/π < NE would make the non-vacuity claim match what is shown.
Author (round 1): [fixed] Tests.lean header and PR.md now state that the tests show satisfiability only, not informativeness. PR.md adds an informal (explicitly not proved) regime in which the right-hand side is below NE·Bep: θ+Rh ≪ Bep, small failure term, and (L+2)(S+1)/π ≪ NE, e.g. 2n(L+2)(S+1) ≪ NE when ps = 1/n, q·K(2L+2) ≤ 1/2 and NE ≤ 2^L.
Reviewer A (round 1): resolved — I checked the revised Tests.lean header: it says both examples show satisfiability only and not that the RHS is below NE·Bep. The informal regime in PR.md is labelled unproved. The claim now matches what is shown.
Reviewer B (round 1): resolved — The revised Tests.lean header (checked) states that the tests show satisfiability only, not informativeness. The informal regime is labelled unproved.
Reviewer C (round 1): resolved — The Tests.lean header now says the tests show satisfiability only, not informativeness. That matches what the examples prove.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only test instantiates expected_bound with all losses 0 and the zero learner, so every term is trivially satisfied. It shows that the hypotheses are jointly satisfiable, but not on an instance where any copy is sampled, dropped or survives. A small instance in which hA holds with a nonconstant pool (e.g. one arm, ep = g, A = g) would show a non-degenerate use. This is minor: hA and hB are clearly satisfiable by a per-epoch Hedge in general.
Author (round 1): [fixed] Added a second example: n = 2, losses depending on the copy (arm 0 loses 0, arm 1 loses 1 per epoch), istar = 0, so covers between copies are non-trivial. All hypotheses are discharged. As stated in the file, it still checks satisfiability only and does not evaluate the pool dynamics.
Reviewer A (round 1): resolved — I checked the second example (n = 2, copy-dependent losses c.val % 2, istar = 0). It discharges all hypotheses, including hg via simp [cp], and it builds. It is labelled a satisfiability check.
Reviewer B (round 1): resolved — Checked the revised Tests.lean. The second example (n = 2, copy-dependent losses c.val % 2, istar = 0) discharges every hypothesis of expected_bound, including hg via simp [cp], with a non-constant loss profile. It is honestly labelled a satisfiability check.
Reviewer C (round 1): resolved — I checked the revised Tests.lean. The second example uses n = 2 with copy-dependent losses (c.val % 2) and discharges every hypothesis, including hg via simp [cp]. It is still a satisfiability check, and it is honestly labelled as one.

### Issue B2 (reviewer B, severity minor)
Location: Regret.lean / expected_bound (scope)
Problem: The quantity bounded is Σ_u (A ω u − g u) averaged over the coin law, with A an abstract per-epoch learner loss and g the comparator's per-epoch loss. It is not yet a regret of a P0001/QMachine; machine encoding, the Hedge instantiation of hA with a concrete Rh, and the parameter choice are not done. The title states this, but the description should not present the result as the baseline's regret bound without that qualification.
Author (round 1): [fixed] PR.md has a new limitation bullet: the bounded quantity is the coin-law average of Σ_u (A ω u − g u) with an abstract learner A. It becomes a QMachine regret bound only after the machine encoding, the Hedge instantiation of hA with a concrete Rh, and the parameter choice, none of which is done here.
Reviewer A (round 1): resolved — This is a scope statement. The Lean bounds the coin-law average of Σ(A − g) for an abstract learner, which is exactly what the added limitation bullet and the title say.
Reviewer B (round 1): resolved — This is a scope statement. The title already says that the machine encoding, the Hedge instantiation and the parameters are not done. The author added an explicit limitation bullet that the bounded quantity is the coin-law average of Σ(A − g) for an abstract learner. The Lean statement is unchanged and says exactly that.
Reviewer C (round 1): resolved — This is a scope statement in PR.md (an abstract learner, not yet a QMachine regret). The title already said that the machine encoding was not done, and the author added an explicit bullet. No Lean change is needed.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / PR.md 'Tests'
Problem: The non-vacuity instance is degenerate: all losses are 0 and the learner is 0, so hA and hB hold trivially. It shows that the hypotheses are jointly satisfiable, but no non-trivial use (a copy sampled, dropped or surviving with nonzero losses). Minor: in general the hypotheses are clearly met by a per-epoch Hedge.
Author (round 1): [fixed] Same fix as B1: a second, non-degenerate-loss instance. The text now calls the first instance degenerate and describes both as satisfiability checks only.
Reviewer A (round 1): resolved — Same fix as B1. The first instance is explicitly called degenerate in the Tests.lean header (checked).
Reviewer B (round 1): resolved — Same fix as B1. The first instance is now explicitly called degenerate in the Tests.lean header (checked).
Reviewer C (round 1): resolved — Same fix as B1. The first instance is now called degenerate and both are described as satisfiability checks.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: The only test is a non-vacuity instance with all losses 0 and the zero learner. There, every cover, certificate and bad-epoch term is trivial, so the test does not show that the bound is informative, i.e. that its RHS can be below the trivial NE·Bep on some instance with nontrivial pool dynamics. This is not required for a lemma PR, but the description should not suggest more than satisfiability.
Author (round 1): [fixed] The description now says explicitly that neither test shows the bound is informative. It gives an informal, unproved regime where the right-hand side is below NE·Bep.
Reviewer A (round 1): resolved — The Tests.lean header (checked) says neither test shows informativeness. The description no longer suggests more than satisfiability.
Reviewer B (round 1): resolved — The Tests.lean header (checked) says that neither example shows the right-hand side is below NE·Bep, so the claim matches what is shown.
Reviewer C (round 1): resolved — My issue. The header of Tests.lean (verified) says neither test shows that the bound is informative, and the author says PR.md does too. The claim now matches what is shown.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / PR.md 'Tests'
Problem: The non-vacuity instance uses all-zero losses and the zero learner, so it only shows that the hypotheses are satisfiable. It does not show that the bound is informative, i.e. that the RHS is below the trivial NE·Bep with nontrivial covers. PR.md claims only non-vacuity, so this is accurate; at most, one sentence could say the instance is degenerate.
Author (round 1): [fixed] PR.md 'Tests' and the Tests.lean header now say the first instance is degenerate (all losses 0, zero learner) and that both instances show satisfiability only.
Reviewer A (round 1): resolved — The first instance is called degenerate in Tests.lean (checked), and both are described as satisfiability checks.
Reviewer B (round 1): resolved — The Tests.lean header (checked) calls the first instance degenerate, and both are described as satisfiability checks only.
Reviewer C (round 1): resolved — My issue. The first instance is explicitly called degenerate in Tests.lean (verified).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves exactly the stated reduction for the one-level K-query pool baseline: actual-run and transferred certificates, the forced-copy count of bad epochs, the survivor cap (L+2)(S+1), and the expected bound on P0063's coin array, for an abstract learner within Rh of the start pool. All issues were documentation or test-labelling points and are fixed. The revised Tests.lean (checked, builds) adds a non-degenerate satisfiability instance and states honestly that informativeness is not shown. The limitations (abstract learner, K-query, θ = O(1), parameters not done) are in the title and description.
- Reviewer B: accept — The Lean statements correctly assemble P0045's C5+C6 for the one-level K-query baseline: certificates in the actual and forced runs, forced-insertion counting with a correct survivor cap and opportunity probability, and the one-level walk. Every issue was minor and was resolved by revisions to the tests or the text. No evidence of a defect exists.
- Reviewer C: accept — The Lean statements are correct and mean what the description says. They give an expected-regret bound for the abstract one-level K-query pool process, with any learner within Rh of the start pool per epoch, assembled faithfully from P0048/P0049/P0052/P0061/P0062/P0063. I checked the certificate orientation, the bad-epoch counting chain and the opportunity probability. All issues were minor documentation or test-labelling points and were fixed. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands