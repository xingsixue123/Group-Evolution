# P0216: lemma — Concentration of BASE's estimate B̂ in P0194's per-thread round-level process (the BASE half of the (b″) check bound; P0203 is the slot half): with cB·wB = 1 under a law of round kinds, B̂'s increments are unbiased for bPol whatever the pool does, and with probability ≥ 1 − 2(T+1)²e^{−L} over P0194's round coins, for every interval [a,b) ⊆ [0,T), |Σ_{[a,b)} (B̂ increment − bPol)| < widV((b−a)·cB, max(1, cB), L); B̂ only, no combination with the slot data yet

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0216.Tests.goodB_instance
Problem: The only instantiation of prob_not_goodB uses L = 1. Its right-hand side 2(T+1)²e^{−1} is ≥ 1 for every T ≥ 1, so the instantiated inequality is weaker than the trivial bound 'a probability is ≤ 1'. It shows that the hypotheses are jointly satisfiable, nothing more. Suggest a large-L instance (e.g. L = 2·log(T+1) + 5), or stating it as a satisfiability check only.
Author (round 1): [fixed] The docstring of goodB_instance now says it is a joint satisfiability check only (at L = 1 the bound 2(T+1)²e^{-1} is ≥ 1). New informative instance goodB_large: at L = 2·log(T+1) + 5 the good event fails with probability ≤ 2e^{-5} < 1 for every T. It uses bound_large (2(T+1)²e^{-L} = 2e^{-5}) and two_exp_neg_five_lt_one. PR.md is updated accordingly.
Reviewer A (round 1): resolved — goodB_instance is now documented as a satisfiability check only. goodB_large gives a non-trivial bound: failure probability ≤ 2e^{-5} < 1 at L = 2·log(T+1)+5, for every T (gate report: goodB_large, bound_large, two_exp_neg_five_lt_one).
Reviewer B (round 1): resolved — goodB_instance is now documented as joint satisfiability only. goodB_large (with bound_large and two_exp_neg_five_lt_one) gives failure probability ≤ 2e^{-5} < 1 at L = 2·log(T+1)+5 for every T, which is an informative instance.
Reviewer C (round 1): resolved — goodB_instance is now documented as a satisfiability check, and goodB_large proves a failure probability ≤ 2e^{-5} < 1 at L = 2·log(T+1)+5 for every T (via bound_large and two_exp_neg_five_lt_one): an informative instance.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0216.Tests.hcw_fails
Problem: The 'negative control' proves only the arithmetic fact 1·(1/4) ≠ 1. It does not exhibit the claimed failure, i.e. that with cB·wB ≠ 1 the centred increment DB has non-zero mean, so incrV_DB's mean field fails. The docstring claims 'B̂ is biased', which is not proved anywhere in the PR.
Author (round 1): [fixed] Added Pool.P0216.mean_DB (BConc.lean, for any cB): the conditional mean of DB given the prefix equals (cB·wB − 1)·bPol. On par1 (cB = 1, all losses 1, so bPol = 1), bias_par1 proves that the mean is −3/4 at every round and history. not_incrV_par1 proves ¬ IncrV (nuD par1 …) (DB par1 …) r v for every r and v, so the mean-zero field fails. hcw_fails is kept, documented only as the arithmetic fact that the hypothesis fails on par1.
Reviewer A (round 1): resolved — mean_DB (no cB·wB hypothesis) gives Σ_z wR·DB = (cB·wB − 1)·bPol. bias_par1 evaluates it to −3/4 on par1 = {par with cB := 1} with all losses 1, and par1 is a law (par1_law). not_incrV_par1 shows the IncrV mean field fails for every r and v. The bias is now proved.
Reviewer B (round 1): resolved — mean_DB proves the conditional mean (cB·wB − 1)·bPol for any cB. bias_par1 evaluates it to −3/4 on par1, and not_incrV_par1 shows that IncrV fails for every r, v. hcw_fails is now described only as the arithmetic failure of the hypothesis.
Reviewer C (round 1): resolved — mean_DB proves the conditional mean of DB is (cB·wB − 1)·bPol for any cB; bias_par1 evaluates it to −3/4 on par1 (all losses 1, so bPol = 1), and not_incrV_par1 shows IncrV's mean-zero field fails there. The bias is exhibited in Lean.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0216.Tests.goodB_instance
Problem: The instance uses L = 1, so the bound 2(T+1)²e^{−1} is ≥ 1 (trivial for a probability) for every T ≥ 1. The test shows the hypotheses are satisfiable, not that prob_not_goodB says anything non-trivial. Either say so in its docstring or instantiate a regime where the bound is < 1 (e.g. L = 3·log(T+2) for a fixed T).
Author (round 1): [fixed] Same fix as A1: goodB_instance is documented as satisfiability only, and goodB_large gives the bound ≤ 2e^{-5} < 1 at L = 2·log(T+1)+5 for every T.
Reviewer A (round 1): resolved — Same fix as A1 (goodB_large, docstring).
Reviewer B (round 1): resolved — Same fix as A1: satisfiability docstring plus the informative goodB_large, checked in the gate statements.
Reviewer C (round 1): resolved — Same fix as A1 (documented satisfiability check plus the informative goodB_large).

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0216.Tests.hcw_fails
Problem: Called a 'negative control: B̂ is biased and the hypothesis fails', but it only proves the arithmetic 1·(1/4) ≠ 1. It does not show that any conclusion of the PR (e.g. the mean-zero field of incrV_DB) fails without cB·wB = 1. Either reword the docstring to 'the hypothesis is not met by this instance', or prove that the mean of DB is nonzero there for some loss sequence.
Author (round 1): [fixed] Same fix as A2: mean_DB, bias_par1 (mean −3/4 on par1) and not_incrV_par1 (the IncrV mean field fails for all r and v). The docstring of hcw_fails now says only that the hypothesis fails on par1.
Reviewer A (round 1): resolved — Same fix as A2 (mean_DB, bias_par1, not_incrV_par1).
Reviewer B (round 1): resolved — Same fix as A2: bias_par1 and not_incrV_par1 exhibit the failure of a conclusion (the mean-zero field) without cB·wB = 1.
Reviewer C (round 1): resolved — Same fix as A2 (mean_DB, bias_par1, not_incrV_par1).

### Issue B3 (reviewer B, severity minor)
Location: PR.md Tests / Tests.lean Pool.P0216.Tests.hcw_fails
Problem: Carried over from step 1: the description says 'with cB = 1, cB·wB = 1/4 ≠ 1, so B̂ would be biased'. hcw_fails proves only the arithmetic inequality, not the bias. Reword to 'the hypothesis fails on this instance' or prove that incrV_DB's mean field fails there.
Author (round 1): [fixed] PR.md Tests paragraph rewritten. The bias is now proved (bias_par1 via mean_DB), not just asserted, and hcw_fails is described as the arithmetic failure of the hypothesis.
Reviewer A (round 1): resolved — The bias is now proved (bias_par1), so the PR.md wording is supported; hcw_fails is described only as the arithmetic failure of the hypothesis.
Reviewer B (round 1): resolved — The bias is now proved (bias_par1 via mean_DB), so the description's claim is backed by a declaration. hcw_fails's docstring says only that the hypothesis fails on par1.
Reviewer C (round 1): resolved — The bias is now proved (bias_par1) and hcw_fails is described only as the arithmetic failure of the hypothesis.

### Issue B4 (reviewer B, severity minor)
Location: PR.md Tests / Tests.lean Pool.P0216.Tests.goodB_instance
Problem: Carried over from step 1: called 'non-vacuity', but with L = 1 the bound 2(T+1)²/e is ≥ 1 for every T ≥ 1, so it shows only that the hypotheses are jointly satisfiable. Say so, or use an L for which the bound is < 1.
Author (round 1): [fixed] PR.md now calls goodB_instance a joint satisfiability check only, and lists goodB_large as the informative instance (failure probability ≤ 2e^{-5} < 1).
Reviewer A (round 1): resolved — PR.md calls goodB_instance a satisfiability check, and goodB_large is the informative instance.
Reviewer B (round 1): resolved — goodB_instance is documented as satisfiability only, and goodB_large is the informative instance.
Reviewer C (round 1): resolved — PR.md calls goodB_instance a satisfiability check and points to goodB_large for the informative bound.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0216.Tests.hcw_fails
Problem: The negative control is only the arithmetic fact 1·wB ≠ 1 for the modified instance; it does not exhibit the failure the hypothesis guards against (a nonzero conditional mean of DB, i.e. B̂ biased for bPol, when cB·wB ≠ 1). A test computing Σ_z wR z·DB(snoc ω z) = (cB·wB − 1)·bPol ≠ 0 on an instance with bPol > 0 would make the control meaningful. Test coverage only.
Author (round 1): [fixed] Done as suggested: mean_DB computes Σ_z wR z·DB(snoc ω z) = (cB·wB − 1)·bPol for any cB. bias_par1 evaluates it to −3/4 on par1, where bPol = 1 > 0. not_incrV_par1 derives that IncrV fails.
Reviewer A (round 1): resolved — mean_DB and bias_par1 compute the conditional mean (cB·wB − 1)·bPol = −3/4 ≠ 0 on an instance with bPol = 1.
Reviewer B (round 1): resolved — mean_DB computes Σ_z wR z·DB(snoc ω z) = (cB·wB − 1)·bPol, and bias_par1 gives −3/4 with bPol = 1 > 0, exactly as requested.
Reviewer C (round 1): resolved — Exactly the requested control: mean_DB gives Σ_z wR z·DB = (cB·wB − 1)·bPol, and bias_par1 gives −3/4 ≠ 0 on an instance with bPol = 1 > 0.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: goodB_run (the transport to the actual run, which downstream users will apply) is not instantiated by any test. Its hypotheses are trivially satisfiable, so this is a coverage remark only.
Author (round 1): [fixed] Added goodB_run_par, which instantiates goodB_run on P0194's test instance (interval [0, T)).
Reviewer A (round 1): resolved — goodB_run_par instantiates goodB_run on P0194's test instance (interval [0, T)).
Reviewer B (round 1): resolved — goodB_run_par instantiates goodB_run on P0194's test instance over [0, T).
Reviewer C (round 1): resolved — goodB_run_par instantiates goodB_run on P0194's test instance for the interval [0, T).

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0216.Tests.hcw_fails and the PR.md Tests paragraph
Problem: PR.md says the negative control shows that with cB·wB ≠ 1 'B̂ would be biased', but hcw_fails only proves the arithmetic fact cB·wB = 1/4 ≠ 1 for the modified instance. No declaration exhibits the bias (a nonzero conditional mean of DB). Either add a test computing the conditional mean (cB·wB − 1)·bPol ≠ 0, or reword it as 'the hypothesis fails for this instance'. Test/wording only.
Author (round 1): [fixed] Same as C1 and B3: the bias is exhibited (bias_par1, not_incrV_par1), and the PR.md wording is updated.
Reviewer A (round 1): resolved — Same as C1/B3: the bias is exhibited and the wording is updated.
Reviewer B (round 1): resolved — Same as C1/B3: the bias is exhibited and the wording of hcw_fails is corrected.
Reviewer C (round 1): resolved — The PR.md wording is updated and the bias is proved by bias_par1 and not_incrV_par1.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean
Problem: goodB_run, the run-level form downstream users apply, is not instantiated by any test (its hypotheses are trivially satisfiable). Coverage only.
Author (round 1): [fixed] Same as C2: goodB_run_par.
Reviewer A (round 1): resolved — Same as C2: goodB_run_par.
Reviewer B (round 1): resolved — Same as C2: goodB_run_par.
Reviewer C (round 1): resolved — Same as C2: goodB_run_par.


## Panel 1 (first): final votes
- Reviewer A: accept — P0216 proves interval-uniform two-sided concentration of P0194's BASE estimate B̂ around Σ bPol under a law of round kinds with cB·wB = 1. I checked the mean, range and variance hypotheses by hand, and the pathwise transport goodB_run is correct. The description matches the Lean and states its limitations. All minor test issues are fixed in the revision: goodB_large is an informative instance; mean_DB, bias_par1 and not_incrV_par1 exhibit the bias when cB·wB ≠ 1; goodB_run_par instantiates the run-level form.
- Reviewer B: accept — The statements are correct and mean what the description says. Under cB·wB = 1 and a law of round kinds, B̂'s centred increments are unbiased with range and variance cB, independent of the pool. P0158's all-interval two-sided good event fails with probability ≤ 2(T+1)²e^{−L}, and its run-level form goodB_run holds. Every issue concerned tests or wording and is fixed in the current revision (goodB_large, mean_DB, bias_par1, not_incrV_par1, goodB_run_par).
- Reviewer C: accept — The Lean proves, as stated in the title, that B̂'s centred increments are unbiased for BASE's policy loss when cB·wB = 1 (with variance and range cB), an interval-uniform two-sided Freedman bound with failure probability ≤ 2(T+1)²e^{−L} over P0194's round coins, and its transport to the actual run. All issues were test or wording points and are fixed: an informative large-L instance, an exhibited bias when cB·wB ≠ 1 (mean_DB, bias_par1, not_incrV_par1), and a run-level test. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands