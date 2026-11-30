# P0207: lemma — P0194's round-level process (rule (b″) reads B̂): bad-point count in closed form, expected right-hand side of P0186's walk bound (NE·a₀ + M·count), P0186's rule hypothesis hrule and fake-data identity, via P0200's external-rule count with B̂ recomputed from the round coins' BASE part; these are the entry-order/copy-last runs with schedule levTh Ld, i.e. P0194's pool (up to NE, pool_eq_sort) only when P.lay = sortLay and P.lev = levTh Ld; no concentration, learner or regret bound

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0194's round-level process (rule (b″) reads B̂): bad-point count in closed form, expected right-hand side of P0186's walk bound (NE·a₀ + M·count), P0186's rule hypothesis hrule and fake-data identity, via P0200's external-rule count with B̂ recomputed from the round coins' BASE part; these are the entry-order/copy-last runs with schedule levTh Ld, i.e. P0194's pool (up to NE, pool_eq_sort) only when P.lay = sortLay and P.lev = levTh Ld; no concentration, learner or regret bound
tags: assembly, design-z, counting, upper-bound
depends: P0200, P0194, P0186, P0197, P0185, P0176, P0168, P0105

**Limitations first.**
- The runs counted are `dzRun`s driven by a coin PREFIX `yy : Fin NE → RC P` with the rule `rhXR P ℓ (extE extR yy)`
  (P0194's rule with B̂ recomputed from the prefix) and slot coins `zE … yy`. `Pool.P0207.dzRun_eq` / `pool_eq`
  identify them with P0194's own `dzRun`/`pool` (rule `rhD`, slot coins `zc`) on the extended coin sequence, up to
  unit `NE`; the statements themselves are about the prefix-driven runs.
- **Layout and schedule.** `count_bad_round`, `exp_walkRHS_round` and `hrule_round` are stated for the entry-order
  layout `sortLay` (actual run), the copy-last layout `lastLay` (forced runs), and P0085's level schedule
  `levTh Ld P.Bt`. `ParD` leaves P0194's `lay` (only `lay_mem`) and `lev` arbitrary. So these results concern
  P0194's own process only when `P.lay = sortLay P.sl` and `P.lev = levTh Ld P.Bt`. Under these two equalities,
  `Pool.P0207.pool_eq_sort` identifies P0194's pool with the counted entry-order run, up to unit `NE`. For any
  other layout or schedule they are about a different run.
- Further assumptions: `ParD.IsLaw`, `N > 0`, P0185's pool-size side conditions, and P0091's coin law `pC ps q`.
- `hrule_round` is deterministic and per run; it needs P0186's margin `Λ'(thread, age)` to be below P0194's per-copy
  margin `Λ c u` at the thread/age of each check (hypothesis `hΛ`). No probability is claimed for the other
  hypotheses of P0186's `ActHyp` (learner, IX, slot tails, BASE draw, B̂ width, `htrue`); `dz_incr_retired` gives
  the identity behind `hfake` (a retired copy's data grow by `Bm` per unit), the inequality `drawn ≤ Bm` is not
  formalized here.

**Why.** P0186 (merged) bounds Σ(Atrue − g − V) per run by a walk right-hand side `NE·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j
+ nBad_{D−1}·c`; P0197 took its expectation for `dzRun` with a FIXED rule. P0194's rule reads B̂, so P0185/P0197 did
not apply; P0200 (merged) proved the law step and count for rules reading an external coin part. This PR instantiates
P0200 for P0194 and closes P0186's `hrule` for it.

**Proved.**
`Pool/P0207/Round.lean` (P0194 instance of P0200):
- `extR rc = some (isB κ, yB, zB)`, `zOfR rc = κ.getD none` (= P0194's `zc`); `sBE`, `BhE`, `rhXR` (BASE's state,
  B̂ and rule (b″) recomputed from an external history); `sBE_congr`, `BhE_congr`, `causal_rhXR`;
  `sB_eq`, `Bh_eq`, **`rhD_eq : rhD P ℓ ω = rhXR P ℓ (extR ∘ ω)`**.
- `permR`, **`permActR`**: slot-kind permutations act on round coins preserving `zOfR`, `extR` and P0194's `wR`.
- `extω`, **`dzRun_eq`**, **`pool_eq`** (bridge above), **`pool_eq_sort`** (the same, under `P.lay = sortLay P.sl`
  and `P.lev = levTh Ld P.Bt`, with the counted run on the right), `ℓr_mem`.
- **`count_bad_round`**: E over `pC ps q` and `NE` round coins (weights `wR P`) of #{grid opportunities whose
  comparator copy is unsampled and, forced into its copy-last-within-thread run, is never evicted before `NE`}
  ≤ `D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta)`.

`Pool/P0207/Walk.lean`: **`exp_walkRHS_X`** — P0197's `exp_walkRHS_DZ` for P0200's generic coins: E[walk RHS] ≤
`NE·a₀ + M·Kb` for any bound `Kb` on the expected count, when all level weights `Bt_{j−1}·a_j` and `c` are ≤ `M`.

`Pool/P0207/Rule.lean` (any `dzRun`, rule `rhOf E Bmin Λ Bh` = "[E x ≤ u] ∧ [Bmin ∣ u+1] ∧ [Λ x u ≤ data since entry −
(Bh(u+1) − Bh(E x))]"): `dz_mem_aux_succ`, `dz_aux_mono` (P0186's `haux`), `dz_E_lt_of_mem_aux`, `dz_rule_of_first`
(at a first retirement the rule fired at the previous unit), `dz_incr_retired`, `sum_Ico_telescope`, `dz_margin`,
**`dz_hrule`** (P0186's `hrule` for the mixed record runs, `Bhat u = Bh(u+1) − Bh u`).

`Pool/P0207/Assemble.lean`: `rhXR_eq` (= `rhOf` with `BhE`, by `rfl`), **`exp_walkRHS_round`** (`exp_walkRHS_X` with
`count_bad_round`'s closed form as `Kb`), **`hrule_round`** (`dz_hrule` at P0194's prefix rule).

**Tests (`Pool/P0207/Tests.lean`, on P0194's test instance `Pool.P0194.Tests.par`).** `bhE_base` (positive: one BASE
round with loss 1 gives B̂ = cB = 4, both recomputed and P0194's `Bh`), `bhE_exploit` (negative: an exploitation round
leaves B̂ at 0), `rule_before_entry` (negative: the rule never fires before entry), `rule_fires` (positive),
`par_isLaw` (the instance satisfies `ParD.IsLaw`), `perm_weight` (the action preserves `wR`).

**Joint satisfiability (`Pool.P0207.Tests2`).** A second instance `parBig` is built to satisfy all side conditions:
- two copies with entry units 0 and 1;
- one thread of 53 slots at rate 1/106;
- layout `sortLay`, schedule `levTh 0`;
- `wB = wE = 1/4`, which satisfies `IsLaw` (`parBig_isLaw`), and `parBig_bt`.

On it, `pool_eq_sort` applies with `rfl, rfl`, and `count_bad_round` and `exp_walkRHS_round` are instantiated with
every hypothesis discharged (`NE = 2`, `ps = 1`, `q = 0`, P0185's closed-form side conditions incl. `hsl`).
`hrule_round` is instantiated with `Λ' ≡ −1`, so `hΛ` holds with equality. These are instantiation checks only. With
`ps = 1` every copy is sampled and the counted set is empty, so nothing is exercised non-trivially.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Assemble.lean / Pool.P0207.exp_walkRHS_round and hrule_round docstrings; Round.lean / count_bad_round docstring
Problem: The counted and walk runs use the entry-order layout sortLay P.sl (actual run) and lastLay (forced runs), not P0194's layout field P.lay, which ParD leaves arbitrary (only lay_mem). pool_eq/dzRun_eq identify P0194's pool with the dzRun at P.lay. So 'expected walk right-hand side of P0194's process' (and 'these runs are P0194's dzRuns') holds only for parameter sets with P.lay = sortLay P.sl; for any other layout (e.g. lay := fun _ _ _ => none, which satisfies lay_mem) the theorems are about a different run than P0194's pool. The statements are correct; the docstrings should state the assumption P.lay = sortLay P.sl (or name the runs as the sortLay/lastLay runs with P0194's rule and coins).
Author (round 1): [fixed] Added Pool.P0207.pool_eq_sort: under P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt, P0194's pool on the extended prefix equals (up to NE) the entry-order run with schedule levTh Ld P.Bt, prefix rule rhXR and prefix slot coins, i.e. the actual run of count_bad_round/exp_walkRHS_round/hrule_round. The docstrings of count_bad_round, exp_walkRHS_round, hrule_round and the Assemble module doc now say the theorems are about the sortLay/lastLay runs with schedule levTh Ld and concern P0194's process only under these two equalities.
Reviewer A (round 1): resolved — pool_eq_sort (gate-printed) proves P0194's pool = the sortLay/levTh Ld run with prefix rule and slot coins up to NE under P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt; the docstrings of count_bad_round/exp_walkRHS_round/hrule_round now carry that qualifier.
Reviewer B (round 1): resolved — pool_eq_sort (gate report) identifies P0194's pool with the sortLay/levTh run under P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt; docstrings now carry the qualifier.
Reviewer C (round 1): resolved — pool_eq_sort (gate-printed) identifies P0194's pool with the sortLay/levTh run under P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt; the docstrings now name the runs and the two equalities.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean
Problem: No test instantiates the main results (count_bad_round, exp_walkRHS_round, hrule_round). The tests only check auxiliary definitions (BhE, rhOf) and IsLaw of P0194's test instance, so they do not show that the long hypothesis lists of the main theorems are jointly satisfiable on any instance (they are inherited from P0185/P0200, which is plausible but not exhibited here).
Author (round 1): [fixed] Tests2 adds an instance parBig (two copies, one thread of 53 slots at rate 1/106, layout sortLay, schedule levTh 0, IsLaw: parBig_isLaw) on which count_bad_round and exp_walkRHS_round are instantiated with every hypothesis discharged (incl. hsl, hρS, hT, hp), pool_eq_sort applies with rfl rfl, and hrule_round is instantiated with Λ' ≡ −1 (hΛ by equality). Stated in PR.md as instantiation checks only (ps = 1 makes the counted set empty).
Reviewer A (round 1): resolved — Tests2 (checked in Tests.lean) instantiates count_bad_round and exp_walkRHS_round on parBig with every hypothesis discharged, pool_eq_sort with rfl rfl, and hrule_round with Λ' ≡ −1; the counted set is empty (ps = 1), which the description states as an instantiation check only.
Reviewer B (round 1): resolved — Tests2 instantiates count_bad_round, exp_walkRHS_round and hrule_round on parBig (IsLaw proved, 53 slots), discharging every hypothesis.
Reviewer C (round 1): resolved — Tests2 instantiates count_bad_round, exp_walkRHS_round and hrule_round on parBig (IsLaw, BtHyp, all side conditions discharged). With ps = 1 the counted set is empty, which the description states as an instantiation check only; joint satisfiability is now exhibited.

### Issue A3 (reviewer A, severity minor)
Location: PR.md title ('a bridge identifies P0194's pool with these runs up to NE') and Assemble.lean docstring of exp_walkRHS_round ('of P0194's process')
Problem: pool_eq identifies P0194's pool (layout P.lay) with the prefix-driven dzRun at P.lay, while the counted and walk runs use sortLay (actual) and lastLay (forced). They coincide only when P.lay = sortLay P.sl. The Limitations section says so; the title and the Lean docstrings should carry the same qualifier.
Author (round 1): [fixed] The title now says the runs are the entry-order/copy-last runs with schedule levTh Ld and are P0194's pool (up to NE, pool_eq_sort) only when P.lay = sortLay and P.lev = levTh Ld; the docstring of exp_walkRHS_round carries the same qualifier.
Reviewer A (round 1): resolved — The title now says the runs are P0194's pool only when lay = sortLay and lev = levTh Ld (pool_eq_sort); the exp_walkRHS_round docstring carries the same qualifier.
Reviewer B (round 1): resolved — Title now states the runs are P0194's pool only when P.lay = sortLay and P.lev = levTh Ld, citing pool_eq_sort.
Reviewer C (round 1): resolved — The title now carries the qualifier (P0194's pool only when lay = sortLay and lev = levTh Ld), and so does the exp_walkRHS_round docstring.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean
Problem: Carried from step 1: no test instantiates count_bad_round, exp_walkRHS_round or hrule_round, so joint satisfiability of their hypotheses is not exhibited here (it is plausible, being inherited from P0185/P0200).
Author (round 1): [fixed] Same as A2: Tests2 instantiates count_bad_round, exp_walkRHS_round and hrule_round on parBig.
Reviewer A (round 1): resolved — Same as A2: Tests2 instantiates the three main theorems.
Reviewer B (round 1): resolved — Same as A2: Tests2 instantiations.
Reviewer C (round 1): resolved — Same as A2: Tests2 instantiates the main theorems.

### Issue B1 (reviewer B, severity minor)
Location: Assemble.lean / Round.lean: count_bad_round, exp_walkRHS_round, hrule_round (lev argument)
Problem: All three main theorems are stated for runs with level schedule Pool.P0085.levTh Ld P.Bt, while P0194's actual pool (pool_eq, dzRun_eq) runs with P.lev. Nothing requires P.lev = levTh Ld P.Bt, so as stated the count/walk/rule results apply to P0194's process only when its ParD is built with that schedule. Add the hypothesis (or a corollary rewriting P.lev) and say so in the description; otherwise 'for P0194's round-level process' overstates.
Author (round 1): [fixed] Added pool_eq_sort with the hypotheses P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt (the corollary rewriting P.lev); the docstrings, title and limitations state that the main theorems apply to P0194's process only under P.lev = levTh Ld P.Bt (and the layout equality).
Reviewer A (round 1): resolved — pool_eq_sort takes P.lev = levTh Ld P.Bt as a hypothesis, and the scope is stated in the title, limitations and docstrings.
Reviewer B (round 1): resolved — pool_eq_sort takes P.lev = levTh Ld P.Bt (and the layout equality) as hypotheses; the scope is stated in title, limitations and docstrings.
Reviewer C (round 1): resolved — pool_eq_sort takes P.lev = levTh Ld P.Bt as a hypothesis and rewrites to the counted runs; title and limitations state the assumption.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: No test instantiates count_bad_round, exp_walkRHS_round or hrule_round on a ParD; the only ParD test (par, one slot) cannot satisfy hsl. Joint satisfiability of the combined hypotheses (IsLaw with Σ sl_j·xr_j ≤ 1 together with the large slot counts hsl, hρS, hT, hp) is not shown in this PR (it holds with large sl and small xr; upstream P0185/P0200 show it for the underlying closed form).
Author (round 1): [fixed] Tests2: a ParD instance parBig with IsLaw (1/4 + 1/4 + 53·(1/106) = 1) and 53 slots, on which hsl, hρS, hT, hp and all other hypotheses of count_bad_round and exp_walkRHS_round are discharged.
Reviewer A (round 1): resolved — parBig satisfies IsLaw (1/4 + 1/4 + 53/106 = 1) and all of hsl, hρS, hT, hp; count_bad_round and exp_walkRHS_round are instantiated.
Reviewer B (round 1): resolved — parBig satisfies IsLaw (1/4+1/4+53/106 = 1) together with hsl, hρS, hT, hp; count_bad_round and exp_walkRHS_round instantiated.
Reviewer C (round 1): resolved — parBig has 53 slots at rate 1/106 with IsLaw (1/4 + 1/4 + 53/106 = 1), and every side condition of count_bad_round/exp_walkRHS_round (hsl, hρS, hT, hp) is discharged in Tests2.

### Issue B3 (reviewer B, severity minor)
Location: PR.md Limitations / title vs count_bad_round, exp_walkRHS_round, hrule_round
Problem: Carried over from step 1. The limitations state that P0194's layout must be sortLay but not that its level schedule must be levTh Ld P.Bt: the theorems use Pool.P0085.levTh Ld P.Bt while pool_eq (P0194's pool) uses P.lev. Add 'P.lev = levTh Ld P.Bt' to the limitations (or a corollary with that hypothesis rewriting P.lev).
Author (round 1): [fixed] Limitations now list 'P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt' together, with pool_eq_sort as the corollary under both equalities.
Reviewer A (round 1): resolved — The limitations list both equalities, with pool_eq_sort as the corollary.
Reviewer B (round 1): resolved — Limitations list both equalities; pool_eq_sort is the corollary.
Reviewer C (round 1): resolved — The limitations now list both P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt, with pool_eq_sort as the corollary.

### Issue C1 (reviewer C, severity minor)
Location: Round.lean / count_bad_round (docstring) and Assemble.lean / exp_walkRHS_round, hrule_round vs. pool_eq / dzRun_eq
Problem: The bridge pool_eq identifies P0194's pool (layout P.lay, levels P.lev) with a dzRun. But count_bad_round, exp_walkRHS_round and hrule_round are stated for runs with layout sortLay P.sl (actual run) and levels levTh Ld P.Bt. P0194's ParD allows arbitrary lay and lev, so these results apply to P0194's actual process only when P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt. No hypothesis or lemma records this, yet count_bad_round's docstring says 'By dzRun_eq these runs are P0194's dzRuns with rhD and zc up to unit NE', which is true only under those two equalities. A one-line corollary (or a docstring/limitation sentence) stating the identification under P.lay = sortLay P.sl ∧ P.lev = levTh Ld P.Bt would close it.
Author (round 1): [fixed] pool_eq_sort is the requested one-line corollary (rw [pool_eq, hlay, hlev]); count_bad_round's docstring no longer claims the identification unconditionally, it now cites pool_eq_sort under the two equalities.
Reviewer A (round 1): resolved — pool_eq_sort is the requested corollary (rw [pool_eq, hlay, hlev]); count_bad_round's docstring cites it conditionally.
Reviewer B (round 1): resolved — pool_eq_sort is the requested corollary; count_bad_round's docstring cites it conditionally.
Reviewer C (round 1): resolved — pool_eq_sort is exactly the requested corollary under both equalities, and count_bad_round's docstring now cites it conditionally instead of claiming the identification outright.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test instantiates the main results (count_bad_round, exp_walkRHS_round, hrule_round, or pool_eq on a non-trivial prefix). Joint satisfiability of their long hypothesis lists is inherited from P0185/P0197 but not documented here. A positive control of hrule_round (e.g. with Λ' chosen so that hΛ holds with equality) or of pool_eq on P0194's test instance would document the intended use.
Author (round 1): [fixed] Tests2 instantiates count_bad_round, exp_walkRHS_round, pool_eq_sort and hrule_round (positive control with Λ' ≡ −1, hΛ with equality) on parBig.
Reviewer A (round 1): resolved — Tests2 instantiates count_bad_round, exp_walkRHS_round, pool_eq_sort and hrule_round on parBig.
Reviewer B (round 1): resolved — Tests2 positive controls for all main theorems, incl. hrule_round with Λ' ≡ −1.
Reviewer C (round 1): resolved — Tests2 instantiates count_bad_round, exp_walkRHS_round, pool_eq_sort and hrule_round (Λ' ≡ −1, hΛ with equality) on parBig; I checked the examples in Tests.lean.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title and limitations / Assemble.lean exp_walkRHS_round, hrule_round; Round.lean count_bad_round (docstring) vs pool_eq
Problem: Step-1 issue 1, narrowed by the description: the layout assumption lay = sortLay is stated, but the counted, walk and rule runs also fix the level function to Pool.P0085.levTh Ld P.Bt, while pool_eq/dzRun_eq identify P0194's pool built with P.lev. The title's 'a bridge identifies P0194's pool with these runs up to NE' and count_bad_round's docstring hold only if additionally P.lev = levTh Ld P.Bt (and P.lay = sortLay P.sl). This should be stated in the limitations (or given as a one-line corollary under both equalities).
Author (round 1): [fixed] Limitations and title now state both assumptions (lay = sortLay and lev = levTh Ld); pool_eq_sort gives the identification under both.
Reviewer A (round 1): resolved — The level-schedule assumption is now in the title and limitations alongside the layout assumption, and pool_eq_sort covers both.
Reviewer B (round 1): resolved — Both assumptions now in title and limitations.
Reviewer C (round 1): resolved — The level-function assumption P.lev = levTh Ld P.Bt is now stated in the title and limitations alongside the layout assumption, and pool_eq_sort proves the identification under both.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean
Problem: Carried over from step 1: no test instantiates count_bad_round, exp_walkRHS_round, hrule_round or pool_eq on a non-trivial instance. Joint satisfiability is inherited from P0185/P0197 but not documented here. Test coverage only.
Author (round 1): [fixed] Same as C2.
Reviewer A (round 1): resolved — Same as C2.
Reviewer B (round 1): resolved — Same as C2.
Reviewer C (round 1): resolved — Same as C2.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct instantiations of P0200's external-rule count and P0197-style walk expectation for P0194's B̂-reading rule (b″), plus P0186's hrule. After the revision, pool_eq_sort identifies P0194's pool with the counted runs under the stated equalities P.lay = sortLay P.sl and P.lev = levTh Ld P.Bt; the title, limitations and docstrings carry that scope, and Tests2 instantiates every main theorem on a lawful instance. No defect remains.
- Reviewer B: accept — The Lean correctly instantiates P0200's external-rule count for P0194's B̂-reading rule (proved identities rhD_eq/Bh_eq, causal rule, BASE-preserving slot permutations), gives the closed-form bad count, the expected walk right-hand side and P0186's hrule for both record branches. The revision adds pool_eq_sort, which ties these runs to P0194's pool exactly under P.lay = sortLay and P.lev = levTh Ld (now stated in title, limitations and docstrings), and Tests2 exhibits joint satisfiability of all main theorems on parBig. No defect remains.
- Reviewer C: accept — The statements are correct and mean what the revised description says. The counted, walk and rule runs are the sortLay/lastLay runs with schedule levTh Ld, with B̂ recomputed from the BASE part of the round coins. pool_eq_sort identifies them with P0194's pool exactly under P.lay = sortLay and P.lev = levTh Ld, and the title, limitations and docstrings state this. Tests2 exhibits joint satisfiability of all main theorems on a law-satisfying instance. Every issue was minor and is fixed in the current revision; no evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands