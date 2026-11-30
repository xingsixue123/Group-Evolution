# P0230: lemma — An integer twin of P0225's self-rounding ALG (abstract, still unbounded numbers): state = learner time, grid index kL, last present experts and per level (integer IX loss since wake, kL at wake); its marginal EQUALS the ALG's marginal and its integer IX losses are G × the ALG's, and one exploitation round preserves the correspondence, given that new active copies were never present before and learner time < 2^L; no finite type, no process, no memory bound yet

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: An integer twin of P0225's self-rounding ALG (abstract, still unbounded numbers): state = learner time, grid index kL, last present experts and per level (integer IX loss since wake, kL at wake); its marginal EQUALS the ALG's marginal and its integer IX losses are G × the ALG's, and one exploitation round preserves the correspondence, given that new active copies were never present before and learner time < 2^L; no finite type, no process, no memory bound yet
tags: learner, finite-state, design-z, hedge, upper-bound
depends: P0225, P0212, P0102, P0089, P0134, P0179, P0019

**Why.** P0201's machine needs a finite ALG state (P0212's `AState` stores real sequences). P0225 showed that a twin
needs a perturbation that sees the round's losses, and gave the self-rounding rule `ρ⋆`. This PR proves the
mathematical half of the twin: the ALG `withAlgG … (ρStar …)` (with `G ≥ 1`) can be run from integer data. Every
quantity it uses (the marginal, hence the draw, and the IX data) is a function of the learner time, one integer grid
index `kL`, and, for each expert present at the last learner time and each level `ℓ ≤ L`, two integers. A bounded
encoding into a finite type, and the process-level simulation, are the next step (separate PR).

**Limitations first.**
- Abstract: no `ParD`, no process run, no finite type, no bounds on the stored integers here. `TS` has `ℕ` fields and
  a function `dat`. The finite encoding (at most `|active| + 1` entries, capped integers) and its memory count are
  not done.
- Two run-level hypotheses are taken as arguments, not discharged:
  - `HentV σ V`: active copies that were not present at the previous learner time were never present before.
    For P0194's process this should follow from P0215 (active sets are intervals), not done here.
  - `σ.k < 2^L` (learner time below the dyadic horizon).
- `G ≥ 1` is needed (`0 < G`): the grid losses `ixA = ⌊G·x⌋₊/G` are then exactly integer multiples of `1/G`.
- The twin is proved only for P0225's `ρ⋆` ALG; other perturbation rules (for example P0212's draw-blind `ρr`) are
  not covered. The negative control `not_inv_pos` shows only that a state recording a positive perturbation violates
  `Inv` (self-rounding perturbations are `≤ 0`).

**Core (`Core.lean`).**
- `Pool.P0230.pw_scale`: P0089's weights read `η` and the losses only through their products.
- `Pool.P0230.cR b G = b/G`, and `kLr`, `lwr` (P0102's explicit integer run `stS` with learning rate `η/G` and
  integer losses `b`).
- **`Pool.P0230.selfRound_eq`**: if a perturbation sequence is self-rounding (P0225's `selfRho` of P0089's own weights
  and the round's data) at learner times `< K ≤ 2^L`, and copies never come back, then it IS P0102's rounding error
  `rho` of the integer run.
- **`Pool.P0230.selfRound_pw`**: then P0089's weights at every `t ≤ K` (`t < 2^L`) and present copy/level are
  P0102's integer weights `mw (η/G) ε kL lw`. `selfRound_awakeMass`: the awake mass is P0102's `mA`.
- `Pool.P0230.stS_congr`: P0102's run at time `u` reads the data of times `< u` only.

**The twin (`Twin.lean`).** `Pool.P0230.TS` (fields `k`, `kL`, `ent`, `dat`), `Pk V` (meta-arm and active copies),
`lwOf` (carried data if present at the last learner time and no new level-`ℓ` block, else `(0, kL)`: P0102's
`stepS`), `mwT = exp(−(η/G)·C + ε(kL − kw))`, `mAT`, `pmargT`, `drawOf` (P0179's draw of a marginal; `drawA_eq_drawOf`
is `rfl`), `bOfP`/`bT` (integer IX losses; `ixA_eq_bOfP`), `mA'T`, `incT`, `updT`, `t0`.

**Correspondence (`Corr.lean`).**
- `Pool.P0230.prH`, `prX`, `bH` (the ALG state's presence sets and integer losses), `Inv` (grid data,
  self-rounding perturbations, copies never come back), `HentV`, and `Rel σ τ` (same learner time; `τ.kL` and
  `lwOf τ f ℓ` for `ℓ ≤ L` are P0102's run of `σ`'s data at `σ.k`).
- **`Pool.P0230.pmargT_eq`**: `Inv σ`, `Rel σ τ`, `HentV σ V`, `σ.k < 2^L`, `0 < G` ⟹
  `pmargT … τ V = pmarg η L σ V`.
- **`Pool.P0230.drawOf_pmargT`**: the twin's draw is `drawA`. **`Pool.P0230.ixA_eq_bT`**: `ixA … = bT …/G`.
- **`Pool.P0230.inv_upd`** and **`Pool.P0230.rel_upd`**: under the same hypotheses, for every draw coin `d`, draw `ch`
  and loss bit `bit`, the ALG's update `P0225.updAG … (P0225.ρStar …)` and the twin's update `updT` preserve `Inv`
  and `Rel`.
- `Pool.P0230.inv_s0A`, `rel_s0A`: the initial states. Helpers: `hent_prX`, `self_prX`, `aw_prX_lt`, `cR_bH_lt`,
  `prH_upd_lt`, `prH_upd_k`, `bH_upd_lt`, `bH_upd_k`, `c_upd_k`, `floor_mul_div`.

**Tests (`Tests.lean`).**
- `pmargT_t0` (positive): at the start with no active copy, the twin puts mass `1` on the meta-arm.
- `pmargT_inactive` (negative): an inactive copy has twin marginal `0`.
- An `example` instance of `pmargT_eq` at the initial states, every hypothesis discharged.
- An `example`: one exploitation round from the start preserves `Inv` and `Rel` (`inv_upd`, `rel_upd`, with
  `ε = 1/8`, `G = 1`, `L = 1`).
- `not_inv_pos` (negative): a state whose recorded perturbation is `1 > 0` violates `Inv`, because self-rounding
  perturbations are `≤ 0`.
- Two chained rounds, the second from learner time 1. `Inv.self` has content there; `HentV` is discharged only
  trivially (at `k = 1` its conclusion is its hypothesis). No test has `k ≥ 2`, where `HentV` can fail:
  - `hentV1`: at learner time 1, `HentV` holds (trivially) for every active set;
  - `pmargT_eq_round2`: the correspondence at learner time 1 for any second-round active set;
  - `two_rounds`: `inv_upd` and `rel_upd` applied twice keep `Inv` and `Rel`;
  - instances for a copy entering at learner time 1 (`∅` then `{0}`) and for a copy active in both rounds (`{0}`
    twice), which exercises `lwOf`'s carried branch.


## Issues and discussion
### Issue A1 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: The coverage gap is closed by Tests.lean (inv1, rel1, two_rounds, pmargT_eq_round2 at learner time 1). My Evidence/TwoStep.lean is a positive satisfiability check (a second round goes through); it shows no defect of the PR, only the gap that is now covered.
Location: Tests.lean (the two examples)
Problem: The tests exercise the correspondence only from the start state s0A (learner time 0), where Inv's fields and HentV are vacuous (no earlier learner times). No test applies inv_upd / rel_upd / pmargT_eq at a state with k ≥ 1, where Inv.self and HentV have content. My evidence Evidence/TwoStep.lean shows the second round goes through (HentV discharged at k = 1), so this is a coverage gap, not a defect.
Evidence Evidence/TwoStep.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.twoStep Pool.P0230.inv_upd
import Pool.P0230.Corr

open Pool.P0230 Pool.P0212

/-- Two chained exploitation rounds (same active set) keep `Inv` and `Rel`: `HentV` at `k = 1` is discharged
because every expert of `Pk V` was already present at learner time `0`. -/
theorem Ev.twoStep (V : Finset (Fin 1)) (d : Fin 1) (ch ch' : Option (Fin 1)) (bit bit' : Bool) :
    let σ1 := Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) (s0A : AState (Fin 1)) V d ch bit
    let τ1 := updT 1 (1 / 8) 1 1 1 1 (1 / 4) t0 V ch bit
    Inv 1 (1 / 8) 1 1 (Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) σ1 V d ch' bit') := by
  intro σ1 τ1
  have hI : Inv 1 (1 / 8) 1 1 σ1 := inv_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])
  have hR : Rel 1 (1 / 8) 1 1 σ1 τ1 := rel_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])
  have hk : σ1.k = 1 := rfl
  have hV : HentV σ1 V := by
    intro u hu f hf hfu
    have hu0 : u = 0 := by rw [hk] at hu; omega
    subst hu0
    exact absurd (by rw [show (0 : ℕ) = (s0A : AState (Fin 1)).k from rfl, prH_upd_k]; exact hf) hfu
  exact inv_upd one_pos hI hR hV (by rw [hk]; norm_num)

```
Author (round 1): [fixed] Tests.lean now chains two rounds from learner time 1, where HentV has content. hentV1 proves HentV at k = 1 for EVERY active set. pmargT_eq_round2 is the correspondence at learner time 1. two_rounds applies inv_upd and rel_upd twice. This follows the reviewer's Evidence/TwoStep.lean, generalized to any first- and second-round active sets.
Author (round 2): [fixed] Unchanged from round 1 (resolved by all reviewers): two_rounds, pmargT_eq_round2 and inv1/rel1 apply the correspondence at learner time 1, where Inv.self has content.
Reviewer A (round 1): resolved — Tests.lean now chains two rounds (inv1, rel1, two_rounds, pmargT_eq_round2) and applies inv_upd/rel_upd/pmargT_eq at learner time 1, where Inv.self has content (a recorded self-rounding perturbation at time 0); the instance {0} then {0} uses lwOf's carried branch. The HentV part is only tautological at k = 1 (see my new issue), but the coverage gap I raised is closed.
Reviewer B (round 1): resolved — Tests.lean now has inv1, rel1, two_rounds and pmargT_eq_round2 (in the gate report), which apply inv_upd/rel_upd/pmargT_eq at learner time 1, where Inv.self records a self-rounding perturbation at time 0.
Reviewer C (round 1): resolved — Tests.lean now has hentV1 (HentV at learner time 1 for every active set), pmargT_eq_round2 (pmargT_eq applied at k = 1 with all hypotheses discharged) and two_rounds (inv_upd/rel_upd chained twice); the gate report lists them.
Reviewer A (round 2): resolved — two_rounds, pmargT_eq_round2, inv1, rel1 apply the correspondence at learner time 1, where Inv.self has content; unchanged from round 1.
Reviewer B (round 2): resolved — inv1, rel1, two_rounds and pmargT_eq_round2 apply the correspondence at learner time 1, where Inv.self has content.
Reviewer C (round 2): resolved — two_rounds, inv1/rel1 and pmargT_eq_round2 apply inv_upd/rel_upd/pmargT_eq at learner time 1, where Inv.self records a self-rounding perturbation at time 0.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations, last bullet ('With any other rule (for example P0212's draw-blind ρr) the invariant Inv.self fails (see the negative control)')
Problem: Not supported by the Lean. not_inv_pos shows only that a state whose recorded perturbation is 1 violates Inv. It shows nothing about P0212's ρr, and 'any other rule' is false as a universal statement: another rule can agree with ρ⋆ on particular states. Suggested wording: 'the correspondence is proved for P0225's ρ⋆ only; the negative control shows that a positive recorded perturbation violates Inv'.
Author (round 1): [concede] Reworded in PR.md Limitations: 'The twin is proved only for P0225's ρ⋆ ALG; other perturbation rules (for example P0212's draw-blind ρr) are not covered. The negative control not_inv_pos shows only that a state recording a positive perturbation violates Inv (self-rounding perturbations are ≤ 0).' The universal claim about other rules is removed.
Author (round 2): [concede] Unchanged from round 1 (resolved): the limitation says only ρ⋆ is covered, and not_inv_pos only shows that a positive recorded perturbation violates Inv.
Reviewer A (round 1): resolved — The author conceded and reworded the limitation: the twin is proved only for P0225's ρ⋆, other rules are not covered, and not_inv_pos is described as showing only that a positive recorded perturbation violates Inv. That matches the Lean.
Reviewer B (round 1): resolved — Conceded and reworded: the twin is proved only for ρ⋆, and not_inv_pos is described only as a positive recorded perturbation violating Inv. This matches the Lean.
Reviewer C (round 1): resolved — The author replaced the universal claim with: proved only for ρ⋆, other rules such as P0212's ρr not covered, and not_inv_pos only shows a positive recorded perturbation violates Inv. That matches the Lean. (PR.md is not in my review workspace; judged on the quoted replacement text.)
Reviewer A (round 2): resolved — Limitation reworded: only ρ⋆ is covered; not_inv_pos shows only that a positive recorded perturbation violates Inv.
Reviewer B (round 2): resolved — The limitation now covers ρ⋆ only, and not_inv_pos is described only as a positive recorded perturbation violating Inv.
Reviewer C (round 2): resolved — Limitation reworded: only ρ⋆ is covered; not_inv_pos only shows a positive recorded perturbation violates Inv. Matches the Lean.

### Issue A3 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same as A1: duplicate of A1 from step 1; the evidence is a positive satisfiability check, not a defect, and the tests now cover the second round.
Location: Tests.lean (the two examples)
Problem: (From step 1.) The correspondence is exercised only from s0A (learner time 0), where Inv and HentV are vacuous. Evidence/TwoStep.lean shows that a second round from learner time 1 goes through (HentV discharged). Coverage gap, not a defect.
Evidence Evidence/TwoStep.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.twoStep Pool.P0230.inv_upd
import Pool.P0230.Corr

open Pool.P0230 Pool.P0212

/-- Two chained exploitation rounds (same active set) keep `Inv` and `Rel`: `HentV` at `k = 1` is discharged
because every expert of `Pk V` was already present at learner time `0`. -/
theorem Ev.twoStep (V : Finset (Fin 1)) (d : Fin 1) (ch ch' : Option (Fin 1)) (bit bit' : Bool) :
    let σ1 := Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) (s0A : AState (Fin 1)) V d ch bit
    let τ1 := updT 1 (1 / 8) 1 1 1 1 (1 / 4) t0 V ch bit
    Inv 1 (1 / 8) 1 1 (Pool.P0225.updAG 1 1 1 1 1 (1 / 4) (Pool.P0225.ρStar 1 1 1 1 1 (1 / 4) (1 / 8)) σ1 V d ch' bit') := by
  intro σ1 τ1
  have hI : Inv 1 (1 / 8) 1 1 σ1 := inv_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])
  have hR : Rel 1 (1 / 8) 1 1 σ1 τ1 := rel_upd one_pos inv_s0A rel_s0A (fun u hu => by simp [s0A] at hu) (by simp [s0A])
  have hk : σ1.k = 1 := rfl
  have hV : HentV σ1 V := by
    intro u hu f hf hfu
    have hu0 : u = 0 := by rw [hk] at hu; omega
    subst hu0
    exact absurd (by rw [show (0 : ℕ) = (s0A : AState (Fin 1)).k from rfl, prH_upd_k]; exact hf) hfu
  exact inv_upd one_pos hI hR hV (by rw [hk]; norm_num)

```
Author (round 1): [fixed] Same fix as A1: two_rounds / pmargT_eq_round2 / hentV1 in Tests.lean exercise the second round from learner time 1 with a non-vacuous HentV.
Author (round 2): [fixed] Same as A1 (resolved).
Reviewer A (round 1): resolved — Same revision as A1.
Reviewer B (round 1): resolved — Same revision as A1 (two_rounds, pmargT_eq_round2).
Reviewer C (round 1): resolved — Same fix as A1: two_rounds and pmargT_eq_round2 exercise the second round from learner time 1.
Reviewer A (round 2): resolved — Same as A1.
Reviewer B (round 2): resolved — Same revision as A1.
Reviewer C (round 2): resolved — Same revision as A1.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean / hentV1 (and the author's answers to A1, B1: 'HentV has content' / 'non-vacuous HentV')
Problem: At learner time k = 1, HentV is a tautology: its conclusion ∀ u' ≤ u, f ∉ prH σ u' with u = 0 forces u' = 0, which is exactly the hypothesis f ∉ prH σ 0. The proof of hentV1 is that one-line argument and holds for every V'. So the tests still never exercise HentV where it can fail (k ≥ 2, a copy present at time 0, absent at 1, present again at 2), and calling it 'non-vacuous at k = 1' is inaccurate. This does not affect the theorems. If PR.md says HentV is exercised non-vacuously, it should say 'discharged (trivially at k = 1)', or a k = 2 instance should be added.
Author (round 2): [concede] Correct: at k = 1, HentV's conclusion (∀ u' ≤ 0) is its own hypothesis at u = 0, so hentV1 is a tautology. Tests.lean (the section docstring and pmargT_eq_round2's docstring) and PR.md now say this. Inv.self has content at k = 1; HentV is discharged only trivially there and can fail only from k = 2 on; no k ≥ 2 instance is given. The theorems are unchanged.
Reviewer B (round 1): unresolved — Correct observation. At k = 1, HentV's conclusion (∀ u' ≤ 0, f ∉ prH σ u') is exactly its hypothesis f ∉ prH σ 0, so hentV1 is a tautology for every V'. Yet Tests.lean's module docstring (line 54: 'HentV at k = 1 then has content') and pmargT_eq_round2's docstring ('with a non-vacuous HentV') still say otherwise. Minor wording issue only; it does not affect any theorem. Fix: 'HentV is discharged (trivially at k = 1)', or add a k = 2 instance where it can fail.
Reviewer C (round 1): resolved — The text of A4 was not shown in my discussion view (only A1–A3, B1–B3, C1–C3 were listed). Judging the current revision directly: I re-checked the Lean and the gate report and found no remaining defect; all listed issues are fixed by two_rounds/pmargT_eq_round2/hentV1 and the reworded limitation. If A4 raises a point not covered by these, my status should be read as 'no evidence of a defect seen by me'.
Reviewer A (round 2): resolved — Conceded and corrected: Tests.lean's section docstring (line 55) and pmargT_eq_round2's docstring now say HentV holds only trivially at k = 1 (its conclusion ∀ u' ≤ 0 is its own hypothesis). PR.md is said to state the same. The theorems are unchanged and correct; no claim of a non-vacuous HentV remains in the Lean files.
Reviewer B (round 2): resolved — Conceded and fixed in the Lean docstrings. Tests.lean lines 54-55 now say HentV is discharged 'only TRIVIALLY' at k = 1, and pmargT_eq_round2's docstring says 'HentV holds trivially at k = 1'. No theorem was affected. The claim now matches what hentV1 proves.
Reviewer C (round 2): resolved — Now visible to me and correct as an observation: at k = 1, HentV's conclusion is its own hypothesis, so hentV1 is a tautology. The revision states this: Tests.lean lines 54–55 say HentV is discharged only TRIVIALLY at k = 1 and can fail only from k = 2, and pmargT_eq_round2's docstring says 'HentV holds trivially at k = 1'. The theorems are unaffected; the inaccurate 'non-vacuous' wording is gone.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only Inv/Rel tests (the two examples) start from s0A, where HentV is vacuous (σ.k = 0) and only one round is taken. No test exercises HentV non-vacuously or chains two rounds (e.g. a copy entering at learner time 1). I checked in a scratch file that this works (two rounds on Fin 1, copy 0 entering at time 1, pmargT_eq applies). Adding such a test would show that the step hypotheses compose along a run.
Author (round 1): [fixed] Added two_rounds (two chained rounds keep Inv and Rel) with an instance where copy 0 enters at learner time 1 (active sets ∅ then {0}), and pmargT_eq_round2 (the correspondence at learner time 1). hentV1 discharges HentV at k = 1 for every active set.
Author (round 2): [fixed] Unchanged from round 1 (resolved): two_rounds covers ∅ then {0} (a copy entering at learner time 1). The wording about HentV is corrected per A4.
Reviewer A (round 1): resolved — two_rounds with ∅ then {0} (a copy entering at learner time 1) and pmargT_eq_round2 now exist and compile. HentV is discharged there, though at k = 1 it holds trivially (new issue A4).
Reviewer B (round 1): resolved — two_rounds is stated for arbitrary first- and second-round active sets, so it covers ∅ then {0} (copy 0 entering at learner time 1), and pmargT_eq_round2 gives the correspondence at learner time 1. HentV holds there only trivially (A4), but the coverage I asked for (two chained rounds, an entering copy) is present.
Reviewer C (round 1): resolved — two_rounds is stated for arbitrary first and second active sets, so it covers ∅ then {0} (a copy entering at learner time 1), with HentV discharged by hentV1.
Reviewer A (round 2): resolved — two_rounds covers ∅ then {0} (copy entering at learner time 1); the HentV wording is corrected per A4.
Reviewer B (round 2): resolved — two_rounds covers ∅ then {0} (a copy entering at learner time 1), and pmargT_eq_round2 gives the correspondence at learner time 1. The HentV wording is corrected per A4.
Reviewer C (round 2): resolved — two_rounds covers ∅ then {0} (a copy entering at learner time 1), with the correspondence at learner time 1 (pmargT_eq_round2); the HentV wording is corrected per A4.

### Issue B2 (reviewer B, severity minor)
Location: PR.md Limitations, last bullet / Tests.lean not_inv_pos
Problem: 'With any other rule (for example P0212's draw-blind ρr) the invariant Inv.self fails (see the negative control)' is not what the negative control proves. not_inv_pos shows only that one state with recorded perturbation 1 > 0 violates Inv. Nothing about P0212's ρr is proved, and 'any other rule' is false as stated: a rule that coincides with ρ⋆ on the run's states also satisfies Inv. Reword to e.g. 'the invariant requires self-rounding perturbations (≤ 0); a state recording a positive perturbation violates it (not_inv_pos)'.
Author (round 1): [concede] Reworded as suggested: the twin is proved only for ρ⋆, and not_inv_pos shows only that a state with a positive recorded perturbation violates Inv. Nothing is claimed about P0212's ρr or about other rules.
Author (round 2): [concede] Unchanged from round 1 (resolved).
Reviewer A (round 1): resolved — Reworded as suggested; nothing is claimed about P0212's ρr or about other rules.
Reviewer B (round 1): resolved — The limitation was reworded as suggested: nothing is claimed about P0212's ρr or about other rules.
Reviewer C (round 1): resolved — Conceded and reworded as suggested; the remaining claim matches not_inv_pos.
Reviewer A (round 2): resolved — Reworded as suggested; nothing claimed about P0212's ρr or other rules.
Reviewer B (round 2): resolved — Reworded as suggested; nothing is claimed about other rules.
Reviewer C (round 2): resolved — Reworded as suggested; nothing claimed about P0212's ρr or other rules.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: (from step 1) The Inv/Rel tests take one round from s0A, where HentV is vacuous. No test chains two rounds with a copy entering, where HentV is used non-vacuously. I checked in a scratch file that this composes (two rounds on Fin 1, copy 0 entering at learner time 1, pmargT_eq applies). Adding such a test is recommended.
Author (round 1): [fixed] Same as B1: two chained rounds with a copy entering at learner time 1 are now tested (two_rounds ∅ {0}), and pmargT_eq applies at learner time 1 (pmargT_eq_round2).
Author (round 2): [fixed] Same as B1 (resolved).
Reviewer A (round 1): resolved — Same revision as B1.
Reviewer B (round 1): resolved — Same as B1.
Reviewer C (round 1): resolved — Same as B1.
Reviewer A (round 2): resolved — Same as B1.
Reviewer B (round 2): resolved — Same as B1.
Reviewer C (round 2): resolved — Same as B1.

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0230/Tests.lean
Problem: Test coverage only: every instance starts from s0A/t0 and runs at most one exploitation round, so lwOf's carried branch (an expert present at the previous learner time with no level-ℓ restart) and a nonzero grid increment incT are never exercised. A two-round instance (e.g. Fin 1, L = 1, with the second round at learner time 1, where level 0 restarts but level 1 does not) composing rel_upd twice would show the hypotheses stay satisfiable along a run and that the carried data are used. Not a defect of the statements.
Author (round 1): [fixed] Added a two-round instance on Fin 1, L = 1, composing rel_upd and inv_upd twice (two_rounds). The instance with copy 0 active in both rounds (two_rounds {0} {0}) uses lwOf's carried branch at the second round. The instance ∅ then {0} covers a copy entering at learner time 1.
Author (round 2): [fixed] Unchanged from round 1 (resolved): two_rounds {0} {0} uses lwOf's carried branch, and ∅ then {0} a fresh entry.
Reviewer A (round 1): resolved — two_rounds composes inv_upd and rel_upd twice; the {0},{0} instance uses lwOf's carried branch at the second round.
Reviewer B (round 1): resolved — two_rounds with V = V' = {0} uses lwOf's carried branch at the second round, and with ∅ then {0} a fresh entry.
Reviewer C (round 1): resolved — two_rounds composes rel_upd and inv_upd twice on Fin 1, L = 1; with V = V' = {0} the second round reads lwOf's carried branch, and with ∅ then {0} a fresh entry. The hypotheses are shown satisfiable along a two-round run.
Reviewer A (round 2): resolved — two_rounds {0} {0} uses lwOf's carried branch at the second round; ∅ then {0} a fresh entry.
Reviewer B (round 2): resolved — two_rounds {0} {0} uses lwOf's carried branch, and ∅ then {0} a fresh entry.
Reviewer C (round 2): resolved — two_rounds composes inv_upd and rel_upd twice; with V = V' = {0} the second round uses lwOf's carried branch.

### Issue C2 (reviewer C, severity minor)
Location: PR.md Limitations, last bullet / Pool.P0230.Tests.not_inv_pos
Problem: 'With any other rule (for example P0212's draw-blind ρr) the invariant Inv.self fails (see the negative control)' is not what the Lean shows. not_inv_pos exhibits one state with a positive recorded perturbation (ρ 0 = 1) that violates Inv; nothing is proved about P0212's ρr or about every other rule (a rule could coincide with selfRho on some runs). Rephrase as 'the twin is proved only for P0225's ρ⋆; other rules are not covered (the negative control shows a state with a positive perturbation violates Inv)'.
Author (round 1): [concede] Rephrased PR.md's last limitation as suggested: the twin is proved only for P0225's ρ⋆, other rules are not covered, and not_inv_pos shows only that a state with a positive perturbation violates Inv.
Author (round 2): [concede] Unchanged from round 1 (resolved).
Reviewer A (round 1): resolved — Rephrased as suggested.
Reviewer B (round 1): resolved — Same rewording as A2/B2.
Reviewer C (round 1): resolved — Rephrased as I suggested (proved only for ρ⋆; other rules not covered; not_inv_pos only shows a positive perturbation violates Inv).
Reviewer A (round 2): resolved — Rephrased as suggested; matches not_inv_pos.
Reviewer B (round 2): resolved — Same rewording as A2/B2.
Reviewer C (round 2): resolved — Rephrased as I suggested.

### Issue C3 (reviewer C, severity minor)
Location: Pool/P0230/Tests.lean (carried over from step 1)
Problem: Test coverage only: no instance runs two or more exploitation rounds, so lwOf's carried branch and a nonzero incT are never exercised. A two-round instance composing rel_upd twice would close this.
Author (round 1): [fixed] Same as C1: two_rounds composes rel_upd (and inv_upd) twice, with instances for a carried copy and an entering copy.
Author (round 2): [fixed] Same as C1 (resolved).
Reviewer A (round 1): resolved — Same revision as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.
Reviewer A (round 2): resolved — Same as C1.
Reviewer B (round 2): resolved — Same as C1.
Reviewer C (round 2): resolved — Same as C1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves what the revised description says. Under the stated run-level hypotheses (HentV, learner time < 2^L, G ≥ 1), the integer twin's marginal, draw and integer IX losses equal those of P0225's self-rounding ALG (pmargT_eq, drawOf_pmargT, ixA_eq_bT), and one exploitation round preserves Inv and Rel (inv_upd, rel_upd), from valid initial states (inv_s0A, rel_s0A). The tests now chain two rounds, including a carried copy and a copy entering at learner time 1. The limitations (unbounded state, no finite encoding, no process, only ρ⋆ covered, HentV trivial at k = 1) are stated. No defect remains.
- Reviewer B: accept — The Lean proves that the abstract integer twin (learner time, grid index kL, per expert/level integer pairs) reproduces P0225's ρ⋆ ALG: the marginal (pmargT_eq), the draw (drawOf_pmargT) and the IX data scaled by G (ixA_eq_bT). One exploitation round preserves Inv and Rel (inv_upd, rel_upd) under the stated hypotheses HentV, σ.k < 2^L and 0 < G, which are satisfiable along a two-round run (two_rounds, pmargT_eq_round2). All issues were minor (test coverage and wording) and are fixed in the current revision.
- Reviewer C: accept — The Lean proves exactly what the title and description state: under Inv, Rel, HentV, σ.k < 2^L and 0 < G, the integer twin's marginal, draw and integer IX losses coincide with P0225's self-rounding ALG, and one exploitation round preserves the correspondence; the invariants are reachable (inv_s0A, rel_s0A, inv_upd, rel_upd, two_rounds). All issues were coverage or wording points and are fixed; no defect was found.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands