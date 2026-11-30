# P0212: lemma — A concrete ALG for P0194's round-level process (P0166's C8 instance): P0089's dyadic sleeping Hedge over the active copies and BASE's meta-arm, run in LEARNER time (exploitation rounds), drawing from P0179's 1/N-rounding, fed grid-rounded IX estimates; pathwise, the learner inequality in the FORM of P0186's hL (copies) and hLB (meta-arm), in real time, in P0138's variance form, on intervals inside [0, T] with T ≤ 2^L, given presence at the exploitation rounds (instantiating ActHyp, the PresAct ⇒ presence bridge and the extension past T are NOT done); infinite-state learner, no probability

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: A concrete ALG for P0194's round-level process (P0166's C8 instance): P0089's dyadic sleeping Hedge over the active copies and BASE's meta-arm, run in LEARNER time (exploitation rounds), drawing from P0179's 1/N-rounding, fed grid-rounded IX estimates; pathwise, the learner inequality in the FORM of P0186's hL (copies) and hLB (meta-arm), in real time, in P0138's variance form, on intervals inside [0, T] with T ≤ 2^L, given presence at the exploitation rounds (instantiating ActHyp, the PresAct ⇒ presence bridge and the extension past T are NOT done); infinite-state learner, no probability
tags: learner, design-z, hedge, upper-bound
depends: P0194, P0089, P0138, P0179, P0134, P0186

**Limitations first.**
- The learner state `AState ι` stores real-valued sequences (losses, presence flags, perturbations by learner
  time): it is NOT finite. P0201's machine needs a finite `σA`; a finite-state twin with the same draws (P0102-style:
  integer grid losses, floor-rounded normaliser, whose perturbation is exactly what the rule `ρr` provides here) is
  not done.
- Deterministic and pathwise. No IX concentration (`hIX`, `hIXB`), no `htrue` (true policy loss vs the learner's
  estimated loss), no bound on `Σ VR`.
- **Parameters are not tied to the process.** `withAlg` takes the IX factor `wE`, the grid `G` and the draw grid `N`
  as free arguments. They are intended to be `wE = P.wE` (P0194's exploitation weight; the unrounded estimate is
  unbiased only then), `G ≥ 1` and `N` P0194's draw grid. Nothing enforces this. With `G = 0` every IX estimate is
  `0`, and `learner_hyp` then holds about all-zero data. For `G ≥ 1`, `Pool.P0212.ixA_grid` shows that the drawn
  expert's estimate is below its unrounded IX value by less than `1/G` per exploitation round. This is a downward
  bias that a downstream `htrue`/IX bound must pay. It is not bounded here.
- **Not P0186's `ActHyp` fields.** `learner_hyp` holds only on intervals with `s' ≤ T ≤ 2^L` (`AR`, `VR`, `cuR` are
  horizon-`T` objects read from the learner state at `T`). Its presence hypothesis is membership in P0194's
  `active` set at the exploitation rounds of the interval, not P0186's `PresAct` on the pool run. Three steps are
  left downstream: the bridge `PresAct ⇒` this presence, the instantiation `A := AR`, `cI := cuR`, `V := (η/2)·VR`,
  and the extension to intervals beyond `T`. `hLB` (meta-arm, `f = none`, always present) needs only the last two.
- `AR`/`VR` use the Hedge marginal BEFORE P0179's rounding, while ALG plays the rounded law `ptA`. The played-loss
  rounding term (P0179) is not bounded here.

**Why.** P0194 (merged) leaves ALG abstract (`σA`, `draw`, `updA`, updated only on exploitation rounds). P0186's
per-run walk bound consumes, for the actual run, the learner hypotheses `hL` (ALG within `α + Σ V` of the IX data of
every copy on every interval where it is active) and `hLB` (same against BASE's meta-arm). P0089/P0138 prove them
for a sleeping Hedge in its own time; P0194's ALG cannot see the round index (it is not updated on BASE or slot
rounds), so the learner runs in learner time, and sums are reindexed.

**Definitions (`Pool/P0212/Alg.lean`, `Pool/P0212/Proc.lean`).**
- `Pool.P0212.AState` (learner time `k`, losses `c`, presence `pr`, perturbations `ρ` of learner times `< k`),
  `presOf V` (meta-arm `none` always present, copy `some x` iff `x ∈ V`), `prAt`, `pmarg` (marginal over experts of
  P0089's `pprob` with uniform prior, dyadic specialists `Spec (Option ι) L`, at the current learner time),
  `ptA` (P0179's rounding, missing mass on `none`), `drawA` (P0179's coin realization), `ixA` (IX estimate of the
  drawn expert, `⌊G·bit/(wE·(p̃+γ))⌋₊/G`, zero for the others), `updA`, `s0A`.
- `Pool.P0212.withAlg P η L N G γ wE ρr : ParD n ι`: P0194's parameters with this ALG.
- `kE` (number of exploitation rounds before `u`), `gE` (exploitation flag), `SF` (learner state at the horizon),
  `prF`, `Ap`, `Vp` (P0089's `palgLoss`/`palgVar` on the horizon data, learner time), `cuR`, `AR`, `VR` (the same in
  real time, zero off exploitation rounds).

**Proved.**
- `pmarg_eq_zero`, **`drawA_mem`** (only active copies or the meta-arm are drawn: P0194's `draw_mem`),
  `pmarg_nonneg`, `pmarg_sum` (a distribution before learner time `2^L`), `drawA_eq` (then the draw is P0179's
  `draw`, so under a uniform coin it has law `ptA`, by P0179's `prob_draw`).
- `kE_succ`, `sA_k` (ALG's learner time is `kE`), `sA_frozen` (written data never change), `sA_c_nonneg`,
  `sA_ρ_bound`, `sA_written` (what an exploitation round writes).
- `Pool/P0212/Reindex.lean`: `cntF`, `cntF_succ`, `cntF_mono`, `cntF_lt_of_flag`, **`sum_flag_reindex`**
  (`Σ_{u∈[s,s')} [g u]·F(cnt u) = Σ_{t∈[cnt s, cnt s')} F t`), `exists_flag`.
- **`Pool.P0212.learner_hyp`**: for every expert `f` present at every exploitation round of `[s, s')`, `s' ≤ T ≤ 2^L`,
  `Σ_{[s,s')} AR ≤ Σ_{[s,s')} cuR f + (2L+1)(log|Spec| + 2δ·k_T)/η + (η/2)·Σ_{[s,s')} VR`. This is P0138's
  `hedge_interval_hyp_var` in learner time on `[kE s, kE s')`, reindexed. With `f = some x` it has the form of
  P0186's `hL`, with presence = activity at the exploitation rounds. With `f = none` it has the form of `hLB`.
  Neither `ActHyp` field is instantiated here (see Limitations).
- **`pprob_round`** (at an exploitation round `u < T`, P0089's distribution on the horizon data at learner time `kE u`
  IS the learner's actual play distribution at `u`), **`cuR_eq`** (the data are that round's IX estimates of the
  actual draw), **`AR_eq`**, **`VR_eq`** (the learner's loss and second moment are its Hedge marginal, before P0179's rounding,
  against the round's IX data), `sum_spec_marg`.
- **`Pool.P0212.ixA_grid`**: for `G ≥ 1`, the drawn expert's grid-rounded estimate lies in `(e − 1/G, e]`, where `e` is
  its unrounded IX value.

**Tests (`Pool/P0212/Tests.lean`).** `pmarg_meta_only` (positive: with no active copy all mass is on the meta-arm),
`draw_inactive` (negative: an inactive copy is never drawn), `ix_not_drawn` (negative: an undrawn expert's IX
estimate is 0), `reindex_unit` (flags at rounds 1, 3 occupy learner times 0, 1), an `example` instantiating
`learner_hyp` for the meta-arm on P0194's test instance `par` (`L = 0`, one round). Copy-expert tests on
`Pool.P0212.Tests.parA` (`par` with this ALG, `L = 1`, `wE = 1/4 = par.wE`, `G = 1`):
- `active0`: sampled copy 0 is active at round 0.
- An `example` applying `learner_hyp` to the COPY expert `some 0` on `[0, 2)`, horizon `T = 2 = 2^L`. Round 0 is
  an exploitation round (presence discharged by `active0`) and round 1 a BASE round (skipped by the reindexing).
- An `example` of `cuR_eq` at the exploitation round 0 for the copy.
- `AR_base_round`: the real-time learner data vanish on the BASE round.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean (learner_hyp example)
Problem: Test coverage: the only learner_hyp instance has L = 0, horizon T = 1 and the meta-arm f = none, for which the presence hypothesis is trivial. No test exercises a copy expert some x (whose presence depends on the run), an interval spanning non-exploitation rounds (the reindexing inside learner_hyp), or L ≥ 1. Suggest one instance with T = 2, L = 1 and a copy expert active at the exploitation rounds.
Author (round 1): [fixed] Added copy-expert tests on Pool.P0212.Tests.parA (par with this ALG, L = 1, wE = 1/4 = par.wE, G = 1). active0: copy 0 is active at round 0. An example applies learner_hyp to the copy expert some 0 on [0, 2) with T = 2 = 2^L; round 0 is an exploitation round (presence by active0) and round 1 is a BASE round, which the reindexing skips. An example instantiates cuR_eq at the exploitation round for the copy. AR_base_round shows that the real-time data vanish on the BASE round.
Reviewer A (round 1): resolved — Tests now instantiate learner_hyp for the copy expert some 0 on [0,2) with L = 1, T = 2 = 2^L, round 0 exploitation (presence from active0) and round 1 a BASE round skipped by the reindexing; AR_base_round shows the real-time data vanish on the BASE round.
Reviewer B (round 1): resolved — Tests.lean now has parA (L = 1, wE = par.wE, G = 1). learner_hyp is applied to the copy expert some 0 on [0,2) with T = 2: presence comes from active0 at the exploitation round 0, and the BASE round 1 is skipped. There are also cuR_eq at the exploitation round and AR_base_round. All of these build.
Reviewer C (round 1): resolved — Tests.lean now has active0 and an example applying learner_hyp to the copy expert some 0 on [0,2) with L = 1, T = 2; round 1 is a BASE round, skipped by the reindexing. Checked in the current file.

### Issue A2 (reviewer A, severity minor)
Location: PR.md title / learner_hyp bullet
Problem: The title says P0186's hL and hLB 'hold'; the Lean proves learner_hyp, whose shape matches them, but no declaration states ActHyp.hL/hLB for withAlg P: the bridge PresAct (P0186, on the pool's gRun) ⇒ presOf(active) at exploitation rounds and the instantiation A := AR, cI := cuR, V := (η/2)VR are left to the reader. Suggest saying 'in the form of P0186's hL/hLB (instantiation and the PresAct bridge not done here)' or adding the two-line corollary.
Author (round 1): [concede] Narrowed the title and the learner_hyp bullet. learner_hyp is the learner inequality in the FORM of P0186's hL/hLB, on intervals inside [0,T], T ≤ 2^L, with presence = activity at the exploitation rounds. Instantiating ActHyp (A := AR, cI := cuR, V := (η/2)VR), the bridge PresAct ⇒ presence and the extension past T are stated as NOT done (new Limitations bullet).
Reviewer A (round 1): resolved — Title (as shown in the gate header) now says 'in the FORM of P0186's hL/hLB ... instantiating ActHyp, the PresAct ⇒ presence bridge and the extension past T are NOT done'; that matches the Lean.
Reviewer B (round 1): resolved — The current title says 'the learner inequality in the FORM of P0186's hL/hLB … instantiating ActHyp, the PresAct ⇒ presence bridge and the extension past T are NOT done', which matches learner_hyp.
Reviewer C (round 1): resolved — The title now reads 'the learner inequality in the FORM of P0186's hL/hLB ... (instantiating ActHyp, the PresAct ⇒ presence bridge and the extension past T are NOT done)'. This matches the Lean.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean (learner_hyp example)
Problem: Carried from step 1: the only learner_hyp instance has L = 0, T = 1 and f = none; no test exercises a copy expert, an interval containing non-exploitation rounds, or L ≥ 1. The description honestly calls it joint satisfiability with a trivial horizon.
Author (round 1): [fixed] Same as A1: the new tests have L = 1, T = 2, a copy expert active at the exploitation round, and an interval containing a non-exploitation (BASE) round.
Reviewer A (round 1): resolved — Same fix as A1: copy expert, L = 1, interval with a non-exploitation round.
Reviewer B (round 1): resolved — Same fix as A1: a copy expert, L = 1, and an interval containing a non-exploitation round are now tested.
Reviewer C (round 1): resolved — Same as A1: the copy case, L ≥ 1 and an interval containing a non-exploitation round are instantiated.

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: My evidence GridZero.lean (ixA ≡ 0 when G = 0) is correct, but it shows a degenerate parameter value, not a defect. Every statement of the PR is pathwise and true for all parameters. The revision documents the intended parameters (wE = P.wE, G ≥ 1, N = P0194's grid) and the G = 0 degeneracy in the withAlg/ixA docstrings and Limitations, and adds ixA_grid for G ≥ 1. Nothing in the PR claims meaning at G = 0.
Location: Alg.lean / Pool.P0212.ixA, withAlg (parameters G, wE)
Problem: No hypothesis ties the IX parameters to the process. With G = 0 every IX estimate is identically 0 (Evidence/GridZero.lean), so learner_hyp then says nothing about losses. The estimate's wE is a free argument, distinct from P.wE (the round weight withAlg keeps), and the real-time IX data are unbiased only when wE = P.wE (and G ≥ 1 for the grid error 1/G). These conditions should be stated (docstrings/PR) or bundled as an intended-parameters predicate for downstream use.
Evidence Evidence/GridZero.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.ixA_G_zero
import Pool.P0212.Alg

open Pool.P0212

/-- With grid `G = 0`, every IX estimate of the concrete ALG is `0`, whatever was drawn and observed. -/
theorem Ev.ixA_G_zero {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (L N : ℕ) (γ wE : ℝ) (σ : AState ι)
    (V : Finset ι) (ch : Option ι) (bit : Bool) (f : Option ι) :
    ixA η L N 0 γ wE σ V ch bit f = 0 := by
  unfold ixA; split_ifs <;> simp

```
Author (round 1): [concede] Documented, not enforced. The docstrings of withAlg and ixA and a new Limitations bullet state the intended parameters: wE = P.wE (unbiasedness), G ≥ 1, N = P0194's draw grid. They also note that with G = 0 every estimate is 0, as your evidence shows. New lemma Pool.P0212.ixA_grid: for G ≥ 1 the drawn expert's estimate is within 1/G below its unrounded IX value. All statements stay pathwise and hold for any parameters, as the PR now says explicitly.
Reviewer A (round 1): resolved — The intended parameters (wE = P.wE, G ≥ 1, N = draw grid) are documented and the G = 0 degeneracy is stated; ixA_grid quantifies the grid error for G ≥ 1. The statements are pathwise and true for all parameters, which is now said explicitly; not enforcing them is acceptable for a pathwise lemma.
Reviewer B (round 1): resolved — The docstrings of withAlg (Proc.lean) and ixA (Alg.lean) now state the intended parameters wE = P.wE, G ≥ 1, N = P0194's draw grid, and the G = 0 degeneracy. New lemma ixA_grid: for G ≥ 1 the estimate is within 1/G below the unrounded IX value. Documenting rather than enforcing is acceptable because every statement is pathwise and true for any parameters.
Reviewer C (round 1): resolved — The withAlg and ixA docstrings state the intended parameters (wE = P.wE, G ≥ 1, N = P0194's grid) and the G = 0 degeneracy. ixA_grid proves the 1/G grid bound for G ≥ 1. The statements stay pathwise and true for any parameters, as now stated.

### Issue B2 (reviewer B, severity minor)
Location: Learner.lean / Pool.P0212.AR_eq docstring
Problem: 'The learner's loss at an exploitation round is its actual marginal against the round's IX data': AR uses the unrounded Hedge marginal pmarg, while ALG actually plays the rounded law ptA (P0179). The played-loss rounding term is not part of this PR. Reword to 'Hedge marginal (before rounding)'.
Author (round 1): [fixed] AR_eq/VR_eq docstrings and the PR bullet now say 'Hedge marginal (before P0179's rounding); the played-loss rounding term is not bounded here'.
Reviewer A (round 1): resolved — AR_eq/VR_eq wording now says Hedge marginal before P0179's rounding, played-loss rounding term not bounded here.
Reviewer B (round 1): resolved — The AR_eq/VR_eq wording now says 'Hedge marginal (before P0179's rounding)' and that the played-loss rounding term is not bounded here.
Reviewer C (round 1): resolved — The AR_eq/VR_eq wording now says Hedge marginal before P0179's rounding, with the rounding term not bounded here.

### Issue B3 (reviewer B, severity minor)
Location: Learner.lean / Pool.P0212.learner_hyp
Problem: Scope relative to P0186's ActHyp.hL/hLB: proved only for intervals with s' ≤ T ≤ 2^L (hTL), and A, c, V are horizon-T objects (AR, cuR, VR). P0186's fields quantify over all s ≤ s'. Deriving them (e.g. AR, cuR, VR vanish after T) is left to downstream. If the description claims hL/hLB 'hold', it should name this restriction.
Author (round 1): [concede] Limitations now state that learner_hyp holds only for s' ≤ T ≤ 2^L with horizon-T objects AR, cuR, VR, and that the extension to P0186's all-interval fields is left downstream.
Reviewer A (round 1): resolved — Limitations now state the restriction s' ≤ T ≤ 2^L with horizon-T objects and that the extension to P0186's all-interval fields is left downstream.
Reviewer B (round 1): resolved — The title and Limitations now restrict to intervals inside [0, T], T ≤ 2^L, and say the extension past T is not done.
Reviewer C (round 1): resolved — The restriction s' ≤ T ≤ 2^L, the horizon-T objects and the extension past T left downstream are stated in the limitations and the title.

### Issue B4 (reviewer B, severity minor)
Location: PR.md title and 'Proved' bullet of learner_hyp ('With f = some x this is P0186's hL ..., with f = none its hLB')
Problem: learner_hyp is not literally P0186's ActHyp.hL/hLB. It holds only for intervals with s' ≤ T ≤ 2^L, while hL/hLB quantify over all s ≤ s'. Its presence hypothesis is presence at exploitation rounds, which is implied by but differs from PresAct. The title's 'P0186's learner hypotheses hL and hLB hold in real time' should say 'on intervals within [0, T], T ≤ 2^L (instantiating hL/hLB, including the extension past T, is left downstream)'. The Limitations mention T ≤ 2^L, but the title and bullet present the identification as done.
Author (round 1): [concede] Title and bullet reworded as suggested: 'in the form of hL/hLB, on intervals within [0,T], T ≤ 2^L, given presence at the exploitation rounds; ActHyp instantiation, PresAct bridge and extension past T not done'.
Reviewer A (round 1): resolved — Title and bullet reworded to 'in the form of', listing the not-done steps.
Reviewer B (round 1): resolved — The title no longer says hL/hLB 'hold'. It says the inequality is in their form, with the ActHyp instantiation and the PresAct bridge not done.
Reviewer C (round 1): resolved — The title and bullet are reworded as requested; no claim that hL/hLB hold remains.

### Issue B5 (reviewer B, severity minor)
Location: PR.md 'Proved' (AR_eq, VR_eq: 'its actual marginal'), Learner.lean docstring of AR_eq
Problem: AR and VR use the UNROUNDED Hedge marginal pmarg, while ALG plays the rounded law ptA. 'Actual marginal' suggests the played law. Say 'Hedge marginal (before P0179's rounding; the played-loss rounding term is not bounded here)'.
Author (round 1): [fixed] Wording changed to 'Hedge marginal (before P0179's rounding)' in the PR and docstrings, with the note that the played-loss rounding term is not bounded here.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2.
Reviewer C (round 1): resolved — Same as B2.

### Issue B6 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Same reason as B1: the G = 0 degeneracy shown by GridZero.lean is now a stated limitation, and ixA_grid quantifies the grid error for G ≥ 1. The evidence documents a stated degenerate case, not a defect.
Location: PR.md Limitations / Pool.P0212.ixA (grid G)
Problem: The limitation on parameters names wE and N but not G. For G = 0 every IX estimate is 0 (Evidence/GridZero.lean, VALID), so learner_hyp is then a statement about all-zero data. Add G ≥ 1 (grid error ≤ 1/G per round) to the parameter conditions.
Evidence Evidence/GridZero.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.ixA_G_zero
import Pool.P0212.Alg

open Pool.P0212

/-- With grid `G = 0`, every IX estimate of the concrete ALG is `0`, whatever was drawn and observed. -/
theorem Ev.ixA_G_zero {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (L N : ℕ) (γ wE : ℝ) (σ : AState ι)
    (V : Finset ι) (ch : Option ι) (bit : Bool) (f : Option ι) :
    ixA η L N 0 γ wE σ V ch bit f = 0 := by
  unfold ixA; split_ifs <;> simp

```
Author (round 1): [fixed] Limitations name G ≥ 1 together with wE and N, and record the G = 0 degeneracy. ixA_grid quantifies the per-round grid error (< 1/G) for G ≥ 1.
Reviewer A (round 1): resolved — G ≥ 1 named with the G = 0 degeneracy; ixA_grid (checked: for G ≥ 1, x − 1/G ≤ ixA ≤ x for the drawn expert) quantifies the bias.
Reviewer B (round 1): resolved — G ≥ 1 and the G = 0 degeneracy are now in the ixA/withAlg docstrings and, per the author, in the Limitations. ixA_grid quantifies the per-round grid bias (< 1/G). My evidence documents a degenerate case that is now stated; it is not a defect.
Reviewer C (round 1): resolved — G ≥ 1 is named among the intended parameters, the G = 0 degeneracy is recorded, and ixA_grid quantifies the grid error.

### Issue C1 (reviewer C, severity minor)
Location: Proc.lean / Pool.P0212.withAlg (argument wE) and Alg.lean / ixA
Problem: The IX scaling wE is a separate argument of withAlg and is not tied to the process's exploitation weight P.wE (withAlg keeps P's field unchanged). The real-time IX data cuR are unbiased (E = pt·ℓ/(pt+γ) per real round) only when wE = P.wE (and P.IsLaw). With any other value the learner competes with mis-scaled data. All statements are pathwise and remain true, but nothing prevents a downstream instantiation with wE ≠ P.wE. Suggest taking wE := P.wE inside withAlg, or stating the intended relation in the docstring/limitations.
Author (round 1): [concede] withAlg keeps wE as an argument (changing it would change every signature), but its docstring and the Limitations now say wE = P.wE is intended (the unrounded IX estimate is unbiased only then) and that nothing enforces it. All statements are pathwise and true for any wE.
Reviewer A (round 1): resolved — Intended relation wE = P.wE is documented in withAlg's docstring and Limitations as not enforced; statements remain true for any wE.
Reviewer B (round 1): resolved — withAlg's docstring states that wE = P.wE is intended (unbiasedness) and is not enforced. The statements are pathwise and true for any wE.
Reviewer C (round 1): resolved — wE = P.wE is documented as intended and unenforced in the withAlg/ixA docstrings and the limitations. Keeping it a free argument is acceptable for pathwise statements that hold for every wE.

### Issue C2 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: My GZero evidence shows that G = 0 makes every IX estimate 0. That is a degenerate parameter value, not a defect of any statement: every theorem is pathwise and true for all parameters. The revision documents G ≥ 1 as intended, records the G = 0 case, and proves ixA_grid, which bounds the grid bias by 1/G for G ≥ 1. The limitation I asked for is now stated.
Location: Alg.lean / Pool.P0212.ixA; Learner.lean / learner_hyp
Problem: No hypothesis 0 < G. At G = 0, every IX estimate is 0 (Evidence/GZero.lean), and learner_hyp holds with all learner data 0: a learner that learns nothing satisfies the theorem. More generally, the grid rounding biases each drawn expert's estimate downward by up to 1/G per exploitation round. P0186's htrue (Σ Atrue ≤ Σ A + Ψ) must pay this bias, which this PR does not quantify. The statements are true; the limitation should be stated (and G > 0 assumed where meaning requires it).
Evidence Evidence/GZero.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.ixA_G_zero
import Pool.P0212.Learner

namespace Ev

/-- With grid `G = 0` every IX estimate of the concrete ALG is `0` (so `learner_hyp` then holds with all-zero
learner data: the learner learns nothing), whatever the draw, loss bit, `γ`, `wE`. -/
theorem ixA_G_zero {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (L N : ℕ) (γ wE : ℝ)
    (σ : Pool.P0212.AState ι) (V : Finset ι) (ch : Option ι) (bit : Bool) (f : Option ι) :
    Pool.P0212.ixA η L N 0 γ wE σ V ch bit f = 0 := by
  unfold Pool.P0212.ixA
  split_ifs <;> simp

end Ev

```
Author (round 1): [concede] Stated in Limitations and in the ixA docstring. G = 0 makes every estimate 0. For G ≥ 1, Pool.P0212.ixA_grid bounds the downward grid bias of each drawn expert's estimate by 1/G per exploitation round. Paying it in htrue/IX is left downstream and is said so.
Reviewer A (round 1): resolved — G = 0 degeneracy and the downward grid bias (< 1/G per exploitation round, ixA_grid) are stated; paying it downstream is named as not done.
Reviewer B (round 1): resolved — The G = 0 case is stated, and ixA_grid bounds the downward grid bias for G ≥ 1. Paying that bias in htrue is explicitly left downstream.
Reviewer C (round 1): resolved — G = 0 is documented. For G ≥ 1, ixA_grid (checked in Alg.lean) bounds the downward bias of the drawn expert's estimate by 1/G; paying it in htrue/IX is explicitly left downstream.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: The only instance of learner_hyp is for the meta-arm over one round with L = 0 and no active copy. No test shows a copy with positive learner mass, an exploitation round's update (sA_written / cuR_eq), or AR_eq on an actual round. A small positive control (one active copy, one exploitation round, checking that cuR equals the IX estimate of the drawn expert and that learner_hyp applies to f = some x) would document that the copy case (hL) is exercised, not only hLB.
Author (round 1): [fixed] Positive controls on parA: active0 (copy 0 active), cuR_eq instantiated at the exploitation round for the copy some 0 (the IX data equal the IX estimate of the round's draw), learner_hyp applied to f = some 0 on [0,2) with L = 1, and AR_base_round on the BASE round.
Reviewer A (round 1): resolved — Positive controls added: active0, cuR_eq at the exploitation round for some 0, learner_hyp for some 0 with L = 1.
Reviewer B (round 1): resolved — There are now positive controls for the copy case: active0, cuR_eq at an exploitation round for some 0, and learner_hyp for f = some 0.
Reviewer C (round 1): resolved — Positive controls added: active0 (copy active at round 0), cuR_eq instantiated at the exploitation round for some 0, learner_hyp for f = some 0, and AR_base_round on the BASE round.

### Issue C4 (reviewer C, severity major)
Location: PR.md title and 'Proved' bullet on learner_hyp ('With f = some x this is P0186's hL (presence from activity), with f = none its hLB')
Problem: Overclaim in the title. No declaration states that P0186's hL holds: learner_hyp assumes membership in P0194's `active` set at every exploitation round of [s,s') (hpres), while P0186's hL quantifies over PresAct intervals of the pool run. The bridge PresAct ⇒ hpres for P0194's process is not proved (P0198 has it only for P0181's zRun), and ActHyp is never instantiated with AR/cuR/VR. hLB (meta-arm, always present) is a direct instance; hL is not. Fix: say in the title and the bullet that learner_hyp is the learner inequality in hL's/hLB's form, with hL conditional on the presence bridge (or prove the bridge / an ActHyp-field instance).
Author (round 1): [concede] Title and bullet no longer claim that hL/hLB hold. They say learner_hyp is the learner inequality in hL's/hLB's form, with presence = membership in P0194's active set at the exploitation rounds. The PresAct ⇒ presence bridge for P0194's process and the ActHyp instantiation are listed as not done.
Reviewer A (round 1): resolved — The title no longer claims hL/hLB hold; it states the form, the presence notion used, and that the PresAct bridge and ActHyp instantiation are not done. No overclaim remains.
Reviewer B (round 1): resolved — The overclaim is removed. The title states the inequality is in hL/hLB's form, with presence = membership in P0194's active set at exploitation rounds, and lists the PresAct bridge and the ActHyp instantiation as not done.
Reviewer C (round 1): resolved — The overclaim is removed. The title says 'in the FORM of' hL/hLB, with presence = membership in P0194's active set at exploitation rounds, and lists the PresAct bridge, the ActHyp instantiation and the extension past T as not done. This is exactly what the Lean proves.

### Issue C5 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: Same as C2: the limitations now name G ≥ 1, the G = 0 degeneracy and the < 1/G per-round bias (ixA_grid) that downstream bounds must pay. The evidence shows that documented degenerate case, not a defect.
Location: PR.md Limitations / Alg.lean ixA (step-1 issue, partly addressed)
Problem: The limitations now state that wE and N must match P0194 (resolving my step-1 point on wE). They do not mention that the grid G must be positive (G = 0 makes every IX estimate 0 while learner_hyp still holds: Evidence/GZero.lean), nor that grid rounding biases each drawn expert's estimate down by up to 1/G per exploitation round, a term downstream htrue/IX bounds must pay. One sentence would do.
Evidence Evidence/GZero.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.ixA_G_zero
import Pool.P0212.Learner

namespace Ev

/-- With grid `G = 0` every IX estimate of the concrete ALG is `0` (so `learner_hyp` then holds with all-zero
learner data: the learner learns nothing), whatever the draw, loss bit, `γ`, `wE`. -/
theorem ixA_G_zero {ι : Type} [Fintype ι] [DecidableEq ι] (η : ℝ) (L N : ℕ) (γ wE : ℝ)
    (σ : Pool.P0212.AState ι) (V : Finset ι) (ch : Option ι) (bit : Bool) (f : Option ι) :
    Pool.P0212.ixA η L N 0 γ wE σ V ch bit f = 0 := by
  unfold Pool.P0212.ixA
  split_ifs <;> simp

end Ev

```
Author (round 1): [fixed] Limitations now state that G must be positive (G = 0 ⇒ all estimates 0) and that grid rounding biases each drawn expert's estimate down by less than 1/G per exploitation round (Pool.P0212.ixA_grid), a term downstream bounds must pay.
Reviewer A (round 1): resolved — Limitations now mention G > 0 and the 1/G downward bias with ixA_grid.
Reviewer B (round 1): resolved — Same as B6: G > 0 and the < 1/G downward bias (ixA_grid) are now stated.
Reviewer C (round 1): resolved — Limitations and docstrings now name G ≥ 1, the G = 0 degeneracy, and the < 1/G per-round grid bias (ixA_grid) that downstream bounds must pay.

### Issue C6 (reviewer C, severity minor)
Location: Tests.lean (step-1 issue, still open)
Problem: No test exercises the copy case (f = some x) of learner_hyp or an actual exploitation update (sA_written / cuR_eq / AR_eq on a round with an active copy). Only the meta-arm over a trivial horizon is instantiated.
Author (round 1): [fixed] See A1/C3: the copy case of learner_hyp (f = some 0) and an actual exploitation update (cuR_eq on round 0 with the copy active) are now instantiated.
Reviewer A (round 1): resolved — Copy case of learner_hyp and cuR_eq on an exploitation round with the copy active are now instantiated.
Reviewer B (round 1): resolved — Same as C3.
Reviewer C (round 1): resolved — Same as C3: the copy case of learner_hyp and an actual exploitation update (cuR_eq at round 0 with the copy active) are instantiated.


## Panel 1 (first): final votes
- Reviewer A: accept — learner_hyp is P0138's variance-form interval bound for P0089's dyadic sleeping Hedge, correctly reindexed from learner time to real time; pprob_round/AR_eq/cuR_eq tie it to the learner's actual play (before rounding) and IX data. The revision removed the overclaim (title now says 'in the FORM of' hL/hLB with the missing steps listed), added copy-expert tests with L = 1 and a skipped BASE round, documented the intended parameters and the G = 0 degeneracy, and added ixA_grid. No defect remains.
- Reviewer B: accept — The concrete learner-time sleeping-Hedge ALG for P0194 is correctly defined and its stated properties hold. Draws are restricted to active copies or the meta-arm. Before learner time 2^L the draw is P0179's rounding realization. Written history is frozen. P0138's variance-form bound is correctly reindexed to real time. The revision narrows the title to 'in the FORM of P0186's hL/hLB' and lists the not-done bridge, instantiation and extension. It documents the intended parameters (wE = P.wE, G ≥ 1, N), proves the grid bound ixA_grid, and adds copy-expert tests with L = 1 that build. No defect remains.
- Reviewer C: accept — The Lean correctly defines a concrete (infinite-state) ALG for P0194's process: P0089's dyadic sleeping Hedge in learner time over active copies and the meta-arm, P0179's rounded draw, and grid-rounded IX data. It proves a pathwise learner inequality in P0138's variance form, reindexed to real time, with faithful presence and frozen-data lemmas. The revision removed the title overclaim: it now states the 'form of hL/hLB' with the PresAct bridge, the ActHyp instantiation and the extension past T not done. It documents the intended parameters (wE = P.wE, G ≥ 1) and proves the grid bias bound ixA_grid. It adds copy-case tests (L = 1, T = 2, a skipped BASE round). No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands