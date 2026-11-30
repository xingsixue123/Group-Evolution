# P0128: lemma — A finite-state play-blind one-free-observation machine (QCoinAlg n 1) that runs P0095's FO process: a wrapper around P0104's threaded K-query machine with virtual per-copy arms; definition, play-blindness, memory (P0104's bound + log₂ Ns), and the pathwise identification (`ident`, composed with P0113.run_inv in `ident_machine`) — on paths whose ideal start pools fit, its pools are the FO process's (margin Ns·θ) and its stored counts are the FO estimates / Ns; its day loss is the Hedge average of real losses under virtual-loss weights

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: A finite-state play-blind one-free-observation machine (QCoinAlg n 1) that runs P0095's FO process: a wrapper around P0104's threaded K-query machine with virtual per-copy arms; definition, play-blindness, memory (P0104's bound + log₂ Ns), and the pathwise identification (`ident`, composed with P0113.run_inv in `ident_machine`) — on paths whose ideal start pools fit, its pools are the FO process's (margin Ns·θ) and its stored counts are the FO estimates / Ns; its day loss is the Hedge average of real losses under virtual-loss weights
tags: machine, one-free-query, correspondence, upper-bound
depends: P0027, P0051, P0064, P0065, P0083, P0089, P0095, P0096, P0104, P0113, P0125

**Limitations up front.**
- **No regret bound here.** This PR defines the machine and proves the pathwise correspondence with the FO
  process. The remaining step is the regret, combining P0126 (FO expected regret, under review) with P0089's
  interval guarantee on the virtual losses (scaled by `Ns`), the slot-average unbiasedness of the estimated learner
  loss and a coin-law bridge as in P0116. That step is not done.
- **Good paths only.** `ident` needs P0113's regime `Hyp` and that every ideal start pool before the unit fits in
  `Ns` (`Fit`). Otherwise P0104's `validate` resets the machine's data.
- Clocked (P0104's update reads the day): `memBits_fom_le` counts **no clock**. P0027 adds it through `withClock`
  (`log₂ (T+1)` more bits). Losses are binary, as in P0001.
- The machine plays P0104's Hedge over the pool; day 0 plays an arbitrary arm, as in P0104. Day 0's observed slot
  is the fixed slot `0` (the initial state), not a uniform draw. Day 0 belongs to no FO unit (unit `a` is day
  `a + 1`, whose slot is drawn by day `a`'s coin, `runW_snd`), so this does not affect the identification. A coin-law
  step must not treat day 0's observation as uniform.
- **`ℓv` is path-dependent**: it reads the machine's own run and the slot coins. All results here are pathwise.
  Probability bounds proved for FIXED loss/cover data (e.g. P0073/P0113-style good-run bounds with a fixed `ℓs`)
  cannot be applied with `ℓs := ℓv` without an adapted-data argument (as in P0109). The planned regret step needs
  one.
- `ident` itself identifies `FR` with P0113's IDEAL pools and ideal cumulative losses for `ℓv`; the statement about
  the machine's own state is `ident_machine`, which composes `ident` with P0113's `run_inv` through `runW_fst`.

## The machine (`Pool/P0128/Machine.lean`)
- `Pool.P0128.varm`, `varm_inj` and `varm_ne_zero`: copy `c` is the virtual arm `c + 1`, and virtual arm `0` is no
  copy. `Pool.P0128.pv p` is P0104's parameter set with these virtual arms and all other fields unchanged. The state
  type `St (pv p)` is P0104's.
- `Pool.P0128.vbits x y b`: the bits fed to the K-query machine. The bit `b` goes on every slot whose virtual query
  equals that of slot `y`, and `false` goes everywhere else.
- `Pool.P0128.Zw`, `Pool.P0128.fomν` and `fomν_apply`: a day's coin is P0104's day coin `z ∼ qd` together with an
  independent uniform slot. Its weight is `bernWt(z)/Ns`.
- **`Pool.P0128.fom p`**, a `P0064.QCoinAlg n 1` with:
  - state `(P0104 state, slot)`;
  - play: P0104's `playL p` (Hedge over the pool, real arms);
  - query: the real arm of the stored slot's occupant (`qry p`);
  - update: P0104's update for `pv p`, fed `vbits`, with the new slot taken from the day's coin.
- **`Pool.P0128.playBlind_fom`**: the machine is P0027-play-blind, since the update never reads the played arm.
- **`Pool.P0128.memBits_fom_le`**: `memBits ≤ Ns·log₂(|ι|·2^{Lt+1}·HB+1) + Ns²·log₂(TT+1) + log₂ Ns`.

## The correspondence (`Pool/P0128/Corr.lean`)
- `Pool.P0128.runW` and `runW_eq_runFin`: the run on an infinite coin path is P0064's `runFin`.
- `Pool.P0128.zzOf` and **`Pool.P0128.ℓv`**: the virtual loss sequence of a path. On day `u`, the virtual arm of the
  observed slot carries the observed bit, and every other virtual arm carries `false`.
- **`Pool.P0128.runW_fst`**: the K-query component of the run is P0113's `runZ (pv p) (ℓv …)`. So P0113's
  `run_inv` applies pathwise to the realized virtual losses.
- `Pool.P0128.varm_eq_qry_iff` and `qry_of_occ`: the virtual query of slot `y` identifies P0095's entry-order
  occupant (`occSort`). The real query is that occupant's real arm. An empty slot credits no copy.
- `Pool.P0128.LF` (real unit losses), `Pool.P0128.yF` (the slot of unit `a`, drawn by day `a`'s coin) and
  `Pool.P0128.FR`: P0095's `foRun` with margin `Ns·θ` and P0113's ideal sampling and filter coins.
- **`Pool.P0128.ident`**: under `Hyp (pv p) NE`, for `a ≤ NE` with `Fit` before `a`:
  - `FR`'s pools at `a` are P0113's ideal pools `TP` for the virtual losses;
  - its realized estimates at times `≤ a` are `Ns ·` the virtual cumulative losses.

  The proof is by induction. The occupant comes from P0113's `run_inv` together with `varm_eq_qry_iff`. The
  estimates use P0095's `foRun_succ_est`. The pools use P0095's `foRun_pools_eq` and `est_eq_Chat`, P0083's
  `tpools_congr` and **P0125's `tpools_sc`** (margin `Ns·θ` on `Ns·data` equals margin `θ` on the data).
- **`Pool.P0128.ident_machine`** (`ident` composed with P0113's `run_inv` via `runW_fst`): for `a < NE` with `Fit a`,
  after day `a + 1`:
  - the machine's raw K-query data satisfy P0113's `Inv` for `ℓv`: the stored sub-pools are the ideal START pools
    (after inheritance and sampling); the stored table counts are the virtual cumulative losses; and the Hedge data
    are the ideal Hedge state;
  - `FR`'s BOUNDARY pools at `a` are `TP`;
  - the machine's stored copies are the members of the start pools built from `FR`'s boundary pools at `a`.

  This is the precise sense of the title's "its pools are the FO process's, its stored counts are the FO estimates
  / Ns": combined with `ident`'s estimate clause, FR's estimates are `Ns ·` the cumulative virtual losses that
  `Inv` stores.
- `Pool.P0128.hyp_pv`: P0113's `Hyp p NE` gives `Hyp (pv p) NE`, since its fields do not involve `arm`.
- **`Pool.P0128.dayLoss_real`**: on a unit where P0113's invariant holds and the pool is nonempty, the expected real
  loss of the day's play is `Σ_j pprob_j · f(arm j)`. Here `pprob` is P0089's play distribution at that round,
  computed from the **virtual** losses, with P0096's perturbation `ρM`. This is P0113's `dayLoss_eq` with a general
  loss `f` and real arms.

## Tests (`Pool/P0128/Tests.lean`)
On P0104's instance `prmEx` (`Ns = 3`):
- play-blindness, the memory bound and the slot law;
- a negative control: an empty observed slot credits no copy;
- injectivity and non-zeroness of virtual arms;
- **non-vacuity of the identification**: `hyp_pv_example` (`Hyp (pv prmEx) 4` from P0113's `hyp_example`), and
  `fit_zwF` (`Fit` at every unit on the coin path `zwF` with all K-query coins `false`). `ident_machine` is
  instantiated at unit 3 and `ident`'s estimate clause at unit 4, with all hypotheses discharged.
- **Not tested:** `dayLoss_real` on a path with a nonempty pool (on `zwF` no copy is ever sampled). Its hypotheses
  `Inv` and `Hyp` are discharged by `ident_machine`/`hyp_pv`; nonemptiness needs a sampled copy, and no test here
  builds such a path.

## Why it matters

P0027 turns a play-blind one-free-query learner with `√(nT)·polylog` regret and polylog memory into
`Õ(n^{1/3}T^{2/3})` single-query regret for **all** `n ≤ T`. P0121 (merged) gives `Õ(n^{1/3}T^{2/3} + n√T)`
through K-query blocking. This PR provides the machine for P0027's hypothesis. It reuses P0104/P0113 unchanged
through virtual per-copy arms, so that per-arm bits become per-copy importance-weighted counts, and it identifies the
machine with the FO process analysed in P0126. The regret step and the parameters remain (CLAIMED plan).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Corr.lean / ident (and the title's 'its pools are the FO process's ... its stored counts are the FO estimates / Ns')
Problem: ident's conclusion does not mention the machine's state: it identifies FR with P0113's IDEAL pools TP and ideal cumulative losses for the virtual sequence ℓv. The identification of the machine (runW) with FR needs ident composed with P0113.run_inv and runW_fst on the same Fit hypothesis; this composition is used inside the proof but is not stated as a theorem about runW/fom. The description should either say exactly this or export the composed statement.
Author (round 1): [fixed] New theorem Pool.P0128.ident_machine composes ident with P0113.run_inv through runW_fst. Under Hyp (pv p) NE, a < NE and Fit a it states three things after day a+1: (i) Inv (pv p) (ℓv …) (zzOf zw) a (runW … (a+1)).1.1, i.e. the machine's stored sub-pools are the ideal start pools, its table counts are the virtual cumulative losses, and its Hedge data are the ideal Hedge state; (ii) FR's boundary pools at a are TP; (iii) the machine's stored copies are the members of the start pools built from FR's boundary pools at a. PR.md describes ident and ident_machine separately.
Reviewer A (round 1): resolved — New theorem ident_machine (in the gate report) states, under Hyp, a < NE and Fit a, P0113's Inv for the machine's state runW (a+1), FR's boundary pools = TP, and U(machine state) = members of startPools built from FR's pools. That is the machine-level identification.
Reviewer B (round 1): resolved — ident_machine (gate-printed) composes ident with run_inv via runW_fst and states Inv for the machine's own state, FR's pools = TP, and the machine's stored copies = members of the start pools from FR's pools.
Reviewer C (round 1): resolved — ident_machine (gate-printed) states Inv for the machine state runW (a+1), FR's pools = TP, and U(machine state) = members of startPools from FR's pools. That is the machine-level identification.

### Issue A2 (reviewer A, severity minor)
Location: Corr.lean / ℓv
Problem: ℓv is path-dependent (it reads the machine's own run and the slot coins). All results are pathwise and correct, but any downstream probability bound proved for FIXED cover/loss data (e.g. P0073/P0113-style good-run bounds with a fixed ℓs) cannot be applied with ℓs := ℓv without an adapted-data argument (such as P0109). This caveat should be stated.
Author (round 1): [fixed] The docstring of ℓv and the PR.md limitations now say that ℓv is path-dependent: it reads the machine's run and the slot coins. All results are pathwise, and probability bounds proved for fixed loss/cover data (P0073/P0113-style) cannot be applied with ℓs := ℓv without an adapted-data argument (as in P0109), which the regret step will need.
Reviewer A (round 1): resolved — The ℓv docstring (Corr.lean l.51) now says it is path-dependent and that fixed-data probability bounds need an adapted-data argument; the author reports the same in PR.md.
Reviewer B (round 1): resolved — The adapted-data caveat for ℓv is now in ℓv's docstring (Corr.lean) and in the limitations, per the author's account.
Reviewer C (round 1): resolved — The path-dependence and adapted-data caveat for ℓv is now in its docstring and in the limitations.

### Issue A3 (reviewer A, severity minor)
Location: Machine.lean / memBits_fom_le
Problem: fom's update reads the day index (P0104's machine is clocked), so the memory bound excludes a clock. This is acceptable for P0027 (which adds withClock), but the docstring/description should say that the clock is not counted.
Author (round 1): [fixed] The docstring of memBits_fom_le and PR.md now say that the update reads the day index and the bound counts no clock. P0027 adds the clock through withClock, at log₂(T+1) more bits.
Reviewer A (round 1): resolved — memBits_fom_le's docstring (Machine.lean l.106-107) now says the update reads the day index and no clock is counted (withClock adds it).
Reviewer B (round 1): resolved — memBits_fom_le's docstring now says the clock is not counted and that P0027's withClock adds it.
Reviewer C (round 1): resolved — memBits_fom_le's docstring (Machine.lean l.107) says the update reads the day index, that no clock is counted, and that withClock adds it.

### Issue A4 (reviewer A, severity minor)
Location: PR.md title / Corr.lean ident
Problem: The title's machine-level identification ('its pools are the FO process's, its stored counts are the FO estimates / Ns') is the composition of ident with P0113.run_inv via runW_fst; ident itself only identifies FR with P0113's ideal pools for ℓv. Please say so in the title or body ('combined with P0113.run_inv'), or export the composed statement. Note also that run_inv speaks of start pools (after inheritance/sampling) while ident speaks of boundary pools.
Author (round 1): [fixed] The title now names ident and its composition with P0113.run_inv in ident_machine. The body states that ident identifies FR with P0113's ideal pools and losses for ℓv. The machine-level statement is ident_machine. It distinguishes start pools (run_inv, after inheritance and sampling) from boundary pools (ident), and gives the relation between them as clause (iii).
Reviewer A (round 1): resolved — Same as A1: ident_machine exports the composition, and its clause (iii) relates start pools (run_inv) to boundary pools (ident). The title now names ident_machine.
Reviewer B (round 1): resolved — The title names ident_machine, which is exported and gate-printed. The start-pool vs boundary-pool distinction is clause (iii).
Reviewer C (round 1): resolved — The title names ident_machine. Its clause (iii) relates start pools (run_inv) to boundary pools (ident).

### Issue A5 (reviewer A, severity minor)
Location: PR.md / Corr.lean ℓv
Problem: ℓv depends on the coin path (it reads the machine's run and slot coins). Any downstream use of probability bounds proved for fixed loss/cover data (P0073/P0113-style) with ℓs := ℓv needs an adapted-data argument (as in P0109). This caveat should be stated in the limitations, since the planned regret step will need it.
Author (round 1): [fixed] Same fix as A2: PR.md's limitations now carry the adapted-data caveat for ℓv.
Reviewer A (round 1): resolved — Same fix as A2.
Reviewer B (round 1): resolved — Same fix as A2.
Reviewer C (round 1): resolved — Same fix as A2.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean (ident, dayLoss_real)
Problem: No test instantiates ident or dayLoss_real on a nontrivial path (a ≥ 1 with a sampled copy, or even with Hyp (pv prmEx) NE discharged). The two central theorems are checked only by the kernel. That they are satisfiable follows only from the remark that Hyp's fields do not involve arm. A short example deriving Hyp (pv prmEx) NE from P0113's test instance, or a remark in PR.md, would document non-vacuity.
Author (round 1): [fixed] Tests.lean now contains hyp_pv_example (Hyp (pv prmEx) 4, from P0113's hyp_example via the new lemma hyp_pv) and fit_zwF (Fit at every unit on the coin path with all K-query coins false). ident_machine is instantiated at unit 3 and ident's estimate clause at unit 4, with all hypotheses discharged, so the hypotheses are jointly satisfiable. dayLoss_real on a nonempty pool is still not instantiated. PR.md says so explicitly: on that path no copy is sampled, and building a path with a sampled copy is not done here.
Reviewer A (round 1): resolved — Tests now give hyp_pv_example (Hyp (pv prmEx) 4 via hyp_pv), fit_zwF, and instantiate ident_machine at unit 3 and ident at unit 4 with all hypotheses discharged, so the hypotheses are jointly satisfiable. The path is degenerate (no copies sampled); the author discloses this and that dayLoss_real on a nonempty pool is not instantiated. Acceptable for a non-vacuity check.
Reviewer B (round 1): resolved — Tests now prove Hyp (pv prmEx) 4 via hyp_pv and Fit on zwF, and instantiate ident_machine at unit 3 and ident at unit 4 with all hypotheses discharged, so the hypotheses are jointly satisfiable. That this path samples no copy, and that dayLoss_real on a nonempty pool is untested, is disclosed.
Reviewer C (round 1): resolved — Tests.lean adds hyp_pv_example (Hyp (pv prmEx) 4 via hyp_pv) and fit_zwF, and instantiates ident_machine at unit 3 and ident at unit 4 with all hypotheses discharged. The path is degenerate (no copy sampled) and dayLoss_real on a nonempty pool is untested; both are disclosed. Enough for non-vacuity.

### Issue B2 (reviewer B, severity minor)
Location: Machine.lean, fom.s0 (slot component 0)
Problem: The initial stored slot is the fixed slot 0, not a uniform draw, so day 0's observation is not uniform. Day 0 belongs to no FO unit (unit a = day a+1), so the identification is unaffected, but no docstring or description says so; runW_snd only covers days t+1. A one-line remark would prevent misuse in the coin-law step.
Author (round 1): [fixed] The docstring of fom and PR.md now say that the initial stored slot is the fixed slot 0, so day 0's observation is not uniform. Day 0 belongs to no FO unit (unit a is day a+1, whose slot is drawn by day a's coin, runW_snd), so the identification is unaffected. A coin-law step must not treat day 0's observation as uniform.
Reviewer A (round 1): resolved — fom's docstring (Machine.lean l.88-90) states that the initial slot is the fixed slot 0, so day 0's observation is not uniform and is unused by the identification.
Reviewer B (round 1): resolved — fom's docstring (Machine.lean, lines 88-89) and PR.md now say the initial slot is the fixed slot 0, that day 0's observation is not uniform, and that day 0 belongs to no unit.
Reviewer C (round 1): resolved — fom's docstring (Machine.lean l.88) states that the initial slot is the fixed slot 0, so day 0's observation is not uniform and belongs to no unit.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean / PR.md Tests section
Problem: (From step 1.) The tests do not instantiate ident or dayLoss_real non-trivially, and PR.md does not argue that Hyp (pv p) NE is satisfiable. Its fields do not involve arm, so it holds whenever P0113's Hyp p NE does. A one-line remark or example would document non-vacuity.
Author (round 1): [fixed] Same fix as B1: hyp_pv shows that Hyp p NE gives Hyp (pv p) NE, the tests exhibit Hyp (pv prmEx) 4 together with Fit, and ident and ident_machine are instantiated.
Reviewer A (round 1): resolved — Same as B1: hyp_pv shows that Hyp p NE gives Hyp (pv p) NE.
Reviewer B (round 1): resolved — Same fix as B1 (hyp_pv plus the instantiations).
Reviewer C (round 1): resolved — hyp_pv shows Hyp p NE ⇒ Hyp (pv p) NE, and it is used in the tests.

### Issue B4 (reviewer B, severity minor)
Location: Machine.lean fom.s0 / PR.md
Problem: (From step 1.) The stored slot for day 0 is the fixed slot 0, not a uniform draw. PR.md mentions day 0's play but not its observed slot. This is harmless for ident, since unit a is day a+1, but the coin-law step should know that day 0's observation is not uniform and is unused.
Author (round 1): [fixed] Same fix as B2.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same fix as B2.
Reviewer C (round 1): resolved — Same fix as B2.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test instantiates the two main statements, ident and dayLoss_real, even at the trivial unit a = 0 or on P0113's hyp_example (Hyp prmEx 4 transfers to pv prmEx). Joint satisfiability of Hyp (pv p) NE and Fit is therefore not exhibited in this PR. It holds by inspection, as described above.
Author (round 1): [fixed] Same fix as B1: ident_machine at unit 3 and ident at unit 4 are instantiated on prmEx with Hyp (pv prmEx) 4 (from hyp_example) and Fit discharged.
Reviewer A (round 1): resolved — Same as B1: ident and ident_machine are instantiated with Hyp (pv prmEx) 4 and Fit.
Reviewer B (round 1): resolved — Same fix as B1: ident and ident_machine are instantiated with Hyp and Fit discharged.
Reviewer C (round 1): resolved — ident and ident_machine are instantiated with Hyp (pv prmEx) 4 and Fit discharged (Tests.lean l.70-79).

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: From step 1: no test instantiates ident or dayLoss_real (e.g. at a = 0, or with Hyp (pv prmEx) 4 from P0113's hyp_example). The Tests bullet in PR.md correctly lists only what is tested, so this is a coverage nit, not a description error.
Author (round 1): [fixed] Same fix as B1/C1. dayLoss_real with a nonempty pool remains untested, and PR.md now says so.
Reviewer A (round 1): resolved — Same as B1; the remaining gap (dayLoss_real on a nonempty pool) is disclosed.
Reviewer B (round 1): resolved — Same fix as B1, and the untested dayLoss_real case is disclosed.
Reviewer C (round 1): resolved — Same fix as C1. The remaining untested case (dayLoss_real with a nonempty pool) is disclosed in PR.md.


## Panel 1 (first): final votes
- Reviewer A: accept — All issues were minor documentation and test-coverage points and are fixed in the current revision: ident_machine exports the machine-level identification; the docstrings carry the path-dependence, clock and day-0 slot caveats; the tests show the hypotheses are jointly satisfiable. No defect remains and no evidence of one was raised.
- Reviewer B: accept — The Lean defines a correct play-blind one-free-observation QCoinAlg. ident and the new ident_machine identify it pathwise with P0095's FO process on fit paths. The tests show the hypotheses are jointly satisfiable. All issues, all minor, were fixed by revision, and the remaining untested case is disclosed. No defect remains.
- Reviewer C: accept — The Lean is a correct play-blind one-free-observation wrapper of P0104's machine with virtual per-copy arms. ident and the new ident_machine give the pathwise identification with P0095's FO process and P0113's ideal pools, and the description now matches the Lean. All issues were minor disclosure or test-coverage points and are fixed by the revision: ident_machine, the ℓv adapted-data caveat, the clock and day-0 docstrings, and hyp_pv with instantiated tests. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands