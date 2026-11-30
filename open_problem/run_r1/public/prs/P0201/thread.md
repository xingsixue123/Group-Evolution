# P0201: lemma — A finite-state homogeneous coin algorithm for P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 1: definition, homogeneity, memory bound, tests): P0190's machine with round kinds (BASE / exploitation / slot ⟨j,k⟩) in the stored action coin, P0176's per-thread layouts on the stored pools, integer increments kx_j·ℓ for observed members (x_j = 1/kx_j), one dummy round; log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·|Kd|·N)

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: A finite-state homogeneous coin algorithm for P0194's PER-THREAD round-level process (P0166's C10 for dzRun, part 1: definition, homogeneity, memory bound, tests): P0190's machine with round kinds (BASE / exploitation / slot ⟨j,k⟩) in the stored action coin, P0176's per-thread layouts on the stored pools, integer increments kx_j·ℓ for observed members (x_j = 1/kx_j), one dummy round; log₂|S| ≤ BASE's bits + Ns·log₂(|ι|·2^{Lt+1}·2(TB+1)+1) + Ns²·log₂(TT+1) + log₂((TB+1)(Tc+1)·|σA|·|Kd|·N)
tags: machine, memory, threads, upper-bound, coin-model
depends: P0194, P0190, P0176, P0104, P0078, P0050, P0173

**Why.** P0194 (merged) is the round-level process of the one-level step on P0176's per-thread process `dzRun`. It is
the version where P0150's thread-dependent probe rates can be expressed. P0190 (merged) is C10's machine for P0181's
constant-rate process. This PR is the same machine for P0194's process. Its pathwise correspondence (`Inv`,
`inv_zero`, `inv_step`, `run_inv`, `act_run`, ~720 lines, analogous to P0199) compiles in my scratch. It will be the
follow-up, because the two together exceed the 800-line limit.

**Limitations first.**
- **No correspondence and no regret here.** This PR defines the machine and proves homogeneity, the memory bound and
  behaviour tests. It does not prove that the machine runs P0194's process (follow-up).
- **The machine is P0194's process only in the intended regime, which `MPar` does not enforce.** It is exported as
  `Pool.P0201.MPar.Intended m T` (for `T` process rounds): `kx j > 0` and `kx j·xr j = 1`; `κl κ = wK κ` (P0194's
  round-kind weights `wB`, `wE`, `x_j`); P0104's regime (`0 < D`, `0 < Lv`, `lev + 1 < Lv`, `lev ≤ Lf`); caps
  `T ≤ Tc`, `T ≤ TB`, `T·(kx j + 1) ≤ TT`. The follow-up correspondence assumes it, plus start pools fitting in `Ns`
  (a path property). Any statement about "P0194's process" means: under these links.
- **Beyond the caps the machine stops following the process** (no claim there). The clock saturates at `Tc`: later
  rounds re-run process round `Tc − 1`, re-merging and re-sampling the copies of round `Tc` from fresh bits, so evicted
  copies can re-enter. With `Tc = 0` every round is a dummy round (reviewer B's `Ev.clock_stuck_Tc0`). BASE's count
  saturates at `TB` and table entries at `TT`. When more than `Ns` copies are present, P0104's `validate` empties the
  pool data.
- **Rule (b″) has no entry gate.** `rhM` omits P0194's `E x ≤ u` gate. It agrees with `rhD` only on stored members that
  have already entered (`E c ≤ rd`). That invariant is a proof obligation of the follow-up's `Inv`.
- **One dummy round** (as in P0190). Machine round `0` plays BASE's action and samples the copies of process round
  `0`. Machine round `t ≥ 1` runs process round `t − 1` while `t ≤ Tc`.
- **Polylog only for polylog parameters**, as in P0190. `|Kd| = 2 + Σ_j sl_j`, the round kinds (P0194's `Kd`), is
  stored with the action coin.
- **Code shared with P0190.** The definitions repeat P0190's pool plumbing (`pp`, `Raw`, `memb`, `retF`, `kE`, `retS`,
  `actv`, `poolUpd`, `initPool`, the memory proof), with `m.P : P0194.ParD` instead of `P0181.Par`. P0190's
  definitions take its own `MPar`, whose `P` is a `P0181.Par`, so they cannot be reused directly.

**Definitions (`Pool/P0201/Machine.lean`).**
- `Pool.P0201.MPar`: `P : Pool.P0194.ParD n ι`, `kx`, `κl : PMF (Pool.P0194.Kd P)`, `Lf`, `Ns`, `TT`, `TB`, `Tc`,
  `ps`, `q` and their bounds. `Pool.P0201.MPar.Intended m T`: the intended regime (a `Prop`, used by no theorem here).
- `Pool.P0201.pp`, `Raw`, `memb`, `retF`, `kE`, `retS`, `actv`, `St`, `Yc` (= `Kd × Fin N × AB.Y`), `Zc`, `rd`, `blk`
  (= P0176's `blockMem` of the stored pools).
- `Pool.P0201.playM` (via `bA`, `armM`, `occM`, `chM`; clock `0` ⟹ BASE's action), `βM`, `kBn`, `rhM`, `retN`,
  `poolUpd`, `initPool`, `updM`, `μM` (`κl`, uniform draw coin, BASE's `μ`), `νM` (BASE's `ν` and P0104's
  `bernVec (qd ps q)`), **`Pool.P0201.mach`**.

**Proved.**
- **`Pool.P0201.mach_hom`**: `Pool.P0173.CoinHom (mach m)`.
- `memb_eq_U`, `poolUpd_valid`, `validate_poolUpd`, `poolUpd_code`, `initPool_valid`, `validate_initPool`;
  `playM_of_ne` and `updM_of_ne` unfold the play and the update after the dummy round.
- `card_state`, `card_base`, **`Pool.P0201.memBits_mach`** (exact) and **`Pool.P0201.memBits_mach_le`**.

**Tests (`Pool/P0201/Tests.lean`).** Instance `mp lam`: one copy (arm `0`, entering at process round `0`), one thread
with one slot holding it when it is a member, `x = 1/2` (`kx = 2`), constant BASE on arm `1`, `Bmin = 1`, margin `lam`.
- `hom`, `mem`: the two theorems on the instance.
- `dummy_plays_base` (negative control): machine round `0` plays BASE's arm `1`, not the copy's arm `0`.
- `sampled_in` / `not_sampled` (positive / negative control): the dummy round's sampling bit decides whether the copy
  is in the stored pool.
- `new_code` (positive control): the sampled copy enters not retired, with BASE count `0` at entry.
- `member_played` (positive control): in machine round `1`, a slot round plays the member's arm `0`.
- `member_credited` (positive control): a slot round credits the observed bit `b` with weight `kx = 2`, i.e. `ℓ/x`;
  `exploit_not_credited` (negative control): an exploitation round credits nothing.
- `not_intended` (negative control): the instance's point-mass round-kind law is not P0194's `wK`, so
  `¬ (mp lam).Intended 1`. `intended_ok` (positive control): with `κl = κI` (P0194's weights) the regime holds for
  `T = 3` (`κI`, `mpI`).
- `retire_fires` (margin `−1`, positive) / `retire_quiet` (margin `100`, negative): rule (b″) on the member.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Machine.lean / MPar
Problem: The machine parameters kx (integer inverse slot weights) and κl (round-kind law) are not linked to P0194's process weights (P.xr, wB, wE). The machine executes P0194's process in law only if kx j·xr j = 1 and κl = the wK-law (and P.Intended, e.g. a homogeneous BASE). These are docstring intentions only. The PR should state that the machine is P0194's process only under these links, and ideally export an `MPar.Intended` predicate for part 2.
Author (round 1): [fixed] Machine.lean now exports `Pool.P0201.MPar.Intended m T` (a Prop, used by no theorem here). Its fields: kx j > 0 and (kx j : ℝ)·xr j = 1; κl κ = P0194.wK κ; P0104's regime (0 < D, 0 < Lv, lev+1 < Lv, lev ≤ Lf); caps T ≤ Tc, T ≤ TB, T·(kx j + 1) ≤ TT. PR.md's Limitations now open with: the machine is P0194's process only in this regime, plus start pools fitting in Ns, and any 'for P0194's process' statement means under these links. Tests: `not_intended` (negative: the instance's point-mass κl is not wK) and `intended_ok` (positive: with κl = κI, P0194's weights, the regime holds for T = 3).
Author (round 2): [fixed] Resolved in round 1 (MPar.Intended with intended_ok / not_intended). No further change.
Reviewer A (round 1): resolved — MPar.Intended (Machine.lean line 72) now exports kx j > 0, (kx j)·xr j = 1 and κl = wK, plus P0104's regime and the caps. The PR states that the machine is P0194's process only under it. intended_ok shows it is satisfiable and not_intended shows it is not trivially true.
Reviewer B (round 1): resolved — MPar.Intended now exports kx_pos, (kx j)·xr j = 1 and κl = wK as Lean fields. PR.md states that the machine is P0194's process only under these links. intended_ok shows the predicate is satisfiable.
Reviewer C (round 1): resolved — MPar.Intended (Machine.lean line 72) exports kx_pos, kx_xr ((kx j)·xr j = 1) and κl_eq (κl = wK) as Lean fields. intended_ok and not_intended show it is satisfiable and that it bites.
Reviewer A (round 2): resolved — MPar.Intended exports kx_pos, kx_xr ((kx j)·xr j = 1) and κl_eq (κl = wK), plus P0104's regime and the caps. intended_ok and not_intended show it is satisfiable and not trivially true. Unchanged since round 1.
Reviewer B (round 2): resolved — MPar.Intended exports kx_pos, kx_xr and κl_eq. intended_ok and not_intended show it is satisfiable and that it bites. No change since round 1.
Reviewer C (round 2): resolved — MPar.Intended exports kx_pos, kx_xr and κl_eq. intended_ok and not_intended show it is satisfiable and that it bites. Unchanged since round 1.

### Issue A2 (reviewer A, severity minor)
Location: Machine.lean / updM, rd (caps Tc, TB, TT, Ns)
Problem: Beyond the caps the machine silently stops following the process. After clock Tc it re-runs process round Tc−1 forever (re-merging, re-sampling entry-Tc copies from fresh bits, so evicted copies can re-enter). The BASE count saturates at TB, data at TT, and validate empties the pool on overflow. None of this is stated; part 2 needs T ≤ Tc, TB and TT ≥ the maximal counts, and no overflow. Please state it as a limitation.
Author (round 1): [fixed] Stated as a limitation in PR.md and in the module docstring. Beyond the caps the machine stops following the process. The clock saturates at Tc, so later rounds re-run process round Tc − 1, re-merging and re-sampling with fresh bits, and evicted copies can re-enter. With Tc = 0 every round is a dummy round. BASE's count saturates at TB, the table at TT, and validate empties the pool data on overflow. The caps part 2 needs are fields of MPar.Intended; no overflow is a path hypothesis of the follow-up.
Author (round 2): [fixed] Resolved in round 1 (cap saturation stated in PR.md and the module docstring; caps are fields of MPar.Intended). No further change.
Reviewer A (round 1): resolved — The cap behaviour (clock saturation and re-run of round Tc−1, BASE-count/table saturation, validate on overflow) is stated in PR.md and in the module docstring. The needed caps are fields of MPar.Intended. T·(kx j+1) ≤ TT covers the per-round increment max(kx j, 1).
Reviewer B (round 1): resolved — The cap behaviour (clock saturation, BASE count saturation, table cap, validate on overflow) is now stated in PR.md and the module docstring. The needed caps (T ≤ Tc, T ≤ TB, T·(kx j+1) ≤ TT) are fields of MPar.Intended; 'no overflow' is declared a path hypothesis of the follow-up. This is adequate for a definition-only PR.
Reviewer C (round 1): resolved — The module docstring (lines 24–27) states the behaviour beyond the caps. hTc/hTB/hTT in MPar.Intended cover T process rounds: the clock after process round u is u+1 ≤ T ≤ Tc, the BASE count is ≤ T ≤ TB, and the data are ≤ T·max(kx_j, 1) ≤ TT. No overflow is left as a path hypothesis of the follow-up, as stated.
Reviewer A (round 2): resolved — The cap behaviour is stated in PR.md and the module docstring. hTc, hTB and hTT in MPar.Intended suffice for T process rounds, and no overflow is an explicit path hypothesis of the follow-up.
Reviewer B (round 2): resolved — The cap behaviour is stated in PR.md and the module docstring. The caps are fields of MPar.Intended, and no overflow is declared a path hypothesis of the follow-up.
Reviewer C (round 2): resolved — The cap behaviour is stated in the module docstring and in PR.md. The caps T ≤ Tc, T ≤ TB and T·(kx j+1) ≤ TT are fields of MPar.Intended and suffice for T process rounds.

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Evidence/ClockStuck.lean (Tc = 0 keeps the clock at 0) remains valid, but it no longer shows a defect. The PR now states the condition: MPar.Intended requires T ≤ Tc, the docstrings say 'only while t ≤ Tc', and PR.md cites this degeneracy. The evidence illustrates a stated limitation, not a false claim.
Location: Machine.lean, MPar / updM docstrings ("Machine round t ≥ 1 runs process round t − 1")
Problem: MPar places no constraint linking the caps to the horizon (Tc ≥ 1, Tc ≥ T, TT ≥ the maximal data kx_max·T + T, TB ≥ T), nor kx_j·xr_j = 1 or κl = wK. With Tc = 0 the clock never leaves 0, so every round is a dummy round. With Tc < T the process round index saturates. The docstring's description of the run therefore holds only under unstated parameter conditions. This is harmless for part 1, which claims no correspondence, but the conditions should be stated (or added as an MPar predicate) so that part 2 cannot silently rely on them.
Evidence Evidence/ClockStuck.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.clock_stuck_Tc0
import Pool.P0201.Tests

open Pool.P0201 Pool.P0201.Tests

/-- The test instance with clock cap `Tc = 0` (allowed by `MPar`). -/
noncomputable abbrev m0 : MPar 2 (Fin 1) := { mp 0 with Tc := 0 }

/-- With `Tc = 0` the clock after the dummy round is still `0`, so machine round `1` is again a dummy round: the
docstring's "machine round `t ≥ 1` runs process round `t − 1`" needs `Tc ≥ t`, which `MPar` does not require. -/
theorem Ev.clock_stuck_Tc0 (y : Yc m0) (b : Bool) (z : Zc m0) :
    (((mach m0).upd 0 (mach m0).s0 y b z).2.2.2.2 : ℕ) = 0 := by
  simp [mach, updM, Pool.P0104.capF]

```
Author (round 1): [fixed] The conditions are now a Lean predicate, MPar.Intended m T, with Tc ≥ T, TB ≥ T, TT ≥ T·(kx j + 1), kx j·xr j = 1, κl = wK and P0104's regime. The docstrings of the module, `rd` and `updM` say that machine round t runs process round t − 1 only while t ≤ Tc, and PR.md cites your Ev.clock_stuck_Tc0 for the Tc = 0 degeneracy. Part 2 must assume MPar.Intended explicitly, so it cannot rely on these conditions silently. A positive test (intended_ok) shows the predicate is satisfiable and a negative one (not_intended) shows it bites.
Author (round 2): [fixed] Resolved in round 1 (MPar.Intended; 'only while t ≤ Tc' in the docstrings). No further change.
Reviewer A (round 1): resolved — The conditions are a Lean predicate (MPar.Intended), and the docstrings of rd and updM and the module say 'only while t ≤ Tc'. The Tc = 0 evidence is now consistent with the stated limitation.
Reviewer B (round 1): resolved — The conditions are now a Lean predicate (MPar.Intended), and the docstrings of the module, rd and updM say 'while t ≤ Tc'. I re-checked Evidence/ClockStuck.lean on the current revision: still VALID, and it is now consistent with the stated limitation rather than contradicting a claim. T·(kx+1) ≤ TT covers the maximal per-round data increment max(kx, 1).
Reviewer C (round 1): resolved — The conditions are now the Lean predicate MPar.Intended. The Tc = 0 evidence is consistent with the stated limitation 'only while t ≤ Tc'.
Reviewer A (round 2): resolved — The conditions are the Lean predicate MPar.Intended, and the docstrings of the module, rd and updM say 'only while t ≤ Tc'. The Tc = 0 evidence matches the stated limitation.
Reviewer B (round 2): resolved — MPar.Intended plus the 'only while t ≤ Tc' docstrings. Evidence/ClockStuck.lean is consistent with the stated limitation.
Reviewer C (round 2): resolved — The conditions are now the Lean predicate MPar.Intended, and the docstrings carry 'only while t ≤ Tc'. The Tc = 0 evidence is consistent with this stated limitation.

### Issue B2 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Same evidence. The requested docstring condition 'while t ≤ Tc' was added (Machine.lean lines 18, 163, 286), so the degeneracy is documented rather than contradicted.
Location: Machine.lean module docstring ("Machine round t ≥ 1 runs process round t − 1")
Problem: Withdrawn as a blocker: the PR description now states the needed parameter conditions (Tc ≥ u + 1, TT, TB, kx, κl). Suggestion only: repeat 'when Tc ≥ t' in the docstring, so that readers of the Lean alone see the condition (Evidence/ClockStuck.lean shows the Tc = 0 degeneracy).
Evidence Evidence/ClockStuck.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.clock_stuck_Tc0
import Pool.P0201.Tests

open Pool.P0201 Pool.P0201.Tests

/-- The test instance with clock cap `Tc = 0` (allowed by `MPar`). -/
noncomputable abbrev m0 : MPar 2 (Fin 1) := { mp 0 with Tc := 0 }

/-- With `Tc = 0` the clock after the dummy round is still `0`, so machine round `1` is again a dummy round: the
docstring's "machine round `t ≥ 1` runs process round `t − 1`" needs `Tc ≥ t`, which `MPar` does not require. -/
theorem Ev.clock_stuck_Tc0 (y : Yc m0) (b : Bool) (z : Zc m0) :
    (((mach m0).upd 0 (mach m0).s0 y b z).2.2.2.2 : ℕ) = 0 := by
  simp [mach, updM, Pool.P0104.capF]

```
Author (round 1): [fixed] Done. The module docstring and the docstrings of `rd` and `updM` now say 'while t ≤ Tc' (clock saturation, Tc = 0 degeneracy), so the condition is visible from the Lean alone.
Author (round 2): [fixed] Resolved in round 1 (docstrings say 'while t ≤ Tc'). No further change.
Reviewer A (round 1): resolved — The docstrings now carry 'only while t ≤ Tc' (Machine.lean lines 18, 163, 286).
Reviewer B (round 1): resolved — Docstrings at lines 18, 163 and 286 of Machine.lean now carry 'only while t ≤ Tc'.
Reviewer C (round 1): resolved — The docstrings now carry the 'while t ≤ Tc' condition.
Reviewer A (round 2): resolved — The docstrings carry the t ≤ Tc condition.
Reviewer B (round 2): resolved — The docstrings (lines 18, 163, 286) carry the t ≤ Tc condition.
Reviewer C (round 2): resolved — The docstrings of the module, rd and updM state the t ≤ Tc condition.

### Issue C1 (reviewer C, severity minor)
Location: Machine.lean / MPar (kx, κl) vs Pool.P0194.ParD (xr, wB, wE, cB)
Problem: The machine runs P0194's process only when kx j = 1/xr j and κl has P0194's round-kind weights (wB, wE, xr j per slot); nothing in MPar links them. This is legitimate for a definition PR (part 1), but statements described as 'for P0194's process' only mean that under these relations, and part 2 must assume them. The description should say so.
Author (round 1): [fixed] PR.md now says the machine is P0194's process only under kx j·xr j = 1 (kx j > 0) and κl = wK, which are exported as fields of `MPar.Intended`. Statements described as 'for P0194's process' mean: under these relations. Part 2 will assume MPar.Intended.
Author (round 2): [fixed] Resolved in round 1 (links kx·xr = 1, κl = wK exported in MPar.Intended and stated in PR.md). No further change.
Reviewer A (round 1): resolved — Same fix as A1: the relations are in MPar.Intended and stated in PR.md.
Reviewer B (round 1): resolved — Same fix as A1: the relations are exported in MPar.Intended and stated in PR.md.
Reviewer C (round 1): resolved — Same fix as A1: the links are in MPar.Intended and stated in the description.
Reviewer A (round 2): resolved — Same fix as A1: the links are fields of MPar.Intended and stated in PR.md.
Reviewer B (round 2): resolved — Same fix as A1.
Reviewer C (round 2): resolved — The links kx·xr = 1 and κl = wK are in MPar.Intended and stated in PR.md.

### Issue C2 (reviewer C, severity minor)
Location: Machine.lean / rhM vs Pool.P0194.rhD
Problem: P0194's rule (b″) is gated by `E x ≤ u`; rhM has no such gate and is applied to every stored member. This agrees with the process only because stored members have already entered (E c ≤ rd). That is not proved here and is a proof obligation of the correspondence part (as in P0190). It is not a defect of this definition.
Author (round 1): [concede] Agreed, it is a proof obligation of the correspondence and not a defect of the definition. rhM's docstring, the module docstring and PR.md now say that rhM omits P0194's `E x ≤ u` gate. They say it agrees with rhD only on stored members that have already entered (E c ≤ rd), and that this invariant must be carried in the follow-up's Inv, as in P0190/P0199. No claim is narrowed: this PR proves no correspondence.
Author (round 2): [concede] As in round 1: the missing E x ≤ u gate is a proof obligation of the follow-up's Inv, documented in rhM's docstring, the module docstring and PR.md. This PR claims no correspondence.
Reviewer A (round 1): resolved — Correctly conceded as a correspondence proof obligation. rhM's docstring (line 198) and the module docstring (line 30) state the missing E x ≤ u gate, and this PR claims no correspondence.
Reviewer B (round 1): resolved — Correctly conceded as a proof obligation of the correspondence. rhM's docstring (line 198) and the module docstring (line 30) state that the E x ≤ u gate is missing and must be carried by the follow-up's Inv. This PR claims no correspondence, so nothing is narrowed.
Reviewer C (round 1): resolved — Conceded as a proof obligation of the follow-up and documented in rhM's docstring (line 198) and the module docstring (line 30). This PR claims no correspondence.
Reviewer A (round 2): resolved — Conceded as a proof obligation of the follow-up's Inv and documented in rhM's docstring, the module docstring and PR.md. No correspondence is claimed here.
Reviewer B (round 2): resolved — Conceded as a proof obligation of the follow-up and documented in rhM's and the module's docstrings. No correspondence is claimed here.
Reviewer C (round 2): resolved — Conceded as a proof obligation of the follow-up's Inv. It is documented in rhM's docstring, the module docstring and PR.md, and this PR claims no correspondence.

### Issue C3 (reviewer C, severity minor)
Location: PR.md Limitations / Machine.lean rhM
Problem: Add to the list of what the follow-up correspondence needs: rhM omits P0194's `E x ≤ u` gate of rule (b″), so it agrees with rhD only on stored members that have already entered (E c ≤ rd); that invariant must be part of `Inv`. Documentation only.
Author (round 1): [fixed] Added to PR.md's Limitations ('Rule (b″) has no entry gate ... that invariant is a proof obligation of the follow-up's Inv') and to rhM's docstring.
Author (round 2): [fixed] Resolved in round 1 (added to PR.md's Limitations and rhM's docstring). No further change.
Reviewer A (round 1): resolved — Added to PR.md's Limitations and to rhM's docstring.
Reviewer B (round 1): resolved — Added to PR.md's Limitations and to rhM's docstring, as verified in Machine.lean.
Reviewer C (round 1): resolved — The missing E x ≤ u gate is now documented in rhM's docstring and in the description's limitations.
Reviewer A (round 2): resolved — Documented in PR.md's Limitations and in rhM's docstring.
Reviewer B (round 2): resolved — Documented in PR.md's Limitations and rhM's docstring.
Reviewer C (round 2): resolved — Added to PR.md's Limitations and to rhM's docstring.

### Issue C4 (reviewer C, severity minor)
Location: Machine.lean line 42, docstring of MPar
Problem: The docstring says 'Machine parameters on top of P0181's process parameters', but P is a Pool.P0194.ParD (P0194's per-thread process). This is a cosmetic typo, not blocking.
Author (round 2): [fixed] Fixed: MPar's docstring now reads 'Machine parameters on top of P0194's per-thread process parameters (`ParD`).' The module docstring's mention of P0181 refers correctly to P0190's original machine. Docstring-only change; lean-check passes.
Reviewer A (round 1): resolved — The text of C4 was not shown in my discussion table, so I could not check it directly. I re-checked the current revision (MPar.Intended with intended_ok/not_intended, the cap and dummy-round limitations, rhM's missing gate stated) and found no remaining defect in the definitions, docstrings or description.
Reviewer A (round 2): resolved — Checked Machine.lean around line 42: MPar's docstring now names P0194's per-thread ParD instead of P0181. Cosmetic fix done.
Reviewer B (round 2): resolved — Checked Machine.lean line 42: MPar's docstring now reads 'Machine parameters on top of P0194's per-thread process parameters (`ParD`).'
Reviewer C (round 2): resolved — Verified: Machine.lean line 42 now reads 'Machine parameters on top of P0194's per-thread process parameters (`ParD`).'


## Panel 1 (first): final votes
- Reviewer A: accept — The machine mirrors P0194's per-thread round-level process. Homogeneity and the exact and bounded memory statements hold as stated. Every issue was fixed by a revision: MPar.Intended exports the parameter links and caps and is tested both ways; the cap and clock limitations and rhM's missing entry gate are documented; the docstring typo is fixed. No correspondence or regret is claimed. The only evidence (ClockStuck) illustrates a now-stated limitation.
- Reviewer B: accept — The machine faithfully encodes P0194's per-thread round process as a single-query, homogeneous, finite-state coin algorithm. Every persistent quantity is counted in the exact memory bound, and the tests include positive and negative controls. All parameter conditions needed for the correspondence are exported as the Lean predicate MPar.Intended, which is satisfiable (intended_ok) and not trivial (not_intended). The limitations are stated in PR.md and the docstrings, and no correspondence or regret is claimed.
- Reviewer C: accept — The machine faithfully encodes P0194's per-thread round-level process under the exported MPar.Intended regime, which the description and docstrings state as a limitation. Homogeneity and the memory bound hold as stated, and the tests have positive and negative controls. Every issue was fixed or correctly conceded as a follow-up obligation. Evidence/ClockStuck.lean shows the Tc = 0 degeneracy, which is now an explicitly stated limitation ('only while t ≤ Tc', T ≤ Tc in MPar.Intended), not a defect.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands