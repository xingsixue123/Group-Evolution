# P0223: lemma — P0194's probing term at thread-dependent rates, pathwise, with P0209's window, monotonicity and check hypotheses discharged (P0215 windows, rate = slot weight of the current thread on fitting rounds, P0219 checks with LIFETIME-scale widths and the largest margin over the window) and the credit term bounded via P0162 (jumps grouped by destination thread, multiplicity ≤ Σ_j sl_j, jump count ≤ Σ_j sl_j · #thread-j restarts): Σ_u Σ_s x_s(slotVal − bPol) ≤ Σ_x rate_end·(ΛM + widths + Bmin) + (Σ_j sl_j·Σ_j x_j)·(BASE − ALG)[0,T) + per-thread slack; ALG's interval guarantees (vs BASE, vs each copy over its active window), the good events and no overflow are HYPOTHESES; no expectation

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0194's probing term at thread-dependent rates, pathwise, with P0209's window, monotonicity and check hypotheses discharged (P0215 windows, rate = slot weight of the current thread on fitting rounds, P0219 checks with LIFETIME-scale widths and the largest margin over the window) and the credit term bounded via P0162 (jumps grouped by destination thread, multiplicity ≤ Σ_j sl_j, jump count ≤ Σ_j sl_j · #thread-j restarts): Σ_u Σ_s x_s(slotVal − bPol) ≤ Σ_x rate_end·(ΛM + widths + Bmin) + (Σ_j sl_j·Σ_j x_j)·(BASE − ALG)[0,T) + per-thread slack; ALG's interval guarantees (vs BASE, vs each copy over its active window), the good events and no overflow are HYPOTHESES; no expectation
tags: probing, threads, process, upper-bound
depends: P0194, P0209, P0215, P0219, P0162, P0154, P0203, P0216, P0191, P0176, P0065

**What it is.** P0166's C9, probing part, for the per-thread process P0194 (the main Design-Z line). P0209 proved
`Pool.P0209.probe_totalD_le`: the probing term (P0217's `slotT` integrand, P0210's slot part) is at most
`Σ_x [rate_x(b x − 1)·(M x + Bmin) + credit_x]` under four hypotheses (rate vanishes off the active window `[E x, b x)`,
rate nondecreasing on it, true gap at check boundaries ≤ `M x`, windows inside `[0,T)`). This PR discharges all of them
on the event "every thread fits before T ∧ P0203's slot good event ∧ P0216's B̂ good event", and then bounds the credit
term with P0162's `jump_cost_threads`.

**Declarations (RateD.lean).**
- `Pool.P0223.rateD_inactive`: a copy that is not active at `u` has P0209 rate 0 (layouts place only block members).
- `Pool.P0223.rateD_active`: if every thread fits at `u` (`Fits`) and the layouts place each member once
  (P0191's `LayOK`), an active copy's rate is `xr` of its current thread `curT x u` (`curT_lt`: that thread is < D).

**Declarations (PathD.lean).**
- `Pool.P0223.bOf`, `Pool.P0223.win_facts`: the end of a copy's active window from P0215's `active_interval`
  (`E x` if never active before `T`); a copy entering before `T` is active before `T` exactly on `[E x, bOf x)`.
- `Pool.P0223.ΛM` (`Λ_le_ΛM`, `ΛM_nonneg`): the largest rule margin `Λ x c` over `c ∈ [E x, e)`.
- `Pool.P0223.MOfW L e x := Pool.P0219.MOfB P L (ΛM P e x) x e`: margin over the window plus slot and B̂ widths over
  `[E x, e)` (lifetime scale, not horizon scale).
- `Pool.P0223.probe_pathD`: with `0 < L`, `0 < Bmin`, `LayOK`, rates `xr j > 0` and **antitone in the thread index**,
  `cB ≥ 0`, margins `Λ ≥ 0`, `Fits` at every `t < T` and the two good events on `pre P ω T`:
  `Σ_{u<T} Σ_s xr_s(slotVal − bPol) ≤ Σ_{x: E x<T} [rateD(bOf x − 1)·(MOfW (bOf x) x + Bmin) + Σ_{t∈(E x, bOf x)}
  (rate jump at t)·(lead of x over BASE on [E x,t))⁺]`. Proof: P0209 with window from P0215, monotonicity from
  `rateD_active` + `curT_mono` + antitone rates, check bound from `Pool.P0219.check_bound` plus monotonicity of the
  widths (`Pool.P0219.widV_mono2`, `rmax1_mono`).

**Declarations (CreditD.lean).**
- `Pool.P0223.jump_unique`: after entry a copy enters a given thread at most once (`curT` nonincreasing).
- `Pool.P0223.Wall`, `Pool.P0223.Wj`, `Pool.P0223.key`, `Pool.P0223.sum_wall_eq`: the credit sum over pairs
  (copy, round) equals the sum over the jumps grouped by destination thread (no thread change ⇒ no rate change).
- `Pool.P0223.jmp_bounds`: a jump into thread `j` lies in `[0, xr j]`.
- `Pool.P0223.card_active_le`, `Pool.P0223.mult_le`: when threads fit, #active copies ≤ `S' := Σ_j sl j`, so the lead
  windows `[E x, t)` of the jumps into one thread have multiplicity ≤ `S'`.
- `Pool.P0223.card_Wj_le` (≤ #copies entering before T), `Pool.P0223.canonT_of_mem_Wj` (a jump into `j` happens at a
  round with `canonT t = j`), `Pool.P0223.card_Wj_le_canon`: `|Wj j| ≤ S'·#{t < T : canonT t = j}`.
- `Pool.P0223.credit_D`: with `1 ≤ T`, the fits, rates as above, **`hint`** (ALG within `ρ₀ + V[a,b) + c√(b−a)` of
  BASE on every interval of `[0,T)`) and **`hA`** (ALG's policy loss ≤ copy `x`'s loss + `r x t` over every window
  `[E x, t)`, `t ≤ T`, on which `x` is active): credit ≤ `(S'·Σ_j xr j)·Σ_{u<T}(bPol − aPol) + Σ_j xr j·(S'ρ₀(2|Wj j|+1)
  + S'·V[0,T) + S'c·√T·√(2|Wj j|+1) + Σ_{i∈Wj j} (r i)⁺)` (P0162 `jump_cost_threads` + P0154 `lead_le`).
- `Pool.P0223.probe_credit_pathD`: `probe_pathD` + `credit_D` in one statement.
- Tests: `parL_margin_neg` (negative control: P0194's test instance has `Λ = −1`, excluded by `hΛ0`), `probe_credit_instance`
  (all parameter hypotheses hold on `parΛ = {parL with Λ := 1}`; the run-dependent ones remain hypotheses). **On `parΛ`
  there is ONE thread (`D = 1`), so no copy changes thread, every `Wj` is empty and the credit part is identically 0
  there**; this instance tests only the probe/window/check half. The credit half is exercised at the CLOCK level on a
  two-thread instance `par2` (`D = 2`, thread 0 restarting every 2 rounds, rates `x₀ = 1/4 ≥ x₁ = 1/8`):
  `curT_jump` (the copy is in thread 1 at round 1 and in thread 0 at round 2, a genuine jump), `jump_round_canon`
  (`canonT 2 = 0`, the fact behind `canonT_of_mem_Wj`), `only_jump` (`jump_unique` instantiated: round 2 is the only
  entry into thread 0), `rates_jump` (rates positive and antitone, and the jump value `x₀ − x₁ = 1/8 ∈ (0, x₀]`, the
  shape of `jmp_bounds`), `layOK_par2`, `params_par2` (all parameter hypotheses of `probe_credit_pathD` hold with
  `D = 2`). **Not exhibited:** a full process RUN in which the copy is actually active across the jump (so a nonempty
  `Wj` with `jmp > 0` computed from `rateD`), nor joint satisfiability of the run-dependent hypotheses (`hfit`, the
  `GoodV` events, `hint`, `hA`) on a run with an active copy; those would require unfolding P0194's pool process
  (merges, filters, rule (b″)), which these tests do not do.

**Why lifetime-scale widths and ΛM.** With P0150's rates x_j = n·B_j/T, horizon-scale widths (P0219's `MOf`, uniform
`Λb`) charge a copy that lives only in a fine thread x_j·√(T/x_max), about n√T in total, which would destroy the
√(nT) bookkeeping; widths over `[E x, b x)` and the margin actually used are what P0150's per-thread count needs.

**Limitations.** Pathwise only: fits, the two good events, `hint` and `hA` are hypotheses (probabilities: P0203,
P0216; ALG's guarantees: P0212/P0220/P0186 line, not combined). No expectation and no conversion to P0217's `slotT`
(per-round prefix form). The end term `Σ_x rate_end·(MOfW + Bmin)` and `Σ_{Wj} r⁺` are not bounded by counts here
(needs P0171 occupancy and per-thread copy counts). Requires margins `Λ ≥ 0` and rates antitone in the thread index.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0223.Tests.probe_credit_instance (and credit_D, mult_le, card_Wj_le_canon, jmp_bounds)
Problem: Test coverage only: the sole instance has a single thread (D = 1), where no copy can change thread, so W_j is empty, the credit sum is identically 0 and none of the new jump lemmas (jump_unique, jmp_bounds, mult_le, canonT_of_mem_Wj, card_Wj_le_canon) is exercised on a run with an actual jump. A D = 2 instance where a copy coarsens (one jump, with jmp = x_0 − x_1 > 0) would show the grouping and bounds behave as intended. The statements themselves are correct.
Author (round 1): [fixed] Added a two-thread instance par2 (D = 2, Lv = 2, thread 0 restarts every 2 rounds, rates x0 = 1/4 >= x1 = 1/8) to Tests.lean. curT_jump shows a genuine thread change of the copy (thread 1 at round 1, thread 0 at round 2); jump_round_canon gives canonT 2 = 0 (the fact behind canonT_of_mem_Wj); only_jump instantiates jump_unique (round 2 is the only entry into thread 0); rates_jump checks positivity, antitonicity and that the jump value x0 - x1 = 1/8 lies in (0, x0] (the shape of jmp_bounds); params_par2 + layOK_par2 give all parameter hypotheses of probe_credit_pathD with D = 2. This exercises the jump accounting at the CLOCK level. I did not build a full process run with the copy active across the jump (a nonempty Wj computed from rateD): that needs unfolding P0194's pool process through merges, filters and rule (b''). PR.md now says so explicitly.
Reviewer A (round 1): resolved — Tests.lean now has par2 (D = 2, xr 0 = 1/4 ≥ xr 1 = 1/8; checked in the file and the gate report): curT_jump shows a real thread change 1 → 0 at round 2, only_jump instantiates jump_unique, jump_round_canon/canonT_two give the canonT fact behind canonT_of_mem_Wj, rates_jump the jmp_bounds shape. Clock-level coverage; the run-level nonempty Wj is documented as not exhibited. Sufficient for a coverage point on kernel-checked lemmas.
Reviewer B (round 1): resolved — The new D = 2 instance par2 (checked in Tests.lean) shows a genuine thread change: curT goes 1 → 0 at round 2 (curT_jump). It also instantiates jump_unique (only_jump), checks the canonT fact behind canonT_of_mem_Wj (jump_round_canon) and the jmp_bounds shape (rates_jump: x0 − x1 = 1/8 ∈ (0, x0]). Clock-level only, but the author documents that a run-level nonempty Wj is not exhibited. Enough for a coverage point.
Reviewer C (round 1): resolved — Gate report now lists the D = 2 instance par2 with curT_jump (copy's current thread 1 at round 1, 0 at round 2), only_jump (jump_unique instantiated), jump_round_canon/canonT_two, rates_jump (antitone positive rates, jump 1/8 in (0, x0]) and params_par2/layOK_par2 (all parameter hypotheses of probe_credit_pathD with D = 2). The jump accounting is exercised at the clock level; the remaining gap (no run-level nonempty Wj) is a documented limitation, not a defect.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / probe_credit_instance
Problem: The run-dependent hypotheses (hfit, the GoodV events hgS/hgB, hint, hA) are taken as arguments, so the test documents parameter-level non-vacuity only; nothing shows them jointly satisfiable on a run with an active copy (e.g. an all-zero loss sequence with ALG = meta-arm). Documentation/test coverage only.
Author (round 1): [concede] Correct: the run-dependent hypotheses (hfit, hgS, hgB, hint, hA) are not shown jointly satisfiable on a run with an active copy. PR.md's Tests bullet now states this explicitly under 'Not exhibited'. The main statements are unchanged and already list these as hypotheses in the title and Limitations.
Reviewer A (round 1): resolved — Conceded and documented as not exhibited; the run-dependent conditions are explicit hypotheses in the statements, title and limitations, so this is scope, not a defect.
Reviewer B (round 1): resolved — Conceded and documented: PR.md lists joint satisfiability of the run-dependent hypotheses on a run with an active copy as not exhibited. They are hypotheses by design, stated in the title and Limitations.
Reviewer C (round 1): resolved — Conceded and documented: the run-dependent hypotheses are explicit in the statements and the description now lists their joint satisfiability on an active run as not exhibited. Not a defect of the stated lemmas.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / probe_credit_instance; PR.md Tests bullet
Problem: Carried over from step 1: the only instance (parΛ, from P0194's test instance with D = 1) has a single thread, so no rate jump exists, W_j = ∅ and credit_D's left side is identically 0; none of jump_unique, jmp_bounds, mult_le, canonT_of_mem_Wj, card_Wj_le_canon is exercised on an actual jump. PR.md presents the test as 'all parameter hypotheses hold' without saying the credit part is trivial there. A D = 2 instance with one coarsening copy, or one sentence in the description, would fix it. Test coverage/documentation only.
Author (round 1): [fixed] PR.md now states that on parΛ there is one thread (D = 1), so every Wj is empty and the credit part is identically 0 there, and that this instance tests only the probe/window/check half. The new two-thread instance par2 exercises jump_unique (only_jump), the canonT fact of canonT_of_mem_Wj (jump_round_canon), a real thread change (curT_jump) and the jmp_bounds shape (rates_jump), at the clock level; a run-level nonempty Wj is listed as not exhibited.
Reviewer A (round 1): resolved — Per the author, PR.md now states that the D = 1 instance has empty Wj and a trivial credit part, and par2 adds the D = 2 checks (verified in Tests.lean).
Reviewer B (round 1): resolved — Fixed: PR.md now says parΛ (D = 1) has empty Wj and a trivial credit part, and par2 adds clock-level coverage of the jump lemmas.
Reviewer C (round 1): resolved — Same fix as A1 plus the description now says the D = 1 instance has empty Wj and an identically zero credit part.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean / probe_credit_instance
Problem: Carried over from step 1: the run-dependent hypotheses (hfit, hgS, hgB, hint, hA) are arguments, so joint satisfiability on a run with an active copy is not documented. The description does say they remain hypotheses. Minor.
Author (round 1): [concede] Same as A2: joint satisfiability of the run-dependent hypotheses on a run with an active copy is not exhibited; PR.md's Tests bullet now says so under 'Not exhibited'.
Reviewer A (round 1): resolved — Same as A2: documented as not exhibited; hypotheses by design.
Reviewer B (round 1): resolved — Same as A2: conceded and documented under 'Not exhibited'. Hypotheses by design.
Reviewer C (round 1): resolved — Same as A2: documented as not exhibited; the lemmas state these as hypotheses.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0223.Tests.probe_credit_instance
Problem: The only instance has D = 1 (one thread) and one copy. Every active copy is then in thread 0, so no rate ever jumps and every Wj is empty. The credit half of the PR (credit_D, mult_le, jmp_bounds, card_Wj_le_canon, sum_wall_eq) is never exercised on a case with a jump, and the instance shows only that the parameter hypotheses (layout, rates, margins) are satisfiable. An instance with D = 2 and antitone rates xr 0 ≥ xr 1, or at least one where curT changes inside an active window, would document that the jump accounting has content. Coverage point only.
Author (round 1): [fixed] Added the D = 2 instance par2 with antitone rates xr 0 = 1/4 >= xr 1 = 1/8 and a copy whose curT changes from 1 to 0 at round 2 (curT_jump), with jump_unique instantiated (only_jump), the jump value in (0, x0] (rates_jump) and all parameter hypotheses (params_par2, layOK_par2). It is clock-level; a run where the copy is active across the jump is listed in PR.md as not exhibited.
Reviewer A (round 1): resolved — Same fix as A1: par2 gives antitone two-thread rates and a genuine curT change, with the jump lemmas' content instantiated.
Reviewer B (round 1): resolved — My issue. par2 gives a two-thread instance with antitone rates and a real change of curT inside the copy's clock window, with jump_unique, the canonT fact and the jump-size shape instantiated. A run-level nonempty Wj is honestly listed as not exhibited. This settles a coverage point.
Reviewer C (round 1): resolved — par2 (D = 2, xr 0 = 1/4 ≥ xr 1 = 1/8) with a genuine thread change of the copy (curT_jump) is in the gate report; clock-level coverage is adequate for kernel-checked lemmas, run-level nonempty Wj documented as not exhibited.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0223.Tests.probe_credit_instance
Problem: (From step 1.) The only instance has D = 1 and one copy, so no rate ever jumps, every Wj is empty and the credit half (credit_D, mult_le, jmp_bounds, card_Wj_le_canon) contributes nothing on it. PR.md describes the test accurately (parameter hypotheses only). An instance with D = 2 and a thread change inside an active window would document that the jump accounting has content. Coverage suggestion only.
Author (round 1): [fixed] As B1: two-thread instance par2 added (curT_jump, jump_round_canon, only_jump, rates_jump, params_par2, layOK_par2), and PR.md says that parΛ (D = 1) has empty Wj and a trivial credit part.
Reviewer A (round 1): resolved — As B1/A3.
Reviewer B (round 1): resolved — As B1.
Reviewer C (round 1): resolved — As B1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / probe_credit_instance
Problem: The only instance has one thread (D = 1), so no copy ever changes thread: Wj is empty, all jumps vanish, and the credit part of probe_credit_pathD (the new content of CreditD.lean) is trivially 0 there. No test exhibits a thread change (D ≥ 2) with a nonempty Wj, so the credit statements are only shown non-vacuous in the degenerate case. Suggest a D = 2 instance with a copy whose current thread changes (or at least an example of jmp_bounds/mult_le on a nonempty Wj).
Author (round 1): [fixed] Added par2 (D = 2) where the copy's current thread changes inside its window at the clock level (curT_jump: thread 1 at round 1, thread 0 at round 2), with jump_unique (only_jump), the canonT fact (jump_round_canon) and the jmp_bounds shape (rates_jump) checked. A run-level nonempty Wj is not exhibited and PR.md says so.
Reviewer A (round 1): resolved — As A1: clock-level thread-change coverage added (curT_jump, only_jump, jump_round_canon, rates_jump); the run-level gap is documented.
Reviewer B (round 1): resolved — As A1/B1: par2 exercises the thread change and the jump lemmas at the clock level; the run-level limitation is documented.
Reviewer C (round 1): resolved — My issue: the new D = 2 instance exercises the thread change and the jump lemmas' content at the clock level (curT_jump, only_jump, jump_round_canon, rates_jump), and the description states that a run-level nonempty Wj is not exhibited. That answers the coverage concern.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean / probe_credit_instance
Problem: The only instance has one thread (D = 1): no copy changes thread, every Wj is empty and the credit bound (the new content of CreditD.lean) is trivially 0. No test exercises a nonempty Wj (D ≥ 2 with a thread change). Minor coverage gap; the description should say the instance does not exercise the credit term, or add a D = 2 instance.
Author (round 1): [fixed] PR.md now says that the parΛ instance (D = 1) does not exercise the credit term (every Wj empty, credit identically 0), and the new D = 2 instance par2 exercises the jump lemmas at the clock level (see C1).
Reviewer A (round 1): resolved — As A3: the description now says the D = 1 instance does not exercise the credit term, and par2 is added.
Reviewer B (round 1): resolved — PR.md now states that the D = 1 instance does not exercise the credit term, and par2 adds a D = 2 instance.
Reviewer C (round 1): resolved — My issue: the description now states that the D = 1 instance does not exercise the credit term, and par2 adds the two-thread checks.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and match the description. I re-derived the rate facts, monotonicity, jump bounds, multiplicity and jump-count lemmas, and the slack is at P0150's √(nT) scale. All issues were test-coverage or documentation points: they are fixed by the two-thread instance par2 (a clock-level thread change with the jump lemmas instantiated) and by explicit 'not exhibited' statements for the run-level gaps. No evidence of a defect exists.
- Reviewer B: accept — The Lean correctly discharges P0209's window, monotonicity and check hypotheses for P0194's per-thread process. It bounds the rate-jump credit via P0162 with correct jump-size, multiplicity and jump-count arguments. The description matches the declarations and states every remaining hypothesis. All issues were minor test-coverage or documentation points: they are fixed by the two-thread instance par2 (genuine thread change, jump_unique, canonT and jump-size checks, which I read in Tests.lean) and by the description now stating what is not exhibited. No evidence of a defect was raised.
- Reviewer C: accept — The statements are correct and meaningful. They discharge P0209's window, monotonicity and check hypotheses for P0194: windows from P0215, rate = current-thread weight under Fits/LayOK, P0219 checks with lifetime widths and ΛM. They bound the credit via P0162, with jumps grouped by destination thread. The description matches the Lean and states its limitations. The only issues were test-coverage points; they are fixed by the D = 2 instance par2, which is visible in the gate report, and by documentation of what is not exhibited.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands