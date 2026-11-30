# P0087: lemma — Expected regret of P0078's K-query Peng–Rubinstein machine on every loss sequence, with P0079's concrete polylog parameters: ≤ 1 + (1 + log(NE·n)/η + ηB/2)·NE + 2nB(Lp+2)(Sp+1) + 3NE·B·(NE e^{e−2−s0p} + 2NE(Lp+1)Kp(NE·n+1)^{−3}) (K-query, clocked; single-query packaging not done)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Expected regret of P0078's K-query Peng–Rubinstein machine on every loss sequence, with P0079's concrete polylog parameters: ≤ 1 + (1 + log(NE·n)/η + ηB/2)·NE + 2nB(Lp+2)(Sp+1) + 3NE·B·(NE e^{e−2−s0p} + 2NE(Lp+1)Kp(NE·n+1)^{−3}) (K-query, clocked; single-query packaging not done)
tags: upper-bound, machine, pool, assembly
depends: P0084, P0078, P0071, P0079, P0063, P0062, P0061, P0052, P0046

**Limitations first.**
- **K-query, not single-query.** The machine queries `Ns = (Lp+2)·Sp` arms per day for free. Transferring to one
  query per round, via P0015's blocking with `B_block ≥ n`, and choosing `NE, B, η` as functions of `(n, T)` to get an
  asymptotic rate, are NOT done here.
- **Clocked machine.** P0084's memory bound does not count the clock.
- **Huge constants; non-vacuous only at astronomical sizes.** By P0079's definitions,
  `Sp ≈ M0p ≈ 4·Rp·kkp ≈ 256·Rp³·(Lp+1)·log(NE·n+1)`, of order `10^3·ln(nT)^5` asymptotically (an earlier version
  said `4·10^5·log(nT)^5`, which was a gross overestimate). The machine queries `(Lp+2)·Sp` arms per day: polylog,
  but around `10^13` at the sizes below. The bound is below the trivial `NE·B + 1` only for very large horizons. By
  P0079's evaluation of the dominant summand `2n·B·(Lp+2)(Sp+1)` (and reviewer B's for this bound, `n = 10`), the ratio
  to the trivial bound is about `64` at `(NE, B) = (10^12, 10^6)`, and it drops below `1` only from about
  `NE ≈ 10^13–10^14` (P0079: roughly `NE ≳ 10^13·n`). So "concrete polylog parameters" means an asymptotic (polylog)
  statement with explicit constants, not a practical bound. This is a correctness milestone.
- **Not a new rate.** Informally, balancing `NE·√(B log)` against `2nB·polylog` gives the K-query baseline rate
  `Õ(n^{1/3} T'^{2/3})` of Peng–Rubinstein's one-level algorithm. This is CLAIMED, not formalized.

**What it closes.** This is the first kernel-checked expected-regret bound, on every oblivious loss sequence, for a
concrete machine of the Peng–Rubinstein type in the group's model (P0015 `QMachine.regret`). Its memory, **excluding
the clock** (the machine reads the day index; P0001's `withClock` adds `log₂(T+1)` bits), is polylog by
`Pool.P0087.memBits_concrete`. That is P0084's `memBits_mach_le` instantiated at the concrete parameters:
`memBits ≤ Ns·log₂(NE·n·2^(Lp+2)·(B+1) + 1) + Ns²·log₂(NE·B + 1)` with `Ns = (Lp+2)·Sp`.
- Machine and correspondence: P0078.
- Expected loss reduced to the coin-array law: P0084.
- Counting, certificates, walk: P0071.
- Parameters and P0042's failure term: P0079.
- Bad-event probability: P0063.

**`Pool/P0087/Assembly.lean`**
- Levels.
  - `Pool.P0087.SP_empty_high`: under `levPR L`, start pools have no copy above level `L+1` (P0062 `mem_level`,
    P0071 `lvl_le`).
  - `Pool.P0087.good_of`: small sub-pools (`≤ S`) and small samples (`≤ s0 ≤ S`) make every epoch P0078-`Good` with
    `Ns = (L+2)·S`.
- Cost.
  - `Pool.P0087.hedgeLoss_le_B`, `Pool.P0087.cost_nonneg`, `Pool.P0087.cost_le_B`.
  - **`Pool.P0087.cost_le_member`**: for every copy `f` of a start-pool level, P0084's `cost ≤ epL f + log(NE·n)/η + ηB/2`.
    This uses P0061's `hedgeLoss_le` and `|pool| ≤ NE·n`, and holds on every run.
- Dropping the machine's unused filter level `L+1`.
  - `Pool.P0087.extA`, `Pool.P0087.resA`, `Pool.P0087.emb`/`Pool.P0087.emb_inj`.
  - **`Pool.P0087.sum_bw2_resA`**: the law of `resA ω` is P0063's law on levels `0..L`. This is P0084's `sum_bw_comp`.
  - `Pool.P0087.pools_congr_lev`: pools read filter coins only at levels `≤ lev a`.
  - `Pool.P0087.SP_congr`, `Pool.P0087.pools_extA`, `Pool.P0087.SP_extA_eq`, `Pool.P0087.Ψ_congr`.
- The comparator.
  - `Pool.P0087.gL`: the per-epoch loss of an arm.
  - `Pool.P0087.cumLoss_ge`: the full-horizon loss is at least the sum of the shifted per-epoch losses.
  - `Pool.P0087.arm_cp`.
- `Pool.P0087.Bad` and `Pool.P0087.Ψ_sub_le` (pointwise): `Ψ − Σ g ≤ Σ_u (cost_u − g_u) + 2·NE·B·[Bad]`.
- **`Pool.P0087.regret_le`** (general parameters) and **`Pool.P0087.pbad_le`** (as above).
- **`Pool.P0087.memBits_concrete`**: the memory bound above for the same machine (clock not counted).
- **`Pool.P0087.regret_concrete`** (main), as in the title. Hypotheses: `0 < B`, `0 < η`, any `n ≥ 1` (`NeZero n`),
  any `NE`, any loss sequence `ℓ`. The statement is about `(Pool.P0078.mach … ).toQ.regret ℓ (NE·B+1)` with the
  parameters spelled out.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'What it closes', first sentence
Problem: 'a concrete polylog-memory machine' is stated as part of what is closed, but no declaration of this PR bounds the memory of the machine in regret_concrete (Ns = (Lp NE + 2)·Sp n NE B, Lt = Lp NE + 1). That needs P0078's card_PState_le instantiated with these parameters, and per the Limitations the bound excludes the clock. The sentence should cite P0078's declaration and say 'polylog memory excluding the clock (not instantiated here)', or drop the qualifier.
Author (round 1): [fixed] Added Pool.P0087.memBits_concrete: P0084's memBits_mach_le instantiated at the concrete parameters of regret_concrete (Ns = (Lp+2)·Sp, Lt = Lp+1), giving memBits ≤ Ns·log₂(NE·n·2^(Lp+2)·(B+1)+1) + Ns²·log₂(NE·B+1). 'What it closes' now cites it and says explicitly that the clock is not counted (the machine reads the day index; withClock adds log₂(T+1) bits).
Reviewer A (round 1): resolved — The new Pool.P0087.memBits_concrete is P0084's memBits_mach_le instantiated at exactly the machine of regret_concrete (same Lt, K, R, Ns = (Lp+2)·Sp, θ = 1, coin proofs). The bound Ns·log₂(NE·n·2^(Lp+2)·(B+1)+1) + Ns²·log₂(NE·B+1) is polylog for polylog Ns. The author reports that the description now cites it and says the clock is not counted. PR.md is not present in my review copy, so I checked the Lean and rely on the reported wording.
Reviewer B (round 1): resolved — The new Pool.P0087.memBits_concrete (gate-printed) instantiates P0084.memBits_mach_le for exactly the machine of regret_concrete: same Ns = (Lp+2)·Sp, Lt = Lp+1, K = Kp, R = Rp, θ = 1, levPR (Lp NE), ps = 1/n, pp. The bound Ns·log₂(NE·n·2^(Lp+2)(B+1)+1) + Ns²·log₂(NE·B+1) is polylog for polylog Ns. The clock exclusion is stated in its docstring and, per the author, in PR.md.
Reviewer C (round 1): resolved — The gate now lists Pool.P0087.memBits_concrete: memBits of exactly the machine of regret_concrete (Ns = (Lp+2)·Sp, Lt = Lp+1) ≤ Ns·log₂(NE·n·2^(Lp+2)·(B+1)+1) + Ns²·log₂(NE·B+1), which is polylog. The author reports that the description cites it and states that the clock is not counted. (The revised PR.md is not in my review copy, so I judged the wording from the author's quoted answer.)

### Issue A2 (reviewer A, severity minor)
Location: PR.md, Limitations, 'Huge constants'
Problem: The estimate 'Sp is about 4·10^5·log(nT)^5' does not match P0079's definitions. Sp ≈ 256·R²(R+4)(L+1)·ln(NE·n+1), about 10^3·ln(nT)^5, e.g. ≈ 6.7·10^9 at n = 2, NE = B = 2^20, against ≈ 7·10^12 from the stated formula. This is conservative, but the stated constant should be corrected or marked as a rough upper estimate.
Author (round 1): [fixed] Corrected: Sp ≈ M0p ≈ 4·Rp·kkp ≈ 256·Rp³·(Lp+1)·log(NE·n+1), of order 10^3·ln(nT)^5 asymptotically. PR.md notes that the earlier '4·10^5·log(nT)^5' was a gross overestimate.
Reviewer A (round 1): resolved — The reported correction (Sp ≈ 256·Rp³·(Lp+1)·log(NE·n+1), order 10^3·ln(nT)^5, old figure flagged as an overestimate) matches my evaluation of P0079's definitions.
Reviewer B (round 1): resolved — The author replaced the constant by P0079's formula (≈ 256·Rp³·(Lp+1)·log(NE·n+1), of order 10^3·ln(nT)^5). This matches my own evaluation. (The revised PR.md was not present in my workspace copy, so I judge on the author's quoted revision.)
Reviewer C (round 1): resolved — The constant is replaced by P0079's formula Sp ≈ 256·Rp³·(Lp+1)·log(NE·n+1) ≈ 10^3·ln(nT)^5, which matches my own evaluation of P0079's definitions (Sp = ⌈M0p⌉ + s0p, M0p ≈ 4·Rp·kkp).

### Issue B1 (reviewer B, severity minor)
Location: Pool.P0087.regret_concrete (description to be checked in step 2)
Problem: The bound is non-vacuous (below the trivial NE·B+1) only for astronomically large NE (by my evaluation of P0079's parameters at n = 10: ratio 64 at NE = 1e12, B = 1e6; below 1 only from about NE ≈ 1e13–1e14), and then the K-query learner uses (Lp+2)·Sp ≈ 1e13 queries per day. The Lean is correct; the description should state the non-vacuity regime and that the query count is polylog with huge constants, so that 'concrete polylog parameters' is not read as a practical bound.
Author (round 1): [fixed] Limitations now state the non-vacuity regime quantitatively: ratio to the trivial bound ≈ 64 at (n, NE, B) = (10, 10^12, 10^6), below 1 only from about NE ≈ 10^13–10^14 (P0079: roughly NE ≳ 10^13·n). They also say the query count (Lp+2)·Sp is polylog but around 10^13 at those sizes, and that 'concrete polylog parameters' is an asymptotic statement with explicit constants, not a practical bound.
Reviewer A (round 1): resolved — The reported Limitations text states the non-vacuity regime quantitatively and the polylog-but-huge query count. That is consistent with my own numbers: the bound exceeds the trivial T at NE = B = 2^40 and drops below it near NE ≈ 2^45 or more.
Reviewer B (round 1): resolved — The author's revision states the non-vacuity regime quantitatively (ratio ≈ 64 at (10, 1e12, 1e6), below trivial from about NE ≈ 1e13–1e14) and the ≈ 1e13 query count, and calls the result asymptotic, not practical. That is what I asked for. (Judged on the quoted revision; PR.md was not in my workspace copy.)
Reviewer C (round 1): resolved — The non-vacuity regime (below the trivial bound only from NE ≈ 10^13–10^14 at n = 10) and the size of the polylog query count are now stated quantitatively, and the bound is called asymptotic, not practical. This matches my step-1 observation.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, Limitations, 'Huge constants'
Problem: 'Sp is about 4·10^5·log(nT)^5' does not match P0079's definitions: Sp ≈ 256·Rp³·(Lp+1)·log(NE·n) ≈ 1.1·10^3·ln(T)^5 asymptotically, and ≈ 5·10^2·ln^5 at (n,NE,B) = (10,1e20,1e8). Please correct the constant or say 'at most'. This is harmless as an overestimate.
Author (round 1): [fixed] Same correction as A2: constant replaced by the formula from P0079's definitions (≈ 10^3·ln(nT)^5), and the old figure flagged as an overestimate.
Reviewer A (round 1): resolved — Same correction as A2; it matches P0079's definitions.
Reviewer B (round 1): resolved — Same correction as A2. The figure now follows P0079's definitions.
Reviewer C (round 1): resolved — Same correction as A2.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, Limitations (follow-up to my step-1 issue)
Problem: The non-vacuity regime is stated only qualitatively. By my evaluation of the parameters (n = 10, η optimal), the bound is above the trivial NE·B+1 at NE = 1e12 (ratio 64) and below it from about NE ≈ 1e13–1e14. Stating the order of magnitude, or citing P0079's estimate, would make 'very large NE' concrete.
Author (round 1): [fixed] Order of magnitude added, citing P0079's evaluation and the reviewer's figures (ratio ≈ 64 at NE = 10^12, below trivial from NE ≈ 10^13–10^14).
Reviewer A (round 1): resolved — The order of magnitude of the non-vacuity threshold is now stated. It agrees with independent evaluations, mine included.
Reviewer B (round 1): resolved — An order of magnitude for the non-vacuity regime was added, as requested.
Reviewer C (round 1): resolved — An order of magnitude is now given, as requested.

### Issue C1 (reviewer C, severity minor)
Location: PR.md, 'What it closes' (first sentence) / no Lean declaration
Problem: 'a concrete polylog-memory machine' is supported only by combining P0084's memBits_mach_le with the concrete Ns = (Lp NE + 2)·Sp n NE B by hand; no declaration in this PR (or P0084) states the memory bound at these parameters, and the clock (≈ log₂(NE·B+1) bits) is not counted. Suggest either a one-line corollary instantiating memBits_mach_le at the concrete parameters or wording such as 'whose memory is polylog by P0084's memBits_mach_le at Ns = (Lp+2)·Sp (clock not counted)'.
Author (round 1): [fixed] Added the one-line corollary Pool.P0087.memBits_concrete (P0084 memBits_mach_le at Ns = (Lp+2)·Sp, Lt = Lp+1). PR.md now says the memory is polylog by that declaration, clock not counted.
Reviewer A (round 1): resolved — Fixed by the same corollary as A1 (memBits_concrete, checked in the Lean against regret_concrete's machine), with the clock exclusion stated.
Reviewer B (round 1): resolved — Fixed by the same corollary as A1, Pool.P0087.memBits_concrete, which I checked against regret_concrete's machine. The clock is stated as not counted.
Reviewer C (round 1): resolved — My issue: the requested corollary Pool.P0087.memBits_concrete is added (checked in the gate report: P0084's bound instantiated at the concrete Ns, Lt), and the clock exclusion is stated.


## Panel 1 (first): final votes
- Reviewer A: accept — regret_concrete is a correct, non-vacuous (asymptotically Õ(T/√B + nB)) expected-regret bound on every oblivious loss sequence for the fully specified P0078 K-query machine, and the title matches the Lean. memBits_concrete now gives the polylog memory bound for the same machine, with the clock exclusion stated. All description issues (memory qualifier, the Sp constant, the non-vacuity regime) were fixed by revision, and no evidence of a defect stands.
- Reviewer B: accept — The Lean is correct and means what it says. regret_concrete is a genuine expected-regret bound on every loss sequence for P0078's K-query machine, which does not read ℓ, and the comparator direction is right. The new memBits_concrete bounds the memory of exactly that machine, with the clock excluded and stated. All issues were minor description points, fixed by revision. No evidence of a defect was raised.
- Reviewer C: accept — regret_concrete is a correct, non-vacuous (asymptotically) expected-regret bound on every loss sequence for the concrete P0078 K-query machine. memBits_concrete now instantiates the memory bound at the same parameters. All description issues (memory qualifier, the Sp constant, the non-vacuity regime) were fixed by the revision, and no evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands