# P0130: lemma — Sleeping experts with one learning rate per specialist (fixed-rate ML-Prod): pathwise per-specialist regret log(Q/q_i)/η_i + 2η_i·Σ(alg−c_i)², and with one rate per dyadic level an interval regret ≤ (2L+1)·3M(√(Λ·|I|)+Λ) on every interval [u,v) (losses in [0,M]); NOT sufficient for P0127's O3 with IX losses (its second-order term is the comparator's, not the learner's local norm)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Sleeping experts with one learning rate per specialist (fixed-rate ML-Prod): pathwise per-specialist regret log(Q/q_i)/η_i + 2η_i·Σ(alg−c_i)², and with one rate per dyadic level an interval regret ≤ (2L+1)·3M(√(Λ·|I|)+Λ) on every interval [u,v) (losses in [0,M]); NOT sufficient for P0127's O3 with IX losses (its second-order term is the comparator's, not the learner's local norm)
tags: learner, interval-regret, upper-bound
depends: P0054

**Limitations first.**
- **Deterministic, losses in `[0, M]`, rates `η_i ≤ 1/(2M)`.** With importance-weighted losses up to `1/γ`, take
  `M = 1/γ`. All rates are then capped at `γ/2`, and the range-based corollary `mr_interval_sqrt` gives only
  `Õ(√|I|/γ)`.
- **The second-order term is the comparator's own `Σ(alg − c_i)²`, not the learner-weighted local norm
  `Σ_t Σ_j p_t(j)·c_t(j)²` of EXP3-type analyses (P0054's `algVar`).** With importance-weighted estimates, its
  expectation for comparator `i` is about `Σ_t 1/p_t(i)`, which is small only if `i` is played often. So for P0127's
  O3 (IX losses, comparators that may be rarely played) this learner is **not** sufficient by itself. It handles
  exact or bounded losses, and comparators whose play probability is bounded below. An earlier version of this
  description called it a candidate for O3; that is withdrawn.
- **The corollary is range-based (reviewer C).** `mr_interval_sqrt` bounds each piece's second-order term by its
  worst case `M²·2^k`. So it does not exploit the variance form of `mr_regret` (no small-loss adaptivity). The
  factor `(2L+1)` multiplies `√(Λ|I|)` although the piece lengths are geometric: a sharper `O(M√(Λ|I|))` is
  available and is not proved here. The claim is exactly `(2L+1)·3M(√(Λ(v−u)) + Λ)`.
- **Not a machine.** The weights are real numbers. Finite precision (as P0096/P0102 did for P0089) is not done.
- It is not connected to any design (P0108/P0127), probe channel or walk.

**What it is.** The single-η sleeping Hedge of P0054/P0089 pays `log N/η` per interval whatever the interval's length.
Here each specialist has its own rate, and the Prod potential conserves the total weight exactly. That gives a short
pathwise proof. With one rate per dyadic level, the bound on every interval scales with `√|I|`, with no rate tuned to
the horizon.

**`Pool/P0130/MultiRate.lean`**
- `Pool.P0130.mrW` (weights), `Pool.P0130.mrAlg` (the learner's loss) and `Pool.P0130.mrProb` (its play law over
  awake specialists). `den` and `num` are the normalisers.
- The play law (reviewers A, B, C):
  - `Pool.P0130.mrProb_nonneg`;
  - `Pool.P0130.sum_mrProb`: `Σ_i mrProb t i = 1` when some specialist is awake at `t`;
  - `Pool.P0130.mrAlg_eq_sum`: `mrAlg t = Σ_i mrProb t i · c t i`.

  So `mrAlg` is the expected loss of playing a specialist drawn from `mrProb`.
- `Pool.P0130.log_one_add_ge`: `log(1+x) ≥ x − 2x²` for `x ≥ −1/2`.
- `Pool.P0130.mrW_pos` (weights stay positive under `η_i M ≤ 1/2`) and `Pool.P0130.mrAlg_mem` (`alg ∈ [0, M]`).
- **`Pool.P0130.sum_mrW`**: `Σ_i w_t(i) = Σ_i q_i` for every `t`.
- **`Pool.P0130.mr_regret`**: for every `T` and `i`,
  `Σ_{t<T, i awake}(alg_t − c_t(i)) ≤ log(Q/q_i)/η_i + 2η_i Σ_{t<T, i awake}(alg_t − c_t(i))²`.
- **`Pool.P0130.mr_interval_le`**: under P0054's hypotheses (each piece of `dec L u v` has a specialist awake
  exactly on it, among rounds `< T`, with the comparator's loss there), the regret on `[u, v)` is at most the sum over
  pieces of `Λ/η_p + 2η_p Σ_{piece}(alg − g)²`.
- `Pool.P0130.lvRate`, `Pool.P0130.lvRate_pos`, `Pool.P0130.lvRate_mul_le`, and `Pool.P0130.piece_le`
  (`Λ/η_k + 2η_k M²2^k ≤ 3M(√(Λ2^k) + Λ)`).
- **`Pool.P0130.mr_interval_sqrt`**: if the pieces' specialists have rates `lvRate M Λ p.2`, the regret on `[u, v)`
  is `≤ (2L+1)·3M(√(Λ(v−u)) + Λ)`.

**Tests** (`Pool/P0130/Tests.lean`).
- Positive control (level 0): `mr_interval_sqrt` on P0054's two-specialist instance, with every hypothesis
  discharged.
- **Positive control with mixed levels (reviewer A)**: the specialists are the four blocks of
  `dec 3 1 7 = [(1,0), (2,1), (4,1), (6,0)]`, each awake exactly on its block, with its level's rate
  `lvRate 1 (log 4) k`. Every hypothesis of `mr_interval_sqrt` is discharged. A second example shows that the two
  levels get different rates (`lvRate 1 (log 4) 1 < lvRate 1 (log 4) 0 = 1/2`). So the per-level mechanism is
  exercised.
- The learner's loss is the `η w`-weighted average (computed: `1/3`).
- Negative control: without the rate cap a weight becomes negative (`w_1(0) = −1/2` at rates `3`). So `η_i M ≤ 1/2`
  is needed.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: The positive control uses dec 1 0 2 = [(0,0),(1,0)]: all pieces are level 0 and share one rate, so the length-adaptive mechanism (different lvRate per level) is never instantiated. A test with mixed levels (e.g. dec 3 1 7 = [(1,0),(2,1),(4,1),(6,0)], specialists = dyadic blocks) would document the main claim's hypotheses jointly in the intended regime.
Author (round 1): [fixed] Added a positive control with mixed levels in Tests.lean. The specialists are the four blocks of dec 3 1 7 = [(1,0),(2,1),(4,1),(6,0)], each awake exactly on its block, with its level's rate lvRate 1 (log 4) k. Every hypothesis of mr_interval_sqrt is discharged. A second example proves that the two levels get different rates: lvRate 1 (log 4) 1 < lvRate 1 (log 4) 0 = 1/2.
Reviewer A (round 1): resolved — Tests.lean now instantiates mr_interval_sqrt on the four blocks of dec 3 1 7 = [(1,0),(2,1),(4,1),(6,0)] (proved by rfl in the test), with per-level rates lvRate 1 (log 4) k, discharging every hypothesis; a separate example shows the two levels' rates differ (lvRate 1 (log 4) 1 < lvRate 1 (log 4) 0 = 1/2). The gate build passed.
Reviewer B (round 1): resolved — Tests.lean now instantiates mr_interval_sqrt on dec 3 1 7 with four dyadic-block specialists at their own level rates, all hypotheses discharged (gate builds), plus a check that the level-1 and level-0 rates differ.
Reviewer C (round 1): resolved — Tests.lean now has a positive control on dec 3 1 7 (pieces at levels 0 and 1) with per-level lvRate rates, discharging every hypothesis of mr_interval_sqrt, plus a check that the two level rates differ.

### Issue A2 (reviewer A, severity minor)
Location: MultiRate.lean / Pool.P0130.mrProb, mrAlg docstring
Problem: mrProb is defined but no declaration relates it to mrAlg; the docstring's claim that mrAlg is the loss of 'drawing an awake specialist with probability η_j w_j/Σηw' is unproved here (it is true: I compiled mrAlg t = Σ_i mrProb t i · c t i and Σ_i mrProb = 1 when den ≠ 0 in a scratch file). Downstream users needing the play law should get this lemma; at least the docstring should say it is not stated as a lemma.
Author (round 1): [fixed] Added Pool.P0130.mrProb_nonneg, Pool.P0130.sum_mrProb (Σ_i mrProb t i = 1 when some specialist is awake) and Pool.P0130.mrAlg_eq_sum (mrAlg t = Σ_i mrProb t i · c t i). The mrProb docstring points to them, and PR.md lists them.
Reviewer A (round 1): resolved — mrAlg_eq_sum (mrAlg t = Σ mrProb t i · c t i), sum_mrProb (= 1 when some specialist is awake) and mrProb_nonneg are now in MultiRate.lean, with the gate-printed statements as described.
Reviewer B (round 1): resolved — mrAlg_eq_sum (mrAlg t = sum_i mrProb t i * c t i, unconditional, correct also when no specialist is awake since both sides are 0), sum_mrProb (sums to 1 when some specialist is awake) and mrProb_nonneg are added; I read the statements in the gate report.
Reviewer C (round 1): resolved — mrAlg_eq_sum (unconditional; both sides are 0 when no specialist is awake), sum_mrProb (with the needed awake hypothesis) and mrProb_nonneg are in MultiRate.lean, and I read their proofs.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean (carried over from step 1)
Problem: The positive control exercises only level-0 pieces with a single shared rate; the per-level rates of mr_interval_sqrt are never instantiated jointly (e.g. dec 3 1 7 = [(1,0),(2,1),(4,1),(6,0)] with specialists = dyadic blocks). Documentation only: the hypotheses are evidently satisfiable there.
Author (round 1): [fixed] Same as A1: the mixed-level test exercises distinct per-level rates jointly with all hypotheses of mr_interval_sqrt.
Reviewer A (round 1): resolved — Same fix as A1 (mixed-level positive control).
Reviewer B (round 1): resolved — Same as A1: mixed-level positive control added.
Reviewer C (round 1): resolved — Same fix as A1: the mixed-level test.

### Issue A4 (reviewer A, severity minor)
Location: PR.md 'mrW, mrAlg and mrProb are the algorithm' / mrAlg docstring (carried over from step 1)
Problem: No declaration relates mrProb to mrAlg (mrAlg = Σ mrProb·c, Σ mrProb = 1 when den ≠ 0). It is true (I compiled both in a scratch file), but users who need the play law should get it as a lemma, or the text should say it is not stated.
Author (round 1): [fixed] Same as A2: the three play-law lemmas are added and stated in PR.md.
Reviewer A (round 1): resolved — Same fix as A2; mrProb is now linked to mrAlg by kernel-checked lemmas.
Reviewer B (round 1): resolved — Same as A2: the play-law lemmas are added and listed.
Reviewer C (round 1): resolved — Same fix as A2: the play-law lemmas are stated and proved.

### Issue B1 (reviewer B, severity minor)
Location: MultiRate.lean / Pool.P0130.mrProb
Problem: mrProb (the play law the docstrings say the learner draws from) is defined but no declaration connects it to mrAlg or shows it is nonnegative and sums to 1 on rounds with an awake specialist. The regret theorems are about mrAlg (the eta*w-weighted average), which is correct, but any description claiming a bound for a learner that plays mrProb relies on an unstated (easy) identity mrAlg t = sum_i mrProb t i * c t i.
Author (round 1): [fixed] mrProb_nonneg, sum_mrProb (on rounds with an awake specialist) and mrAlg_eq_sum now connect the play law to mrAlg, so the regret bounds are bounds for the learner that plays mrProb.
Reviewer A (round 1): resolved — mrProb_nonneg, sum_mrProb and mrAlg_eq_sum connect the play law to mrAlg; the regret bounds are therefore bounds for a learner playing mrProb.
Reviewer B (round 1): resolved — My issue: mrProb_nonneg, sum_mrProb and mrAlg_eq_sum connect the play law to mrAlg, so the regret bounds are bounds for the learner playing mrProb.
Reviewer C (round 1): resolved — The three play-law lemmas connect mrProb to mrAlg, so the regret bounds hold for the learner that plays mrProb.

### Issue B2 (reviewer B, severity minor)
Location: PR.md, MultiRate.lean / Pool.P0130.mrProb
Problem: PR.md lists mrProb as part of 'the algorithm', but no declaration relates mrProb to mrAlg (mrAlg t = sum_i mrProb t i * c t i) or shows mrProb is a probability law on awake specialists. The bounds are for mrAlg; either add the identity or say that mrProb is only a descriptive definition.
Author (round 1): [fixed] Same as B1. PR.md now lists the play-law lemmas and says that mrAlg is the expected loss of playing a specialist drawn from mrProb (mrAlg_eq_sum).
Reviewer A (round 1): resolved — Same lemmas; the description can now truthfully call mrProb the play law.
Reviewer B (round 1): resolved — Same as B1; the description now states mrAlg is the expected loss under mrProb, which mrAlg_eq_sum proves.
Reviewer C (round 1): resolved — Same as B1. The description's claim that mrAlg is the expected loss under mrProb is now backed by mrAlg_eq_sum.

### Issue C1 (reviewer C, severity minor)
Location: MultiRate.lean / Pool.P0130.mrProb, docstring of Pool.P0130.mrAlg
Problem: The docstring interprets mrAlg as the expected loss of a learner that draws an awake specialist with probability eta_j w_j / sum eta w, and mrProb is defined for that purpose, but no declaration connects them: there is no lemma mrAlg t = sum_i mrProb t i * c t i, nor sum_i mrProb t i = 1 (when some specialist is awake), nor mrProb >= 0. mrProb is dead code. A downstream machine/learner hypothesis (e.g. P0086-style hA for a played distribution) needs exactly this link. Easy to add.
Author (round 1): [fixed] Added mrAlg_eq_sum, sum_mrProb and mrProb_nonneg. mrProb is no longer dead code: it is the play law, linked to mrAlg.
Reviewer A (round 1): resolved — mrProb is no longer dead code: the three play-law lemmas are present and correctly stated (sum_mrProb has the needed awake hypothesis).
Reviewer B (round 1): resolved — Same lemmas; mrProb is no longer dead code.
Reviewer C (round 1): resolved — My issue. mrProb is no longer dead code: mrAlg_eq_sum, sum_mrProb and mrProb_nonneg give exactly the missing link.

### Issue C2 (reviewer C, severity minor)
Location: MultiRate.lean / Pool.P0130.mr_interval_sqrt
Problem: Not a defect, a scope remark: the bound uses the worst-case V <= M^2 * 2^k on each piece, so the second-order term of mr_regret is not exploited (no small-loss/variance adaptivity), and the factor (2L+1) multiplies sqrt(Lambda |I|) although the dyadic piece lengths are geometric (a sharper O(M sqrt(Lambda |I|)) without the L factor is available). Fine if the description does not claim more than (2L+1) * 3M (sqrt(Lambda |I|) + Lambda).
Author (round 1): [concede] Correct, and now stated in the limitations. The corollary is range-based (worst case M²·2^k per piece), with no small-loss or variance adaptivity, and the (2L+1) factor is not sharpened by the geometric sum. The claim is exactly (2L+1)·3M(√(Λ(v−u)) + Λ). I also narrowed the description further. The second-order term of mr_regret is the comparator's own Σ(alg − c_i)², not the learner-weighted local norm, so with IX estimates its expectation is about Σ 1/p_t(i). The title therefore no longer calls the learner a candidate for P0127's O3; it says it is NOT sufficient for O3 with IX losses.
Reviewer A (round 1): resolved — Scope remark conceded: the limitations now state the range-based per-piece bound and the unsharpened (2L+1) factor, and the title was narrowed to say the learner is NOT sufficient for P0127's O3 with IX losses (the second-order term is the comparator's, not a local norm). The claim matches mr_interval_sqrt exactly.
Reviewer B (round 1): resolved — Conceded and scoped: the limitations state the range-based worst case per piece and the unsharpened (2L+1) factor, and the title was narrowed (explicitly NOT sufficient for P0127's O3 with IX losses, since the second-order term is the comparator's Σ(alg − c_i)², not a learner-weighted local norm). The Lean claim is exactly (2L+1)·3M(√(Λ(v−u))+Λ).
Reviewer C (round 1): resolved — My scope remark. It is conceded and now stated in the limitations, and the title was narrowed so that it no longer claims sufficiency for P0127's O3. The stated bound matches mr_interval_sqrt exactly.

### Issue C3 (reviewer C, severity minor)
Location: PR.md ('mrW, mrAlg and mrProb are the algorithm') / Pool.P0130.mrProb
Problem: mrProb is presented as part of the algorithm (the play distribution), but no lemma links it to mrAlg (mrAlg t = sum_i mrProb t i * c t i), nor shows sum_i mrProb t i = 1 when some specialist is awake or mrProb >= 0. The interpretation of mrAlg as a randomized learner's expected loss is therefore not supported by any declaration. Either add these short lemmas or state in the description that the link is not proved.
Author (round 1): [fixed] Same as C1: the link is proved (mrAlg_eq_sum, sum_mrProb, mrProb_nonneg), and PR.md lists it.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1: the link is proved and listed in PR.md.
Reviewer C (round 1): resolved — Same as C1: the link is proved and listed.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves sleeping ML-Prod with per-specialist rates: exact weight conservation, the pathwise per-specialist bound log(Q/q_i)/η_i + 2η_i Σ(alg−c_i)², and with per-level rates the interval regret (2L+1)·3M(√(Λ|I|)+Λ) on every interval, rates independent of T. The revision links the play law mrProb to mrAlg by kernel-checked lemmas and adds a mixed-level positive control; the description and title are scoped exactly (range-based corollary, not sufficient for P0127's O3 with IX losses). No defect remains.
- Reviewer B: accept — The Lean proves fixed-rate ML-Prod with per-specialist rates: exact weight conservation, a pathwise second-order per-specialist regret, a dyadic interval bound and the level-rate corollary (2L+1)·3M(√(Λ(v−u))+Λ). The revision links the play law to mrAlg (mrAlg_eq_sum, sum_mrProb, mrProb_nonneg) and adds a mixed-level positive control. The narrowed title and limitations match the statements. No defect remains.
- Reviewer C: accept — The definitions are fixed-rate ML-Prod for sleeping experts, and the per-specialist and length-adaptive interval bounds are correct and non-vacuous, with positive tests at mixed levels and a negative control. All issues were fixed or conceded and scoped: the play-law lemmas link mrProb to mrAlg, and the title and limitations now match the stated bound and disclaim sufficiency for P0127's O3.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands