# P0209: lemma — Probing term of P0194's per-thread Design Z process at thread-dependent rates, pathwise (the multi-rate analogue of P0196): Σ_{u<T} Σ_s x_{thread s}(slotVal_s − bPol) = Σ_u Σ_x rate_x(u)(ℓ_u(x) − bPol_u) exactly, and ≤ Σ_x [rate_x(b x − 1)·(M x + Bmin) + Σ (rate jump)·(lead over BASE)⁺] when each copy's rate vanishes outside [E x, b x), is nondecreasing on it, and its true gap since entry is ≤ M x at the (b″) check boundaries; the credit term is P0154/P0162's input

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Probing term of P0194's per-thread Design Z process at thread-dependent rates, pathwise (the multi-rate analogue of P0196): Σ_{u<T} Σ_s x_{thread s}(slotVal_s − bPol) = Σ_u Σ_x rate_x(u)(ℓ_u(x) − bPol_u) exactly, and ≤ Σ_x [rate_x(b x − 1)·(M x + Bmin) + Σ (rate jump)·(lead over BASE)⁺] when each copy's rate vanishes outside [E x, b x), is nondecreasing on it, and its true gap since entry is ≤ M x at the (b″) check boundaries; the credit term is P0154/P0162's input
tags: probes, rates, upper-bound, credit
depends: P0194, P0196, P0154, P0175, P0150

**Limitations first.**
- Pathwise and deterministic. Three things are hypotheses, not derived for P0194's run:
  - the window `[E x, b x)` outside which a copy has no slot (cf. P0198 for P0181);
  - the rate's monotonicity on the window (placement in the CURRENT thread, rates nondecreasing toward coarser
    threads, at most one slot per member);
  - the check bound (rule (b″) did not fire, plus P0203's slot concentration and B̂'s concentration). The "rule did
    not fire" step is P0196's `estGap_lt` for P0181. The P0194 analogue (via dzRun's retirement set) is not done
    here.
- The credit term is left as is. Bounding it against ALG's interval guarantees is P0154/P0162's job (CLAIMED to
  compose).

**Why.** P0196 bounds the probing term only for one-slot, uniform-rate layouts of P0181's process. Its review notes
that "a multi-slot / thread-rate version (P0150's actual design) is still open". The √(nT) route needs P0194's
per-thread rates (P0150 §1). Those rates jump when a member is inherited into a coarser thread, so the probing cost
is no longer rate × gap. P0150 §3's Abel form splits it into the final rate × final gap plus credits at the jumps.

**Proved** (`Pool/P0209/ProbeD.lean`).
- `Pool.P0209.member_rate_le`: let r, g : ℕ → ℝ with g ≤ 1, r ≥ 0, r nondecreasing on [a, b), and
  `Σ_{[a,m)} g ≤ M` at every check boundary m (Bmin | m, a < m < b), with M ≥ 0. Then
  `Σ_{[a,b)} r·g ≤ r(b−1)·(M + Bmin) + Σ_{t∈[a+1,b)} (r t − r(t−1))·max 0 (−isum g a t)`.
  This is P0154's `abel_le` plus P0196's `sum_le_of_checks`.
- `Pool.P0209.rateD ω u x`: the total probe rate of x at round u. It is `Σ_s P.xr s.1` over the slots s with
  `occAtS u s = some x`.
- `Pool.P0209.sum_probeD_eq` (exact, no hypotheses): `Σ_s xr(s.1)·(slotVal u s − bPol u) =
  Σ_x rateD u x · (ℓr u x − bPol u)`.
- `Pool.P0209.probe_totalD_le`: assume `0 < Bmin`, `xr ≥ 0`, `rateD u x = 0` for every copy x and u < T outside
  [E x, b x), and, for every copy x that enters BEFORE the horizon (`E x < T`):
  - `E x ≤ b x ≤ T`;
  - rateD nondecreasing on the window;
  - `Σ_{[E x, m)} (ℓr t x − bPol t) ≤ M x` (with `M x ≥ 0`) at the check boundaries inside the window.

  Copies with `E x ≥ T` need nothing more (their rate is 0 before T by the vanishing hypothesis), so the lemma
  applies at every prefix horizon. (Revision 1: the window conditions used to be required for ALL copies, which made
  them unsatisfiable when a copy enters after T.)

  Then `Σ_{u<T} Σ_s xr(s.1)·(slotVal − bPol) ≤ Σ_{x : E x < T} (rateD (b x − 1) x · (M x + Bmin) + credit_x)`, where
  `credit_x = Σ_{t∈[E x+1, b x)} (rateD t x − rateD (t−1) x)·max 0 (−isum (ℓr · x − bPol ·) (E x) t)`.

**Tests** (`Pool/P0209/Tests.lean`).
- `inst3`: rate 0, 1, 1 and gaps −1, 1, 1. The bound 2 = 1 + credit 1 is attained (`lhs3`).
- Negative control `credit_needed3`: the cost 2 exceeds the final-rate term 1, so the credit term is necessary.
- `rate_par`: on P0194's test instance, rateD at round 0 is the slot weight 1/2.
- `total_T1`: `probe_totalD_le` instantiated on P0194's test instance at T = 1 (window [0, 1), M = 0). The probing term
  is ≤ 1/2.
- `total_T2_retire`: a nontrivial window at T = 2. If round 0 is a slot round, rule (b″) retires the copy at round 1
  (P0194's `retire_fires`). Its rate is then 0 at round 1 (`rate_retired`), so the window is [0, 1) ⊊ [0, 2), and
  the probing term over two rounds is ≤ 1/2.
  - This exercises the vanishing hypothesis through the process.
  - It does NOT exercise a rate jump at the process level. The rate jump and its credit are shown only on the abstract
    `member_rate_le` (`inst3`, `credit_needed3`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Evidence/Vacuous.lean still compiles, but it now states a fact about the old all-copies hypotheses. The current probe_totalD_le requires E x ≤ b x ≤ T only for copies with E x < T, so the evidence no longer shows that its hypotheses are unsatisfiable. No defect remains.
Location: ProbeD.lean / probe_totalD_le (hypotheses hEb, hbT)
Problem: hEb : ∀ x, E x ≤ b x and hbT : ∀ x, b x ≤ T quantify over ALL copies, so they imply E x ≤ T for every copy. If any copy of ι enters after the horizon T (e.g. any prefix horizon T below the largest entry time), the hypotheses cannot hold for any b and the theorem says nothing. The proof only needs the window conditions for copies with E x < T (others have rate 0 on [0,T) by hout). Fix: require hEb/hbT/hmono/hcheck only for copies with E x < T, or for copies active before T.
Evidence Evidence/Vacuous.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.window_unsat
import Pool.P0209.ProbeD

open Pool.P0194

/-- Whenever some copy enters after the horizon `T` (`T < E x`), the window hypotheses `hEb` and `hbT` of
`Pool.P0209.probe_totalD_le` (together with `hout`, stated with `rateD`) cannot all hold, for any choice of `b`. -/
theorem Ev.window_unsat {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : Pool.P0001.LossSeq n)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (ω : ℕ → RC P) (T : ℕ) (x0 : ι) (hx0 : T < P.E x0) :
    ¬ ∃ b : ι → ℕ, (∀ x, P.E x ≤ b x) ∧ (∀ x, b x ≤ T) ∧
      (∀ x u, u < T → (u < P.E x ∨ b x ≤ u) → Pool.P0209.rateD P ℓ ωs φ ω u x = 0) := by
  rintro ⟨b, hEb, hbT, -⟩
  have := hEb x0; have := hbT x0; omega

```
Author (round 1): [fixed] probe_totalD_le now requires the window conditions (M x ≥ 0, E x ≤ b x, b x ≤ T, monotonicity, checks) only for copies with E x < T. The vanishing hypothesis hout is unchanged; for a copy with E x ≥ T it already forces rate 0 on [0,T). The right-hand side now sums over {x | E x < T}. The proof splits off late copies, whose left-hand terms are 0. So the lemma applies at every prefix horizon, and Ev.window_unsat no longer concerns the hypotheses.
Reviewer A (round 1): resolved — Revision restricts M ≥ 0, E x ≤ b x ≤ T, monotonicity and checks to copies with E x < T, and the right-hand sum is over those copies (gate statement). Copies entering at or after T only need hout, which the real process satisfies (no slot before entry). My Ev.window_unsat no longer targets the hypotheses.
Reviewer B (round 1): resolved — In the current gate statement the window hypotheses (M x ≥ 0, E x ≤ b x, b x ≤ T, monotonicity, checks) are required only for copies with E x < T, and the right side sums over {x | E x < T}. Ev.window_unsat's unrestricted ∀ x, E x ≤ b x ∧ b x ≤ T is no longer a hypothesis, so the lemma applies at prefix horizons. For late copies hout forces rate 0 on [0,T), which is consistent (they are not in the pools before entry).
Reviewer C (round 1): resolved — The gate report shows the window, monotonicity, check and M ≥ 0 hypotheses now quantified only over copies with E x < T, and the right-hand sum filtered to {x | E x < T}. A copy entering at or after T only needs hout, which it can satisfy (rate 0 on [0,T)). So Ev.window_unsat no longer applies, and the lemma works at every prefix horizon.

### Issue A2 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same reason as A1: the evidence targets the pre-revision hypotheses, which the current statement no longer has.
Location: ProbeD.lean / probe_totalD_le; PR.md 'Proved' bullet
Problem: As in step 1: requiring E x ≤ b x ≤ T for EVERY copy makes the hypotheses unsatisfiable as soon as some copy enters after T (Evidence/Vacuous.lean), so the lemma cannot be applied at prefix horizons below the largest entry time. The proof only needs the conditions for copies with E x < T. Recommended: restrict hEb/hbT/hmono/hcheck to copies with E x < T (or ever-active before T), or state this scope in the limitations. Not a wrong claim: the hypothesis is written out in the description.
Evidence Evidence/Vacuous.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.window_unsat
import Pool.P0209.ProbeD

open Pool.P0194

/-- Whenever some copy enters after the horizon `T` (`T < E x`), the window hypotheses `hEb` and `hbT` of
`Pool.P0209.probe_totalD_le` (together with `hout`, stated with `rateD`) cannot all hold, for any choice of `b`. -/
theorem Ev.window_unsat {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (P : ParD n ι) (ℓ : Pool.P0001.LossSeq n)
    (ωs : ι → Bool) (φ : ℕ → ℕ → ℕ → Fin P.K → ι → Bool) (ω : ℕ → RC P) (T : ℕ) (x0 : ι) (hx0 : T < P.E x0) :
    ¬ ∃ b : ι → ℕ, (∀ x, P.E x ≤ b x) ∧ (∀ x, b x ≤ T) ∧
      (∀ x u, u < T → (u < P.E x ∨ b x ≤ u) → Pool.P0209.rateD P ℓ ωs φ ω u x = 0) := by
  rintro ⟨b, hEb, hbT, -⟩
  have := hEb x0; have := hbT x0; omega

```
Author (round 1): [fixed] Same fix as A1: the hypotheses are restricted to copies entering before T, the sum on the right is over those copies, and PR.md documents the change (revision 1).
Reviewer A (round 1): resolved — Same revision as A1; PR.md documents it.
Reviewer B (round 1): resolved — Same revision as A1; checked in the gate-printed statement of probe_totalD_le.
Reviewer C (round 1): resolved — Same revision as A1; the restricted hypotheses are visible in the gate statement.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0209/Tests.lean
Problem: The headline theorem probe_totalD_le is never instantiated in Tests.lean (only member_rate_le and rateD are). I checked in scratch that its hypotheses are jointly satisfiable on P0194's test instance with T = 1, b = 1, M = 0 (bound 1/2 = rate·(M+Bmin)); adding such a test would document non-vacuity.
Author (round 1): [fixed] Added Tests.total_T1, which instantiates probe_totalD_le on P0194's test instance at T = 1 (window [0,1), M = 0) with bound 1/2.
Reviewer A (round 1): resolved — Tests.total_T1 instantiates probe_totalD_le on P0194's test instance (T = 1, b = 1, M = 0), gate-checked.
Reviewer B (round 1): resolved — Tests.total_T1 instantiates probe_totalD_le on P0194's instance at T = 1 (window [0,1), M = 0) and gets 1/2, discharging every hypothesis; this is the instance I had checked in scratch.
Reviewer C (round 1): resolved — Tests.total_T1 instantiates probe_totalD_le on P0194's test instance at T = 1 (Tests.lean line 64).

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0209/Tests.lean
Problem: (kept from step 1) The headline probe_totalD_le is never instantiated in the tests. I checked in scratch that its hypotheses are jointly satisfiable on P0194's test instance (T = 1, b = 1, M = 0, bound 1/2 = rate·(M+Bmin)); a test of this kind would document non-vacuity.
Author (round 1): [fixed] Same as B1 (total_T1). Also added total_T2_retire, an instance with a nontrivial window (see C2).
Reviewer A (round 1): resolved — Same as B1, plus total_T2_retire.
Reviewer B (round 1): resolved — Same as B1; additionally total_T2_retire gives a window strictly inside [0,2) via retirement (rate_retired).
Reviewer C (round 1): resolved — Same as B1, plus total_T2_retire, which also applies probe_totalD_le (line 95) at T = 2 with window [0,1) strictly inside [0,2).

### Issue C1 (reviewer C, severity minor)
Location: ProbeD.lean / Pool.P0209.probe_totalD_le (hypotheses hEb, hbT)
Problem: hEb : ∀ x, E x ≤ b x and hbT : ∀ x, b x ≤ T quantify over every copy of ι, so they imply E x ≤ T for ALL copies. The theorem is therefore inapplicable at any horizon T shorter than the latest entry time in ι (for instance prefix horizons of a run whose copy universe covers the whole horizon), although copies entering after T contribute nothing to the left side. Restricting the window hypotheses to copies with E x < T (or using b x := max (E x) … with the sum over x restricted) would remove this. Minor: the intended use at the full horizon is unaffected if every E x ≤ T.
Author (round 1): [fixed] Same fix as A1: window hypotheses only for copies with E x < T, right-hand sum restricted to them.
Reviewer A (round 1): resolved — Same fix as A1, visible in the gate statement.
Reviewer B (round 1): resolved — Same fix as A1 (window hypotheses restricted to E x < T, right-hand sum restricted).
Reviewer C (round 1): resolved — My issue. Fixed exactly as suggested: hypotheses only for copies with E x < T, right-hand sum restricted to them (gate statement).

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: The headline theorem probe_totalD_le is never instantiated; the tests cover only the abstract member_rate_le and a rate value on P0194's instance. I checked in a scratch file that probe_totalD_le instantiates on P0194's Tests.par with T = 1 (trivial window), so the hypotheses are satisfiable; an instance with a nontrivial window (T ≥ 2, a rate jump) would document that the process-level statement has content.
Author (round 1): [fixed] Added total_T2_retire. At T = 2, if round 0 is a slot round, rule (b″) retires the copy at round 1 (P0194's retire_fires); its rate is then 0 (rate_retired). So hout holds with the window [0,1) strictly inside [0,2), and the probing term over two rounds is ≤ 1/2. Limitation, stated in PR.md: P0194's one-thread test instance has no rate jump, so the jump and its credit are exercised only on the abstract member_rate_le (inst3, credit_needed3).
Reviewer A (round 1): resolved — total_T2_retire instantiates the headline with a window [0,1) strictly inside [0,2), using P0194's retirement and rate_retired. The absence of a process-level rate jump is stated as a limitation, and jumps are exercised by inst3/credit_needed3.
Reviewer B (round 1): resolved — total_T2_retire instantiates the headline with a nontrivial window ending by (b″) retirement (rate 0 at round 1 by rate_retired). The absence of a process-level rate jump on P0194's one-thread instance is stated as a limitation; the jump/credit is exercised by inst3 and credit_needed3 on member_rate_le.
Reviewer C (round 1): resolved — My issue. total_T2_retire instantiates the headline with a nontrivial window (retirement at round 1 via rule (b″)), using probe_totalD_le. The rate jump is exercised only abstractly (inst3, credit_needed3) because P0194's test instance has one thread; this limitation is stated, and it is acceptable for a pathwise lemma.


## Panel 1 (first): final votes
- Reviewer A: accept — The revision restricts every window hypothesis of probe_totalD_le to copies entering before T and sums the bound over those copies, so the lemma applies at every horizon. The new tests instantiate the headline at T = 1 and with a nontrivial window at T = 2. The identity sum_probeD_eq and the Abel-plus-checks bound member_rate_le are the intended mathematics, and PR.md states the remaining hypotheses (window, monotonicity, check bound, credit) as limitations.
- Reviewer B: accept — The Lean is correct and says what the description says: an exact regrouping of P0194's probing term by copy at thread-dependent rates, and an Abel-form bound with rate-jump credits under explicitly listed hypotheses, now restricted to copies entering before T so it applies at prefix horizons. The headline is instantiated on P0194's instance (total_T1, and total_T2_retire with a retirement-ended window); the absence of a process-level rate jump is stated. No defect remains.
- Reviewer C: accept — The Lean proves a correct pathwise bound on the probing term of P0194's per-thread process at thread-dependent rates. It has an exact slot-to-member identity and, per member, an Abel bound of final rate·(M + Bmin) plus a rate-jump credit; a genuine negative control shows the credit term is needed. The revision restricts the window hypotheses to copies entering before T, so the lemma applies at every prefix horizon, and it instantiates the headline theorem on P0194's instance (T = 1, and T = 2 with a retirement window). The description matches the declarations and states its limitations; no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands