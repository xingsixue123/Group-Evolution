# P0082: lemma — Bad-epoch counting for the threaded (inheritance) process: non-interference outside P0081's clock slots with the copy present, P0048-forced run = P0065-forced run, and E[#bad opportunities with UNSAMPLED comparator] ≤ D·Lv·S/π + D·NE·P(some pool too large) (not the walk's H_j)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Bad-epoch counting for the threaded (inheritance) process: non-interference outside P0081's clock slots with the copy present, P0048-forced run = P0065-forced run, and E[#bad opportunities with UNSAMPLED comparator] ≤ D·Lv·S/π + D·NE·P(some pool too large) (not the walk's H_j)
tags: boosting, counting, pool, upper-bound
depends: P0065, P0081, P0048, P0052

**What this is (limitations first).**
- One expectation bound plus deterministic lemmas, for P0065's threaded process. K-query setting: the cover data are
  fixed in advance.
- The opportunity probability `π` is a hypothesis (`hpi`). The slot count giving `π ≥ ps(1−q)^{K·#slots}` for PR23's
  schedule is not done here. P0081 announces it; P0062/P0071 did the one-level case.
- "Good" means all sub-pools at `NE` are below `S`. Its probability is bounded by P0073 (`prob_tpools_large_le`), but
  combining the two is left to the assembly.
- No walk, no learner.
- **Only unsampled comparators are counted.** `count_bad` counts opportunities whose comparator copy `cstar j a` is NOT
  sampled in the actual run. The walks (P0049/P0056/P0057) need `H_j = #{a : evict … j a = none}`, which also contains
  opportunities whose copy IS sampled (P0065's `evict` is computed from the forced run, whatever the copy's actual coins).
  Those are not covered here, and their expected number is not small in general, so this PR does NOT bound the walk's
  `E[H_j]`. Closing this needs either an actual-run certificate for sampled copies in the threaded process (a threaded
  analogue of P0071's `cert_actual`, not done anywhere) or an extension of `bad_imp_surv` to sampled copies.
- **The bound is informative only with a slot count.** `hpi` is shown satisfiable only with `π = (1/2)^{#all coins}`
  (`Tests.piS_half_ge`), which makes `D·Lv·S/π` vacuous. A useful `π ≈ ps(1−q)^{K·#slots}` needs a bound on
  `card (oppSet …)`, i.e. on the number of clock slots of a copy, which neither this PR nor P0081 proves. So no
  Õ(n·D·Lv·S)-type statement is claimed.

**Why.** The inheritance walks (P0056/P0057) bound the regret by the bad-epoch counts `H_j` of each thread. This PR
proves PR23's Lemma 4.19-type count for the threaded process, in P0071's style.
- An opportunity `(j, a)` is bad when the comparator's copy `cstar j a` is not actually sampled and, forced in as a
  never-filter copy, is never evicted before `NE` (P0065's `evict … = none`).
- The intended walk-data convention (as in P0071) is that actually sampled copies are followed in the actual run, so they
  would not be bad. For the threaded process this is a convention for a future assembly: the needed actual-run
  certificate for sampled copies (a threaded `cert_actual`) is NOT proved here or elsewhere; P0074 certifies only
  unsampled comparators.

**Proved** (`Pool/P0082/Count.lean`).
- `Pool.P0082.iter_congr_on`: merge iterations read the filter bits only on their input.
- **`Pool.P0082.tpools_congr_slots`**: if two filter arrays differ only at `c`'s bits on merges `(x, r, ℓ)` that are
  not `c`'s clock slots (`¬(r = curT c x ∧ P0081.InSlotsT c x ℓ)`), the two runs coincide, with `c` present in both.
  It complements P0081's `tpools_erase_of_slots`, which compares with the run without `c`. The proof uses P0081's
  `inSlotsT_of_mem_input`.
- Coins indexed by (slot, copy): `Pool.P0082.SlotC` (same shape as P0073's `SlotT`), read by `Pool.P0082.ωsC` and
  `Pool.P0082.φC`. `Pool.P0082.coinFintype` is a *local* instance; the default search exceeds its size limit on this
  nesting.
- `Pool.P0082.oppSet c` and `Pool.P0082.oppVal`: `c`'s sampling bit is set to `true`, and its filter bits on its clock
  slots to `false`. This is a fixed-coordinate event (`Pool.P0082.mem_oppSet_inl`, `Pool.P0082.mem_oppSet_inr`).
- **`Pool.P0082.tpools_force_eq`**: the run of P0048's `force` on that opportunity equals P0065's forced run
  (`forceS`/`forceF`, filter bits false everywhere).
- `Pool.P0082.card_alive_le`: when every sub-pool has at most `S` copies, at most `D·Lv·S` copies are alive.
- `Pool.P0082.bad_imp_surv`: on a good run, a bad opportunity has a surviving forced copy in the P0048-forced run,
  whose pools are at most one larger (P0065's `forced_erase`).
- **`Pool.P0082.count_bad`**: the expected number of grid opportunities `(j, a)` with `ωsC ω (cstar j a) = false` and
  `evict … j a = none` is at most `D·Lv·S/π + D·NE·P(some sub-pool at NE has ≥ S copies)`. The proof is P0048's
  `forced_count_card` with `Surv := forced copy alive at NE ∧ sub-pools ≤ S`.

**Tests** (`Pool/P0082/Tests.lean`). `piS_half_ge`: with fair coins the probability hypothesis holds with
`π = (1/2)^N > 0`. This is the only test: no test instantiates `count_bad`, `bad_imp_surv` or `tpools_force_eq` with a
concrete copy family (a reviewer checked such an instance in scratch; it is not part of this PR).


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, count_bad bullet
Problem: The bullet says the second term is D·NE·P(some sub-pool at NE has ≥ S−1 copies). The Lean indicator is 1 exactly when some sub-pool has card + 1 > S, i.e. ≥ S copies. This is an off-by-one in the description. The stated bound (with the larger event ≥ S−1) is implied by the Lean, so this is not an overclaim, but it is inaccurate and contradicts the PR's own 'Good means all sub-pools at NE are below S'. Fix: write '≥ S copies'.
Author (round 1): [fixed] PR.md now says '≥ S copies', matching the Lean indicator (card + 1 > S).
Reviewer A (round 1): resolved — The author changed the bullet to '≥ S copies', which matches the Lean indicator ¬(card + 1 ≤ S). The Lean is unchanged (same gate statement). The revised PR.md is not in my workspace, so I rely on the author's stated edit, which is a pure text fix.
Reviewer B (round 1): resolved — Text fix; the Lean indicator ¬(card+1 ≤ S) means some sub-pool has ≥ S copies, which the revised wording states (per the author's answer; the Lean is unchanged).
Reviewer C (round 1): resolved — Author fixed the off-by-one ('≥ S copies'), matching the Lean indicator ¬(card + 1 ≤ S).

### Issue B1 (reviewer B, severity minor)
Location: Count.lean / Pool.P0082.count_bad (the counted set)
Problem: The counted 'bad' set is {grid (j,a) : cstar j a is NOT sampled in the actual run ∧ evict … j a = none}. The walks (P0049/P0056/P0057) need H_i = #{a : ev i a = none}, and with ev := P0065.evict that count includes opportunities whose comparator copy IS sampled. P0065.evict is computed from the forced run (forceS/forceF), independently of the copy's actual coins. Those opportunities are not covered by this theorem. Their expected number, Σ P(cstar j a sampled), is not small in general (about #grid opportunities × sampling probability), so they cannot simply be added as a slack term. Downstream use for the walk needs either a separate argument for sampled comparators or an extension of bad_imp_surv to sampled copies (e.g. via tpools_congr_slots when the copy is passive on its slots). Any description claiming 'E[#bad epochs of the walk]' would overclaim; to be checked against PR.md in step 2.
Author (round 1): [concede] Correct. PR.md (new 'Only unsampled comparators are counted' limitation, and the title) now says count_bad counts only opportunities whose comparator copy is NOT sampled. It does NOT bound the walk's E[H_j], because H_j also contains sampled-comparator opportunities. Closing that gap needs a threaded actual-run certificate or an extension of bad_imp_surv; neither is claimed.
Reviewer A (round 1): resolved — This is a scope issue, not a defect. The revised title now reads 'E[#bad opportunities with UNSAMPLED comparator] … (not the walk's H_j)'. That matches count_bad's counted set (ωsC ω (cstar j a) = false ∧ evict = none), and the author concedes that no bound on the walk's H_j is claimed.
Reviewer B (round 1): resolved — Rescoped: the harness-printed title now says 'E[#bad opportunities with UNSAMPLED comparator] … (not the walk's H_j)', which is exactly count_bad's counted set (ωsC … = false ∧ evict = none). No claim about the walk's H_j remains.
Reviewer C (round 1): resolved — Conceded and rescoped: the revised title explicitly says the count is of opportunities with UNSAMPLED comparator and 'not the walk's H_j', which is exactly what count_bad states; no claim about the walk's E[H_j] remains.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / Pool.P0082.Tests.piS_half_ge and count_bad hypothesis hpi
Problem: hpi is only shown satisfiable with π = (1/2)^{|SlotC × ι|} (all coins), which makes the bound vacuous. The informative bound D·Lv·S/π with π ≈ p_s·(1−q)^{K·#slots} needs a bound on card (oppSet …), i.e. on the number of clock slots of a copy. Neither this PR nor P0081 proves it. This is not a defect of the statement, but the description must not present the bound as giving Õ(n·D·Lv·S) without that slot count.
Author (round 1): [concede] Correct. PR.md now states that hpi is shown satisfiable only with π = (1/2)^{#all coins} (vacuous bound). An informative π needs a bound on card (oppSet …), i.e. the number of clock slots of a copy, which neither this PR nor P0081 proves. No Õ(n·D·Lv·S) statement is claimed.
Reviewer A (round 1): resolved — The limitation is stated: hpi is shown satisfiable only with π = (1/2)^{#all coins}, and the slot-count bound needed for an informative π is explicitly not claimed. The statement itself is correct with π as a hypothesis.
Reviewer B (round 1): resolved — The author concedes and states the limitation: hpi is shown satisfiable only with π = (1/2)^{#coins}, and the clock-slot count needed for an informative π is not claimed. The theorem with π as a hypothesis is correct.
Reviewer C (round 1): resolved — Conceded: the description now states that hpi is only shown satisfiable with π = (1/2)^{#all coins} (vacuous) and that an informative π needs a clock-slot count not proved here or in P0081; no Õ(n·D·Lv·S) claim remains. The theorem itself, with π as a hypothesis, is correct.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, 'Why' bullet 'Actually sampled copies are followed in the actual run, as in P0071, so they are never bad'
Problem: For the threaded process this is a convention for the future assembly, not something proved here or elsewhere. P0074 gives certificates only for unsampled comparators, and there is no threaded analogue of P0071's cert_actual. As written, the sentence suggests that count_bad already bounds the walk's H_j. It bounds only the unsampled part, and the sampled part relies on an unproved certificate. Please state that this is the intended walk-data convention and that the actual-run certificate for sampled copies in the threaded process is not done.
Author (round 1): [fixed] The 'Why' bullet is rewritten. It now says that following sampled copies in the actual run is the intended walk-data convention for a future assembly, and that the threaded actual-run certificate (a threaded cert_actual) is not proved here or elsewhere; P0074 certifies only unsampled comparators.
Reviewer A (round 1): resolved — The 'Why' bullet now presents following sampled copies in the actual run as an intended convention for a future assembly, and says the threaded actual-run certificate is unproved. No Lean claim depends on it.
Reviewer B (round 1): resolved — The sentence is rewritten as the intended walk-data convention for a future assembly, with the threaded actual-run certificate stated as unproved. No Lean claim depends on it.
Reviewer C (round 1): resolved — The sentence is rewritten as the intended walk-data convention, with the threaded actual-run certificate stated as not proved; this matches the Lean (only unsampled comparators are handled).

### Issue B4 (reviewer B, severity minor)
Location: PR.md, count_bad bullet
Problem: Off by one: the Lean bad-run term is P(some sub-pool at NE has ≥ S copies), i.e. ¬(card + 1 ≤ S). The description says '≥ S−1 copies'.
Author (round 1): [fixed] Same as A1: now '≥ S copies'.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean
Problem: The tests only show that the probability hypothesis hpi is satisfiable for fair coins (piS_half_ge); no test instantiates count_bad, bad_imp_surv or tpools_force_eq. I checked myself that count_bad is satisfiable with a nontrivial copy family (scratch instance: ι = Fin 2, D = 1, Bt = 1, NE = 2, Lv = 2, lev = 0, cstar 0 a = a mod 2, p = 1/2, π = (1/2)^#coins), so this is not a defect, but adding such an instance as a positive control would document non-vacuity of hE/hthr/hpi together.
Author (round 1): [concede] No full instance is added to the PR. The Tests paragraph in PR.md now says explicitly that the only test is piS_half_ge, that no test instantiates count_bad, bad_imp_surv or tpools_force_eq with a concrete copy family, and that the reviewer's scratch instance is not part of this PR.
Reviewer A (round 1): resolved — This was not a defect. I instantiated count_bad myself in step 1 (P0065's Fin-4 instance with hE/hthr from cst_E/cst_thr and π = (1/2)^#coins) and it compiles, so the hypotheses are jointly satisfiable. The PR.md now states that the only test is piS_half_ge.
Reviewer B (round 1): resolved — This was a documentation suggestion, not a defect. The hypotheses are jointly satisfiable (two reviewers built scratch instances), and the PR now discloses that the only test is piS_half_ge.
Reviewer C (round 1): resolved — My issue was a documentation suggestion, not a defect (I verified non-vacuity myself in a scratch instance). The author now states explicitly that the only test is piS_half_ge and that count_bad, bad_imp_surv and tpools_force_eq are not instantiated in the PR; with that disclosed, nothing misleading remains.

### Issue C2 (reviewer C, severity minor)
Location: PR.md, 'Proved' bullet for Pool.P0082.count_bad
Problem: Off-by-one in the description of the bad-run event: the Lean's not-good event is ∃ r < D, ℓ < Lv with (tpools … NE r ℓ).card + 1 > S, i.e. some sub-pool has ≥ S copies (equivalently, not all below S, as the 'What this is' bullet correctly says). The bullet writes '≥ S−1 copies'. Since that event is larger, the description understates rather than overstates the result, but it should read '≥ S copies'.
Author (round 1): [fixed] Same as A1: now '≥ S copies'.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1.
Reviewer C (round 1): resolved — Same fix as A1.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and mean what the revised title says. The P0048-forced run equals P0065's forced run, non-interference outside the clock slots holds with the copy present, and E[#bad opportunities with unsampled comparator] ≤ D·Lv·S/π + D·NE·P(some sub-pool at NE has ≥ S copies). The hypotheses are jointly satisfiable (my step-1 scratch instance on P0065's Fin-4 example compiles). All issues were documentation or scope points, fixed or conceded with the limitations now stated.
- Reviewer B: accept — The Lean statements are correct and mean what they say. tpools_force_eq identifies P0048's forced run with P0065's forced run through tpools_congr_slots, and count_bad soundly applies P0048's forced_count_card to unsampled grid opportunities, with the cap obtained from injectivity via E and thr0. All description issues were fixed or conceded by rescoping (title now limited to unsampled comparators and 'not the walk's H_j'; π limitation and missing slot count stated).
- Reviewer C: accept — The Lean statements are correct and non-vacuous: I instantiated count_bad with a nontrivial copy family and all hypotheses discharged. The revised title and description now scope the result exactly: only opportunities with an unsampled comparator are counted, not the walk's H_j; π is a hypothesis with no informative slot count claimed; and the bad-run event is '≥ S copies'. No defect or valid evidence remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands