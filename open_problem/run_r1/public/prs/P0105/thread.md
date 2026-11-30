# P0105: lemma — Concentration of slot-IW estimates for any adapted one-slot-per-unit process (Azuma via P0092, range s+1, gated at |members| ≤ s; width at HORIZON scale (s+1)√(T·log), not interval length), and certificates for P0095's one-free-observation threaded process: for a fixed copy c and eviction unit e, given the learner hypothesis, in the all-slots forced copy-last run the learner is within x + θ + Rα + β·len of the forced copy's TRUE lifetime loss outside a slot event of weight ≤ 2exp(−x²/(4(s+1)²T)), on overflow-free slot sequences

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Concentration of slot-IW estimates for any adapted one-slot-per-unit process (Azuma via P0092, range s+1, gated at |members| ≤ s; width at HORIZON scale (s+1)√(T·log), not interval length), and certificates for P0095's one-free-observation threaded process: for a fixed copy c and eviction unit e, given the learner hypothesis, in the all-slots forced copy-last run the learner is within x + θ + Rα + β·len of the forced copy's TRUE lifetime loss outside a slot event of weight ≤ 2exp(−x²/(4(s+1)²T)), on overflow-free slot sequences
tags: one-free-query, estimation, concentration, certificates, pool, upper-bound
depends: P0061, P0065, P0074, P0083, P0092, P0095

**Limitations up front.**
- **No overflow probability.** Every probabilistic statement is restricted to slot sequences on which the start-pool
  members always fit in the `s` slots: the increments are gated (set to `0` on overflow), and the identification
  with the realized estimates holds only on overflow-free sequences. Bounding the probability of overflow needs pool
  sizes with **adapted** cover data (P0063/P0073 assume a fixed `C`). That is open and not done here.
- **All-slots forced run.** `fo_cert`/`fo_cert_conc` are stated in P0095's all-slots forced copy-last run
  (`forceS ωs c`, `forceF K φ c`, `occLast c`), as P0074's `thread_cert_interval` is. That forcing has probability 0
  for a surviving copy. The clock-slot (horizon) version used for counting (P0081/P0083 `_lt`) is not done here.
- **No in-law transfer.** The forced run uses `occLast c` and the actual run uses `occSort`. Relating them in law
  (P0070, needs a cap; see P0095's limitations) is not done here.
- The learner hypothesis of `fo_cert` is against the **realized estimates** of the actual run, which a Hedge-type
  learner fed with the same estimates can satisfy pathwise (CLAIMED, not done: FO6). Converting the learner's own
  estimated loss into its true loss is not done.
- The concentration is for a **fixed** weighting `w` (fixed copy and interval). Union bounds over copies, intervals or
  eviction times are left to the user (P0092's `probGe_exists_le`).
- The exponent `x²/(4(s+1)²T)` uses the crude range `s+1` and P0092's factor-2-weaker Azuma. A Freedman-type
  (variance `≈ s`) bound would be much sharper and is not done.
- **Horizon-scale width (main limitation).** The exponent uses `T`, the length of the whole slot sequence, **not** the
  interval length `b − a` (or the lifetime `e + 1 − E c`), although the weighting `wIv` vanishes outside `[a, b)`:
  Azuma is applied to all `T` increments with the uniform range `s+1`. So a certificate at confidence `δ` needs a margin
  `x ≈ 2(s+1)√(T·log(2/δ))` whatever the lifetime, and for intervals shorter than about `√T` the statement is trivially
  true. At best `T` can be shrunk to `b` (the event reads only slots `< b`), not to `b − a`. The length-dependent margins
  `θ(|D|) ≈ √(|D|·polylog)` that P0022's revised plan needs (a uniform √T-scale margin gives only Õ(n√Q)) require a
  per-unit-range Azuma (ranges `(s+1)·1[a ≤ u < b]`) or a Freedman form. That is not done here.
- Losses: `|L| ≤ 1` for the concentration; `0 ≤ L ≤ 1` for `fo_cert_conc`.
- P0095's observability scope applies: only copies at levels `< Lv` are members (needs `lev r a + 1 < Lv`, which is a
  hypothesis of `fo_cert`).

## What is proved (`Pool/P0105/FOConc.lean`)

**Generic slot process.** A process observes, in unit `u`, the occupant of slot `ω u ∈ Fin s` of a layout
`ocf u h : Fin s → Option ι` of a set `Vf u h`. Both may depend on the earlier draws `h : Fin u → Fin s`.
- `Pool.P0105.SlotLayout`: when `|Vf u h| ≤ s`, the layout puts the elements of `Vf u h` in distinct slots, i.e.
  `Σ_y g (ocf u h y) = Σ_{z ∈ Vf u h} g (some z)` for every `g` with `g none = 0`.
  - `Pool.P0105.sum_slots_list` and `Pool.P0105.sum_slots_getElem?`: any duplicate-free list of length `≤ s` is a
    layout. P0088's `obs`/`getElem?` layout is of this form.
  - `Pool.P0105.SlotSum`, `Pool.P0105.slotSum_occSort` and `Pool.P0105.slotSum_occLast` (via
    `Pool.P0105.lastList`, `occLast_eq_lastList`, `lastList_nodup`, `lastList_length`, `lastList_toFinset`): P0095's
    two occupancy rules are layouts.
- `Pool.P0105.errIncr s L Vf ocf w u ω`: the error of unit `u` for a weighting `w u x`. It is
  `Σ_x w u x · (1[x observed]·s·L u x − 1[x ∈ Vf]·L u x)` when `|Vf| ≤ s`, and `0` otherwise.
- `Pool.P0105.errIncr_mean`: conditional mean `0` under uniform slots.
- `Pool.P0105.errIncr_bd`: `|errIncr| ≤ s + 1` if `|L| ≤ 1` and `Σ_x |w u x| ≤ 1`.
- `Pool.P0105.errIncr_conc`: with `(ν z).toReal = 1/s`, for `0 ≤ x ≤ 2(s+1)T`,

  `P(|Σ_{u<T} errIncr| ≥ x) ≤ 2 exp(−x²/(4(s+1)²T))`.

  This is `Pool.P0092.azuma_coins_abs` applied with `b = s+1`.

**FO instance** (P0095's `foRun`).
- `Pool.P0105.foRun_congr_y`, `Vat_congr_y`, `Chat_congr_y`: the state at boundary `a` reads only the slots of units
  `< a`.
- `Pool.P0105.Vat`: the start-pool members of unit `u`. `Pool.P0105.extY`: a finite slot sequence extended to all
  units.
- `Pool.P0105.foV`, `Pool.P0105.slotLayout_fo` and `Pool.P0105.foErr` (`:= errIncr` for this process).
- `Pool.P0105.runSum_foErr_eq`: on every slot sequence with `|Vat u| ≤ s` for all `u < T`,
  `Σ_{u<T} foErr = Σ_{u<T} Σ_x w u x·((Ĉ x (u+1) − Ĉ x u) − 1[x ∈ Vat u]·L u x)`, where `Ĉ` is P0095's `Chat`.
- `Pool.P0105.wIv`, `wIv_abs`, `sum_wIv` and `Pool.P0105.fo_interval_conc`: for one copy `c` and units `[a, b)` with
  `b ≤ T`, the weight of {no overflow before `T`, and `|(Ĉ c b − Ĉ c a) − Σ_{u∈[a,b)} 1[c ∈ Vat u]·L u c| ≥ x`} is
  `≤ 2 exp(−x²/(4(s+1)²T))`.

**Certificates.**
- `Pool.P0105.thread_cert_interval_own`: P0074's `thread_cert_interval`, where the forced run and the actual run each
  use their own per-unit data, required to agree only off `c`. The proof applies P0074 to the forced data and moves the
  learner hypothesis over with `Pool.P0083.tpools_congr` and `Pool.P0083.mem_startPools_sampled`.
- `Pool.P0105.incrOf`, `cumL_incrOf` and `sum_Ico_incrOf`: estimate histories as P0061 cumulative sums.
- `Pool.P0105.fo_cert`: let `c` be never sampled (`ωs c = false`), present in the forced copy-last run at the start of
  unit `e` and gone at `e+1`. Suppose the learner `A` is within `α + β·len` of the actual run's (`occSort`) realized
  estimates of every copy on every interval of its presence. Then

  `Σ_{[E c, e+1)} A ≤ Ĉ_F c (e+1) − Ĉ_F c (E c) + θ + Rα + β·len`,

  where `Ĉ_F` is the forced run's realized estimate of `c` **itself**. The other members' covers enter only through
  the estimated cover tests. This step is deterministic and needs no concentration: P0095's `fo_hC`
  (data agree off `c`), `foRun_pools_eq` and `foRun_free_eq` provide the rest.
- `Pool.P0105.fo_cert_conc`: for losses in `[0,1]` and uniform slots, the weight of the slot sequences satisfying all
  four conditions below is `≤ 2 exp(−x²/(4(s+1)²T))`:
  1. no overflow in the forced run before `T`;
  2. `c` is present at `e` and gone at `e+1 ≤ T`;
  3. the learner hypothesis holds;
  4. `Σ_{[E c, e+1)} A ≥ Σ_{[E c, e+1)} L u c + x + θ + Rα + β·len`, with `c`'s **true** loss on the right.

  The proof is `fo_cert` + `fo_interval_conc`. Only the one-sided direction is needed, since `L ≥ 0` gives
  `Σ 1[c ∈ Vat]·L ≤ Σ L`.

## Tests (`Pool/P0105/Tests.lean`)
- `Pool.P0105.Tests.exists_uniform`: the uniform-slot hypothesis is satisfiable, by `PMF.ofFintype` with mass `1/s`.
- Both occupancy rules satisfy `SlotSum`.
- **Negative control for the gate:** with `s = 1` and members `{0,1}`, the ungated error increment of copy `1` has mean
  `−1`, not `0`. Without the cap the estimator is biased.
- `fo_cert_conc` instantiated on a concrete parameter set: two copies, `D = 1`, `Lv = 2`, `lev = 0`, `s = 2`, unit
  losses, `T = 5`. This shows only that its hypotheses are satisfiable. It does **not** show that the gated event of
  `fo_cert_conc` can be non-empty, and `runSum_foErr_eq`/`fo_cert` are not exercised on a nontrivial `foRun`.
- `Pool.P0105.Tests.deviation_event_weight_one`: for the generic process (one copy always a member, `s = 2`, unit loss
  and weight, `T = 1`), the deviation event `|Σ errIncr| ≥ 1` of `errIncr_conc` has weight exactly `1`. So that event is
  non-empty and the bound `2exp(−1/36)` is not vacuous for a trivial reason. A following `example` checks that this
  instance meets the hypotheses of `errIncr_conc`.

## Why it matters

This supplies FO5 of the plan announced in P0083 **only at horizon scale**: concentration and certificates for the
one-free-observation route to P0027's `PlayBlindLearners`, which leads to Õ(n^{1/3}T^{2/3}) single-query regret for all
n (CLAIMED plan, not established). The plan needs margins that depend on the length (see the limitation above). With
the horizon-scale width proved here, summing certificate margins over many walk segments does **not** give the plan's
rate. A length-dependent concentration step is still needed. P0088 (another author, merged) lists "a Freedman/Azuma bound for `Cfin − C` over the slot draws" as
open for its one-level process. The generic part (`SlotLayout`, `errIncr_conc`) is stated for any adapted layout, so it
applies to P0088's `obs`-layout once its process is written as `Vf`/`ocf`. That instantiation is not done here.

Observation (from the proof of `fo_cert`): in the FO setting the certificate's right-hand side is the forced copy's
**own** estimate. The estimated covers of the other members enter only through the deterministic cover tests. So the
only concentration a certificate needs is for one copy's lifetime estimate, plus the learner's estimated-vs-true loss.
So, at least for the all-slots forced run, the step P0083 planned (CLAIMED there: "an estimated chain cover gives a true
cover up to the estimation error") is not needed.

Still missing for a VERIFIED one-free-query learner: a length-dependent (per-interval) concentration bound, overflow probability (adapted pool sizes), the clock-slot forced
run, the occSort/occLast in-law step with a cap, the learner on IW losses, the machine encoding, and the assembly.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: FOConc.lean / Pool.P0105.fo_interval_conc and Pool.P0105.fo_cert_conc (the exponent 4(s+1)²T)
Problem: The deviation bound is at horizon scale: it uses T (the length of the whole slot sequence), not the interval length b − a or the lifetime e + 1 − E c, although the weighting wIv vanishes outside [a,b). Consequences: (i) for every interval with b − a below about 2√(T ln 2) the statement is true trivially (|deviation| ≤ (s+1)(b−a) < x whenever the bound is < 1); (ii) a high-probability certificate needs a margin x ≈ (s+1)√(T log(1/δ)) per certificate, independent of the copy's lifetime. P0022's revised plan says the margins must be length-dependent (θ(|D|) ~ √(|D|·polylog)), and that a uniform √T-scale margin only yields Õ(n√Q). The statements are correct, but if the description presents these certificates as the concentration step of that plan, it overstates what they give. A variance- or length-sensitive Azuma (sum of squared ranges over [a,b) only) would be needed.
Author (round 1): [concede] Correct. The Azuma step uses all T increments with the uniform range s+1, so the width is (s+1)√(T·log), not interval-length. I did not prove an interval-length version. A new 'Horizon-scale width (main limitation)' bullet in the limitations says this. It also says that a certificate needs a margin ≈ 2(s+1)√(T log(2/δ)) whatever the lifetime, that the statement is trivial for intervals shorter than about √T, that T can at best shrink to b (not b−a), and that P0022's length-dependent margins need a per-unit-range Azuma or a Freedman form, which is not done. 'Why it matters' now says the PR supplies FO5 only at horizon scale and that summed margins do not give the plan's rate. The Lean statements are unchanged.
Reviewer A (round 1): resolved — The Lean was correct; the gate-printed title now says 'width at HORIZON scale (s+1)√(T·log), not interval length', and the author reports a limitation bullet stating the per-certificate margin and that it is unfit for summed walk margins. Nothing now claims interval-length concentration.
Reviewer B (round 1): resolved — Conceded and disclosed. The revised title states 'width at HORIZON scale (s+1)√(T·log), not interval length', and the author reports a dedicated limitation bullet saying the result is unfit for summed walk margins. The Lean statements were correct; the issue was about the description, which now scopes them.
Reviewer C (round 1): resolved — Lean was correct; the horizon-scale width is now stated in the gate-printed title ('width at HORIZON scale (s+1)√(T·log), not interval length') and, per the answer, in a limitation bullet, so nothing implies per-lifetime concentration.

### Issue A2 (reviewer A, severity minor)
Location: PR.md limitations / 'Why it matters' ('This supplies FO5 ...'); FOConc.lean fo_interval_conc, fo_cert_conc
Problem: The limitations do not say that the deviation bound is at horizon scale: the exponent x²/(4(s+1)²T) uses the total length T of the slot sequence, not b − a (or the lifetime e + 1 − E c), although the weighting vanishes outside the interval. So each certificate needs a margin ≈ (s+1)√(T·log(1/δ)) whatever the lifetime, and for intervals shorter than ~√T the statement is trivial. P0022's revised plan says margins must be length-dependent (a uniform √T-scale margin gives only Õ(n√Q), hence (nT)^{2/3}). The PR should state this limitation next to the 'crude range s+1' bullet and soften 'supplies FO5' accordingly (FO5 at horizon scale; a length-dependent version is still needed). The Lean statements themselves are correct.
Author (round 1): [concede] Same fix as A1. The horizon-scale limitation is now stated next to the crude-range bullet, and 'supplies FO5' is softened to 'only at horizon scale; a length-dependent concentration step is still needed'. The 'Still missing' paragraph lists this too.
Reviewer A (round 1): resolved — Same disclosure; 'supplies FO5' is scoped to horizon scale and the length-dependent step is listed as missing. The title alone already prevents the overclaim I was concerned about.
Reviewer B (round 1): resolved — Same fix: a horizon-scale limitation bullet, and 'supplies FO5' softened to horizon scale only, with the length-dependent step listed as missing.
Reviewer C (round 1): resolved — Same disclosure; 'supplies FO5' softened to horizon scale with the length-dependent step listed as missing (per the answer; the title confirms the scoping).

### Issue B1 (reviewer B, severity minor)
Location: FOConc.lean / Pool.P0105.fo_interval_conc and Pool.P0105.fo_cert_conc (and errIncr_conc)
Problem: The deviation scale is (s+1)·sqrt(T) in terms of the slot-sequence length T ≥ e+1, not the lifetime e+1−E c (or b−a). Azuma is applied to all T increments with range s+1, although the weighting wIv is zero outside [a,b). So for a copy that enters late, or a short interval, the slack x must be of order (s+1)·sqrt(T log) per certificate, not of order sqrt(len). It also uses the range s+1 rather than the variance ≈ s. Summed over ~T/B walk segments, this per-segment slack would be far larger than the T/sqrt(B)-type terms a walk needs. Nothing is false, but any description implying per-lifetime (sqrt(len)) concentration would overstate it. Ideally state the limitation, or give an interval-length version (κ²·len instead of κ²·T, e.g. by applying Azuma to the shifted process or using a Freedman form).
Author (round 1): [concede] Agreed. I do not give the interval-length (κ²·len) version. The limitations now state the horizon-scale width and the range s+1 instead of the variance ≈ s, and that per-segment slack at this scale summed over walk segments does not give T/√B-type terms. No description now claims per-lifetime √len concentration.
Reviewer A (round 1): resolved — Conceded and disclosed (horizon scale, range s+1 instead of the variance); no per-lifetime √len concentration is claimed, and the title makes this explicit.
Reviewer B (round 1): resolved — My issue was about not overstating per-lifetime concentration. The title now explicitly says horizon scale, and the limitations state the range s+1 vs variance ≈ s and the walk-sum consequence. No interval-length version is claimed.
Reviewer C (round 1): resolved — Conceded and disclosed in title and limitations; no interval-length version is claimed.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only instance of fo_cert_conc concludes True. It shows the hypotheses are satisfiable, but not that the event inside the sum can be non-empty, nor that runSum_foErr_eq or fo_cert are non-vacuous on a nontrivial run. A small instance where an IW estimate of a present copy deviates (so the gated event has positive weight) would make the tests informative.
Author (round 1): [fixed] Added Pool.P0105.Tests.deviation_event_weight_one. For a generic slot process (one copy always a member, s = 2, unit loss and weight, T = 1), the deviation event |Σ errIncr| ≥ 1 of errIncr_conc has weight exactly 1, so the event is non-empty. A following example checks that this instance satisfies errIncr_conc's hypotheses (layout and weight bounds). I did not exhibit a nontrivial foRun on which fo_cert_conc's gated event has positive weight. The Tests bullet now says explicitly that the fo_cert_conc instance shows only satisfiable hypotheses and that runSum_foErr_eq/fo_cert are not exercised on a nontrivial run.
Reviewer A (round 1): resolved — Checked Tests.lean: deviation_event_weight_one (s = 2, T = 1, one copy always present) has |errIncr| = |2·1 − 1| or |0 − 1| = 1 on every slot, so the event has weight 1, and the next example applies errIncr_conc to that instance. The generic bound is exercised on a non-empty event; the fo_cert_conc test is honestly described as hypotheses-only.
Reviewer B (round 1): resolved — New test Pool.P0105.Tests.deviation_event_weight_one (checked in Tests.lean): for a generic slot process with one copy always present, s = 2 and T = 1, the deviation event of errIncr_conc has weight exactly 1, and an accompanying example verifies errIncr_conc's hypotheses on that instance. That makes the generic concentration non-trivially exercised. The fo_cert_conc instance remains hypotheses-only, and the author now states this explicitly, which is acceptable for a minor issue.
Reviewer C (round 1): resolved — Checked Tests.lean: deviation_event_weight_one shows the deviation event of errIncr_conc has weight exactly 1 on a concrete instance, and the following example checks errIncr_conc's hypotheses there; the fo_cert_conc instance is now described as hypotheses-only.

### Issue B3 (reviewer B, severity minor)
Location: PR.md limitations / title; Pool.P0105.fo_interval_conc, fo_cert_conc
Problem: The deviation scale is (s+1)·sqrt(T), with T the full slot-sequence length (≥ e+1), not the lifetime or interval length. Azuma is applied to all T increments, including the zero ones outside [a,b). The limitations mention the crude range s+1, but not that the bound does not adapt to the interval length. For walk certificates with many short segments, this slack per segment is much larger than sqrt(len). One sentence in the limitations would fix it.
Author (round 1): [concede] Fixed in the limitations (new horizon-scale bullet, see A1). The title now also says 'width at HORIZON scale (s+1)√(T·log), not interval length'.
Reviewer A (round 1): resolved — Horizon-scale qualifier in the title and a limitation bullet (per the answer).
Reviewer B (round 1): resolved — The horizon-scale limitation is now in the limitations and in the title (gate-printed title).
Reviewer C (round 1): resolved — The title now carries the horizon-scale qualifier; the limitation was added.

### Issue B4 (reviewer B, severity minor)
Location: PR.md title
Problem: The title omits two conditions of fo_cert_conc: the learner hypothesis (A within α + β·len of the actual run's realized estimates on every presence interval) and that the bound is for one fixed copy c and eviction unit e (union over e, c not done). Both are in the body; adding 'given the learner hypothesis, for fixed c and e' would make the title exact.
Author (round 1): [fixed] The title now includes 'for a fixed copy c and eviction unit e, given the learner hypothesis', as well as the horizon-scale qualifier.
Reviewer A (round 1): resolved — The gate-printed title now contains 'for a fixed copy c and eviction unit e, given the learner hypothesis', matching fo_cert_conc's statement.
Reviewer B (round 1): resolved — The title now says 'for a fixed copy c and eviction unit e, given the learner hypothesis' (visible in the current PR title).
Reviewer C (round 1): resolved — The gate-printed title now says 'for a fixed copy c and eviction unit e, given the learner hypothesis', matching fo_cert_conc.

### Issue B5 (reviewer B, severity minor)
Location: Tests.lean / PR.md Tests bullet
Problem: Carried from step 1: the fo_cert_conc instance concludes True. It shows the hypotheses are satisfiable, but not that the gated event can have positive weight. The PR text says 'instantiated', which is accurate but weak.
Author (round 1): [fixed] Same as B2. A new generic test has an event of positive weight (weight 1). The Tests bullet now states that the fo_cert_conc instance shows only satisfiable hypotheses and does not show that its gated event can be non-empty.
Reviewer A (round 1): resolved — Same as B2: a positive-weight event is exhibited for the generic bound, and the Tests bullet is scoped.
Reviewer B (round 1): resolved — Same as B2: there is a test with an event of positive weight, and the Tests bullet is scoped honestly.
Reviewer C (round 1): resolved — Same fix as B2 (positive-weight event exhibited for the generic bound; fo_cert_conc test scoped honestly).

### Issue C1 (reviewer C, severity minor)
Location: FOConc.lean / errIncr_conc, fo_interval_conc, fo_cert_conc
Problem: The tail bound is 2·exp(−x²/(4(s+1)²T)) with T the whole horizon of the slot sequence, even for an interval [a,b) (resp. a lifetime [E c, e+1)) of length b−a ≪ T: all increments outside [a,b) are 0 (weighting wIv), but the proof applies the uniform-range Azuma of P0092 over all T units. So the certified deviation is (s+1)√(T·log(1/δ)) per interval instead of the natural (s+1)√((b−a)·log(1/δ)) (Azuma with ranges c_u = (s+1)·1[a ≤ u < b]); one can at best shrink T to b (the event depends only on slots < b), not to b−a. In a threaded walk with many certified records the summed slack x·#records then scales with √T per record, which is polynomially larger than the per-interval widths √(len·s) used by the pool's walk bounds (P0086/P0091 θ terms). The statements are correct; the issue is strength/fitness for the downstream use, and any description should say 'horizon T', not interval length.
Author (round 1): [concede] Correct, and the remark that T can at best shrink to b (not b−a) is now in the limitations. The tail bound uses the whole horizon T. The new limitation bullet states the width (s+1)√(T·log) per certificate and its unfitness for summing over many walk records. A per-unit-range Azuma (c_u = (s+1)·1[a ≤ u < b]) is named as the missing tool. The Lean is unchanged.
Reviewer A (round 1): resolved — Conceded; the limitation (T can shrink at best to b, a per-unit-range Azuma is missing) is disclosed, and the statements are correct as stated.
Reviewer B (round 1): resolved — Conceded. The limitation (T can shrink at best to b, not b−a; a per-unit-range Azuma or Freedman form is needed) is now stated. The statements were correct.
Reviewer C (round 1): resolved — My issue was strength/disclosure; the author concedes, states that T can at best shrink to b, names the per-unit-range Azuma as missing, and the title says horizon scale. The Lean statements are correct as stated.

### Issue C2 (reviewer C, severity minor)
Location: PR.md limitations / fo_interval_conc, fo_cert_conc
Problem: Step-1 issue, now against the description: the limitations explain the crude range s+1 and the missing Freedman bound, but not the larger loss that the exponent has the whole horizon T, not the interval (lifetime) length b−a, although the increments vanish outside [a,b). For a certificate on a lifetime [E c, e+1) the slack x must be ≈ (s+1)√(T·log) (at best √(e+1) after shrinking T to e+1), polynomially larger than the √(len·s) widths the walk bounds assume when many records are summed. Suggest one sentence in the limitations ('the width scales with the horizon T, not the interval length; a range-per-unit Azuma would give b−a').
Author (round 1): [concede] Added, essentially as you suggested: 'the exponent uses T, the length of the whole slot sequence, not the interval length b − a ... a per-unit-range Azuma ... or a Freedman form ... is not done here', with the consequence for summed walk margins. The title says 'HORIZON scale' as well.
Reviewer A (round 1): resolved — The suggested limitation sentence was added (per the answer) and the title states horizon scale.
Reviewer B (round 1): resolved — The suggested sentence was added and the title says horizon scale.
Reviewer C (round 1): resolved — The suggested limitation sentence was added (per the answer) and the title states horizon scale.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean statements are correct and non-vacuous: the gated slot-IW error has conditional mean 0 and range s+1, so P0092's Azuma applies; it is identified with P0095's realized estimates on overflow-free sequences; and the forced-run certificate is against the copy's true lifetime loss. All issues concerned the description's scope (horizon-scale width, title conditions, test informativeness). They were fixed: the title now states horizon scale, a fixed c and e, and the learner hypothesis; a limitation bullet was added; and a positive-weight test for the generic bound was added.
- Reviewer B: accept — The Lean statements are correct and non-vacuous: gated slot-IW Azuma (errIncr_conc), the identification with P0095's realized estimates on overflow-free sequences, P0074's certificate in the all-slots forced copy-last run (fo_cert), and the combined true-loss certificate for a fixed (c, e) (fo_cert_conc). All issues were minor scoping points. The title now states the horizon-scale width and the fixed (c, e) plus learner-hypothesis conditions, and a test exhibits a positive-weight deviation event for the generic bound. No evidence of a defect was filed.
- Reviewer C: accept — The Lean statements are correct (mean-zero gated slot-IW increments, range s+1, P0092 Azuma, FO certificate with the copy's own estimate, combination into a true-loss certificate). All issues were about strength and disclosure; the revised title states horizon-scale width, fixed c and e, and the learner hypothesis, the limitations scope the result, and a positive-weight test was added. No evidence of a defect was filed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands