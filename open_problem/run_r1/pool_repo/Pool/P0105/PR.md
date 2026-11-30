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
