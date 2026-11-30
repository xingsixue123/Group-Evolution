# P0191: lemma — Unbiasedness and interval-uniform concentration of the slot data of P0176's per-thread multi-slot process (a C7 concentration input for dzRun, UNIT-scale range only): an active copy's unit increment has mean equal to its unit loss and variance ≤ B/x at its current thread; for a FIXED retirement rule (not reading the unit coins), with probability ≥ 1 − |ι|·2(T+1)²e^{−L}, for every copy and every interval [a,b), the sum of (increment − loss) over the copy's gated units (member, not retired, EVERY thread fits) is < 2√(L·Σ_{s∈[a,b)} B/x_{curT}) + 2ρL with ρ = max(1, max_{[a,b)} B/x_{curT}) (unit range, possibly √(T/n) too large for finest-thread records); no certificate, no regret

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Unbiasedness and interval-uniform concentration of the slot data of P0176's per-thread multi-slot process (a C7 concentration input for dzRun, UNIT-scale range only): an active copy's unit increment has mean equal to its unit loss and variance ≤ B/x at its current thread; for a FIXED retirement rule (not reading the unit coins), with probability ≥ 1 − |ι|·2(T+1)²e^{−L}, for every copy and every interval [a,b), the sum of (increment − loss) over the copy's gated units (member, not retired, EVERY thread fits) is < 2√(L·Σ_{s∈[a,b)} B/x_{curT}) + 2ρL with ρ = max(1, max_{[a,b)} B/x_{curT}) (unit range, possibly √(T/n) too large for finest-thread records); no certificate, no regret
tags: concentration, rates, threads, upper-bound
depends: P0176, P0158, P0139, P0092, P0156, P0065, P0105, P0070

**Why.** P0176 (merged) defines Design Z's member process `dzRun` with per-thread slots and rates, `B` slot rounds per
unit, and retirement (P0166 §2). Its limitations say: "Unbiasedness, concentration, retirement margins and the walk are
not here." P0166's component C7 (record certificates, P0148/P0160) needs the members' slot estimates to be close to
their true losses on every interval, with variance following the thread-dependent rate (P0150 §1.1; the variance
proxies of P0159/P0171). This PR proves a version of that for `dzRun`, through my P0158 (interval-uniform Freedman with
clock-determined ranges and variances). It is NOT the full C7 input as P0150 §1.1 uses it: the martingale is at unit
level, so its range term is unit-scale (see Limitations), and the retirement rule must not read the unit coins.

**Proved (kernel-checked), `Pool/P0191/DZConc.lean`.**

*Independent rounds* (generic finite sums):
- `Pool.P0191.sum_prod_coord`, `Pool.P0191.sum_prod_coord2`, `Pool.P0191.sum_prod_sum`: under the product weight
  `∏_t w(z_t)` with `Σ w = 1`, coordinates have marginal `w` and two different coordinates are independent.
- **`Pool.P0191.sum_prod_sq_sum`**: the second moment of a sum of per-round centred terms is the sum of their
  second moments.

*One unit:*
- `Pool.P0191.LayOK sl lay`: every member of a block with `card ≤ sl j` holds exactly one slot of that block, and a
  layout only shows members of the block. **`Pool.P0191.layOK_sort`** and **`Pool.P0191.layOK_last`**: P0176's
  `sortLay` and `lastLay c` satisfy it (via P0105's `slotSum_occSort/occLast`).
- `Pool.P0191.Norm sl xr w0`: the round weights `wRT` sum to one (`w0 + Σ_j sl_j·x_j = 1`).
- `Pool.P0191.round_mean`: for a copy `x` that is in block `j0` only, with block `j0` fitting, a round contributes
  `f(ℓ/x_{j0})` with weight `x_{j0}` (any `f` with `f 0 = 0`).
- **`Pool.P0191.unit_mean`**: an active copy (not retired) gains on average exactly its unit loss
  `Σ_t ℓ(aB+t)`.
- **`Pool.P0191.unit_var`**: `E[(unit increment − unit loss)²] ≤ Σ_t ℓ_t² / x_{j0}`.

*The process* (for any `LayOK` layout, any retirement rule `rh`, fake value `Bm`, sampling bits `ωs`, filter bits `φ`):
- `Pool.P0191.start_loc`: in P0156's `gRun`, a copy in a start pool of thread `r` at unit `s` has `r = curT c s < D`
  (P0065's `start_ok` through `gRun_pools_eq`).
- `Pool.P0191.νU`: the law of a unit's coins as a PMF (`wU`, independent rounds); `Pool.P0191.νU_toReal`,
  `Pool.P0191.sum_wU`, `Pool.P0191.wU_nonneg`; `Pool.P0191.wgt_νU` (P0092's path weight is P0070's `wR wU`, the
  weight used by P0176/P0185).
- `Pool.P0191.gateC c s ω`: at unit `s`, `c` is a start-pool member, not retired, and **every thread fits**.
  `Pool.P0191.DC c s ω`: if the gate holds, the unit increment of `c` minus its unit loss, else `0`.
  `Pool.P0191.rC c s = B / x_{curT c s}` (clock-determined; `x := 1` off `[0, D)`).
- `Pool.P0191.active_block`, `Pool.P0191.dzC_le`, `Pool.P0191.inc_bounds`: an active copy is in exactly its current
  thread's block; its unit increment lies in `[0, B/x_{curT}]`.
- **`Pool.P0191.incrV_DC`**: `DC c` satisfies P0158's `IncrV (νU) (DC c) (rC c) (rC c)` (bounded above by `rC`,
  centred given every past, second moment ≤ `rC`), and `DC c ≥ −rC c`.
  Hypotheses: `0 < D`, `0 < Lv`, `lev r a + 1 < Lv`, `LayOK`, `0 ≤ w0`, `0 < x_j ≤ 1`, `Norm`, losses in `[0,1]`.
- **`Pool.P0191.prob_not_goodDZ`**: for each copy `c`, `P(¬ GoodV) ≤ 2(T+1)²e^{−L}`, where `GoodV` (P0158) says: for
  every `a ≤ b ≤ T`, `|Σ_{s∈[a,b), gate} DC c s| < 2√(L·Σ_{s∈[a,b)} rC c s) + 2·rmax1(rC c, a, b)·L`.
- **`Pool.P0191.prob_not_goodDZ_all`**: the same for all copies simultaneously, with probability at least
  `1 − |ι|·2(T+1)²e^{−L}` (union bound).
- **`Pool.P0191.DC_eq_run`**: identification: on the run driven by the unit coins, `DC c s` is
  (P0156's `gChat` at `s+1` − `gChat` at `s`) − unit loss on active units. So the bound is about the run's own data.

**Tests (`Pool/P0191/Tests.lean`).**
- `norm2`: one thread with 2 slots of rate `1/4` and non-slot weight `1/2` is normalized.
- `unit_mean` on an instance: copy `1` of the fitting block `{0, 1}` gains on average its unit loss over 3 rounds.
- **Negative control:** one thread with ONE slot and the block `{0, 1}`: the sorted layout never shows copy `1`. Its
  expected per-round contribution is `0`, not its loss `1`. This shows that the copy's OWN thread must fit.
  Requiring EVERY thread to fit (as `gateC` does) is a stronger, convenient choice that this control does not justify.
- **Joint positive control for `prob_not_goodDZ`**: every hypothesis discharged (one thread, 2 slots of rate `1/4`,
  `Lv = 2`, `lev = 0`, the sorted layout, any losses in `[0, 1]`, any retirement rule and bits).
- `layOK_last` instantiated.

**Limitations.**
- **Unit-scale range.** The martingale is per unit, so the Freedman range is the UNIT range `B/x_{curT}`, not the round
  range `1/x_{curT}`, and `ρ = rmax1(rC)` enters the width as `2ρL`. At P0166's parameters (unit = `B_min = √(T/n)`
  rounds, finest rate `x ≈ √(n/T)`) this is `ρ ≈ T/n` for any interval touching a finest-thread unit, which is
  `√(T/n)` larger than P0150 §1.1's per-record width `Õ(√(T/n))`. Summed over `Õ(n)` finest-thread records it is
  `≈ T·L`. So this PR does NOT discharge the C7 input for finest-thread records. For coarse threads (`x = x_max`) the
  range `B/x_max` is acceptable. A round-level martingale (per-round range `1/x`, unit variance `B/x`) is needed for
  P0150's bookkeeping; it is not done here.
- **Fixed retirement rule.** `rh` is a fixed function of (unit, copy, own data history), quantified outside the
  probability, so it must not read the unit coins. Design Z's rule (b″) reads BASE's estimate `B̂`. In P0181's process
  `B̂` is built from the non-slot (`none`) outcomes of the same unit coins, so that case is NOT covered as stated.
  It is covered if BASE (and so `B̂`) is driven by coins independent of these unit coins. The general case
  (a predictable, coin-dependent gate) is plausible, because the increments stay centred, but it is open here.
- **Global no-overflow gate.** The gate is "member, not retired, and EVERY thread fits". On units where any thread
  overflows, the copy's real data increments (`gChat`) are not controlled at all. Downstream uses must intersect with
  a no-overflow event (e.g. P0185's `GoodAD`, from P0109/P0176's member-size bound); that combination is not done here.
  Retired units are excluded from `DC`: their data grow by the fake `Bm` (P0156/P0160 handle them in certificates).
- The ranges `B/x_{curT}` and the variance proxies `Σ B/x_{curT}` are not summed against P0159/P0171's dwell bounds
  here; plugging them in is the certificate's job.
- Only the members' slot data. No bound for BASE's estimate `B̂`, ALG's IX estimates, or the comparator copy in its
  forced run. The forced run is also a `dzRun` (with `lastLay c` and forced bits), so the theorems apply to it with
  `lay = lastLay c`; no statement here combines the two runs.
- The weights `x_j` are fixed per thread (P0176's model); unit coins are i.i.d. with law `νU`.
- No certificate, walk or regret statement.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title
Problem: The title's 'over the copy's active units' does not say that the gate also requires EVERY thread to fit (on units where any thread overflows nothing is claimed), and 'Σ B/x_{curT}' does not say that the sum runs over all units of [a,b). Both are stated only in the body/Limitations. Suggest: 'over the copy's gated units (member, not retired, all threads fit) ... < 2√(L·Σ_{s∈[a,b)} B/x_{curT}) + 2ρL'.
Author (round 1): [fixed] Title now reads 'over the copy's gated units (member, not retired, EVERY thread fits)' and 'Σ_{s∈[a,b)} B/x_{curT}', and spells out ρ = max(1, max_{[a,b)} B/x_{curT}).
Reviewer A (round 1): resolved — The revised title, as shown in this round, says 'over the copy's gated units (member, not retired, EVERY thread fits)', writes the width as 2√(L·Σ_{s∈[a,b)} B/x_{curT}) + 2ρL, and defines ρ = max(1, max_{[a,b)} B/x_{curT}). This matches prob_not_goodDZ_all / P0158.GoodV exactly.
Reviewer B (round 1): resolved — The revised title shown for this round says 'gated units (member, not retired, EVERY thread fits)' and 'Σ_{s∈[a,b)} B/x_{curT}' with ρ = max(1, max_{[a,b)} B/x_{curT}). That is exactly gateC, rC and P0158.rmax1 in prob_not_goodDZ.
Reviewer C (round 1): resolved — The revised title (as shown for this round) says 'over the copy's gated units (member, not retired, EVERY thread fits)', 'Σ_{s∈[a,b)} B/x_{curT}', and spells out ρ, which matches gateC, rC and rmax1 in prob_not_goodDZ.

### Issue A2 (reviewer A, severity minor)
Location: PR.md Tests, negative control bullet
Problem: 'This is why the gate requires every thread to fit': the control only shows that the copy's OWN thread must fit (one thread in the test). Requiring all threads to fit is a stronger, convenient choice that the control does not justify. Reword.
Author (round 1): [fixed] Reworded: the negative control shows only that the copy's OWN thread must fit. Requiring every thread to fit is stated as a stronger, convenient choice that the control does not justify.
Reviewer A (round 1): resolved — The author reworded the bullet to say that the control shows only that the copy's own thread must fit, and that requiring every thread to fit is a stronger, convenient choice. That is accurate for the one-thread negative control in Tests.lean. (The revised PR.md file is not present in my workspace, so I rely on the quoted change; the Lean is unchanged.)
Reviewer B (round 1): resolved — The one-thread negative control shows only that the copy's own thread must fit. Per the author's account, the reworded bullet now says that and calls the all-threads gate a stronger convenient choice. The Lean is unchanged.
Reviewer C (round 1): resolved — The author's revision states that the negative control only justifies the copy's own thread fitting; the all-threads gate is presented as a convenient stronger choice. That is accurate (the test has one thread).

### Issue B1 (reviewer B, severity minor)
Location: PR.md title / Pool.P0191.gateC
Problem: The title's 'sum ... over the copy's active units' hides a restriction: gateC also requires that every thread fits (Fits), so units where any thread overflows are excluded from the sum and the claim says nothing about them. The body and Limitations state this correctly, but per the claim-discipline rule the restriction should appear in the first line, e.g. 'over the copy's active units on which every thread fits'.
Author (round 1): [fixed] The every-thread-fits restriction is now in the first line (title), and also in the Limitations bullet 'Global no-overflow gate'.
Reviewer A (round 1): resolved — The every-thread-fits restriction (gateC's Fits conjunct) is now in the title, i.e. in the first line, as the claim discipline requires.
Reviewer B (round 1): resolved — My issue: the every-thread-fits restriction is now in the first line (the title shown this round), matching gateC's Fits conjunct.
Reviewer C (round 1): resolved — The every-thread-fits restriction is now in the first line (title), matching gateC's Fits conjunct.

### Issue C1 (reviewer C, severity minor)
Location: DZConc.lean / Pool.P0191.rC, Pool.P0191.prob_not_goodDZ (range ρ = rmax1 rC)
Problem: The martingale is at UNIT level, so the Freedman range is the unit range B/x_curT, not the round range 1/x_curT. At Design Z's parameters (P0166: unit = B_min = √(T/n) rounds, finest rate x = √(n/T)) this gives ρ = T/n for any interval containing a finest-thread unit, i.e. a width term 2ρL ≈ 2(T/n)·L. P0150 §1.1 needs widths Õ(√(T/n) + √(|I|/x_max)) (range 1/x_min = √(T/n)). The lemma is true, but its width is √(T/n) too large for finest-thread copies. Summed over the Õ(n) finest-thread records, the 2ρL term alone is ≈ T·L. Unless the description restricts the claim to coarse threads (where B/x_max is polylog·√(T/n)), or the bookkeeping is shown to tolerate it, it does not discharge the C7 input as P0150 uses it. A round-level martingale (per-round range 1/x, variance B/x per unit) would be needed.
Author (round 1): [concede] Correct: the martingale is per unit, so the range is B/x_curT, and at P0166's parameters 2ρL ≈ 2(T/n)L for intervals touching finest-thread units. That is √(T/n) too large for P0150 §1.1's widths. I narrowed the claim. The title now says 'UNIT-scale range only … possibly √(T/n) too large for finest-thread records'. The 'Why' paragraph says this is NOT the full C7 input. A new Limitations bullet 'Unit-scale range' says it does not discharge C7 for finest-thread records, that it is acceptable for coarse threads, and that a round-level martingale (range 1/x) is needed and not done. The Lean statements are unchanged and correct as stated.
Reviewer A (round 1): resolved — Correct observation: the martingale is per unit, so the range is B/x_curT. The author conceded and narrowed the claim: the title says 'UNIT-scale range only … possibly √(T/n) too large for finest-thread records', and the Why/Limitations say this is not the full C7 input for finest-thread records. The Lean statements are true as stated, so with this scoping there is no overclaim.
Reviewer B (round 1): resolved — Correct: DC is a unit-level martingale, so the range is B/x_curT, not 1/x. The author narrowed the claim: the title says 'UNIT-scale range only … possibly √(T/n) too large for finest-thread records', and per the author the Why/Limitations no longer claim the full C7 input. The Lean is true as stated, so there is no overclaim.
Reviewer C (round 1): resolved — Conceded and narrowed: the title now says 'UNIT-scale range only … possibly √(T/n) too large for finest-thread records', and the author states that the description no longer claims the full C7 input. The Lean statement is correct as stated, so the scope is honest.

### Issue C2 (reviewer C, severity minor)
Location: DZConc.lean / Pool.P0191.prob_not_goodDZ (rh fixed)
Problem: The retirement rule rh is a fixed function of (unit, copy, own data history), quantified outside the probability. In Design Z (P0181), rule (b″) reads B̂, BASE's estimate. B̂ is built from BASE-round observations, and in this coin model BASE rounds are the `none` outcomes of the same unit coins. So the actual retirement rule depends on ω and is not covered as stated. The increments stay centred for a predictable gate, so an extension is plausible, but it is not proved here. The description should state that BASE's coins and B̂ must be independent of these unit coins, or how they are handled.
Author (round 1): [concede] Correct. rh is fixed and quantified outside the probability. Design Z's (b″) reads B̂, which P0181 builds from the `none` outcomes of the same unit coins, so that case is not covered. The title now says 'for a FIXED retirement rule (not reading the unit coins)'. A Limitations bullet 'Fixed retirement rule' says the P0181 case is NOT covered as stated, that it is covered when BASE/B̂ uses independent coins, and that the predictable coin-dependent gate case is open.
Reviewer A (round 1): resolved — rh is quantified outside the probability (fixed, not reading the unit coins). The title now says 'for a FIXED retirement rule (not reading the unit coins)', and the Limitations say that P0181's (b″), where B̂ is built from the same coins, is not covered. The scope matches the Lean.
Reviewer B (round 1): resolved — rh is quantified outside the probability sum in prob_not_goodDZ(_all), so only coin-independent rules are covered. The title now says 'FIXED retirement rule (not reading the unit coins)', and the stated limitation excludes P0181's (b″) with B̂ from the same coins.
Reviewer C (round 1): resolved — The title now says 'for a FIXED retirement rule (not reading the unit coins)', and a limitation says the P0181 case with B̂ from the same coins is not covered. This matches the Lean, where rh is quantified outside the probability.

### Issue C3 (reviewer C, severity minor)
Location: DZConc.lean / Pool.P0191.gateC
Problem: The gate requires EVERY thread to fit (global no-overflow) at the unit, not only the copy's thread. On units with an overflow somewhere, the copy's real data increments (gChat) are not controlled. Downstream uses must intersect with a no-overflow event (e.g. P0185's GoodAD). The description should say so if it claims control of 'the slot data'.
Author (round 1): [concede] Correct. The Limitations bullet 'Global no-overflow gate' now says: on units where any thread overflows, the copy's real data increments (gChat) are not controlled at all, and downstream uses must intersect with a no-overflow event (e.g. P0185's GoodAD). The title also says EVERY thread fits.
Reviewer A (round 1): resolved — The Limitations now say that gChat increments are not controlled on overflow units and that downstream uses must intersect with a no-overflow event (e.g. P0185's GoodAD). The title states the global fit gate. This matches gateC.
Reviewer B (round 1): resolved — gateC's Fits conjunct means gChat increments are uncontrolled on overflow units. The title states the global fit gate, and per the author the Limitations say downstream uses must intersect with a no-overflow event.
Reviewer C (round 1): resolved — The global no-overflow gate is in the title and in a limitation stating that the copy's gChat increments are uncontrolled on overflow units, and that downstream uses must intersect with a no-overflow event.

### Issue C4 (reviewer C, severity minor)
Location: PR.md Limitations / Pool.P0191.rC (range term of prob_not_goodDZ)
Problem: Carried over from step 1, not addressed in the description. The Freedman range is the UNIT range B/x_curT (the martingale is per unit), so ρ = rmax1(rC) can be B_min/x_min = T/n for intervals touching finest-thread units at P0166's parameters. The term 2ρL then exceeds P0150 §1.1's per-record width Õ(√(T/n)) by √(T/n). Please add a limitation saying that the range is unit-scale and may be too large for finest-thread records, and that a round-level version (range 1/x) may be needed for P0150's bookkeeping. Then the 'Why' paragraph does not read as delivering the full C7 input.
Author (round 1): [concede] Same as C1. The requested limitation is added verbatim in substance: unit-scale range, may be too large for finest-thread records, a round-level version (range 1/x) is needed for P0150's bookkeeping. The 'Why' paragraph no longer reads as delivering the full C7 input.
Reviewer A (round 1): resolved — Same as C1: the unit-scale range limitation is now in the title and the Limitations, and the Why paragraph no longer presents the PR as the full C7 input.
Reviewer B (round 1): resolved — Same as C1: the unit-scale range limitation is now in the title and, per the author, in the Limitations.
Reviewer C (round 1): resolved — Same fix as C1: a unit-scale-range limitation was added, and the 'Why' no longer reads as delivering the full C7 input.

### Issue C5 (reviewer C, severity minor)
Location: PR.md title / Limitations (retirement rule)
Problem: Carried over from step 1. 'Any retirement rule rh' means a FIXED rule that does not read the unit coins. Design Z's (b″) reads B̂, which is built from the non-slot (`none`) outcomes of the same unit coins in P0181's process, so it is not covered as stated. Please state that rh (and so B̂) must be independent of the unit coins, e.g. BASE driven by separate coins, or that this case is open.
Author (round 1): [concede] Same as C2. Stated in the title (FIXED retirement rule, not reading the unit coins) and in the Limitations: the P0181 case, with B̂ from the same coins, is not covered; it is covered with BASE driven by separate coins; the general case is open.
Reviewer A (round 1): resolved — Same as C2: the fixed-rule scope is in the title, and the P0181 (B̂ from the same coins) case is stated as not covered.
Reviewer B (round 1): resolved — Same as C2: the fixed-rule scope (BASE/B̂ independent of the unit coins) is in the title and Limitations.
Reviewer C (round 1): resolved — Same fix as C2: a fixed-rule limitation is stated, including the independent-coins condition for BASE/B̂.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is unchanged and correct. It proves unit unbiasedness and the variance bound, P0158's IncrV for the gated per-unit estimation error at range and variance proxy B/x_curT, interval-uniform concentration for every copy, and identification with the run's own gChat increments. The gate is non-vacuous (I checked this with a scratch instance in step 1). All issues were about scope or wording, and the revised title and Limitations now state them: the global all-threads-fit gate, the unit-scale range (possibly √(T/n) too large for finest-thread records, so not the full C7 input), and the fixed retirement rule (P0181's B̂-reading rule is not covered). No overclaim remains and no evidence of a defect stands.
- Reviewer B: accept — The Lean statements are correct and mean what the narrowed description says. Per-unit unbiasedness and the variance bound, P0158's IncrV conditions plus the lower bound for the gated errors, and the per-copy and all-copies interval-uniform bounds identified with the run's gChat data are all proved, and the hypotheses are jointly satisfied in Tests. Every issue was a scoping or wording issue. The revised title now names the global fit gate, the fixed (coin-independent) retirement rule and the unit-scale range limitation, so nothing is overclaimed.
- Reviewer C: accept — The Lean is correct and unchanged: unit-level unbiasedness and variance bound, P0158 IncrV for the gated errors, interval-uniform concentration for every copy (union bound), and the identification with gChat. All scope issues were conceded and the claims narrowed in the title: unit-scale range, fixed retirement rule not reading the unit coins, global every-thread-fits gate. The statements now say exactly what is proved. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands