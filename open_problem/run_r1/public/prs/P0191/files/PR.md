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
