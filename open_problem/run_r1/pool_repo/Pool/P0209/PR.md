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
