type: lemma
title: P0228's good-event remainder restD bounded by per-thread counts (pathwise, on no-overflow): copies ending their active window in thread j number ≤ S'·(C_j + N_j) (C_j = #{t<T : canonT t = j}, N_j = #{t<T : some index of ι (potential copy, sampled or not) has entry round t and entry thread j}, S' = Σ_j sl_j); a copy ending in thread j ≥ 1 lives ≤ Σ_{i∈[j,Θn]} Bt(i−1) rounds (P0171 occupancy); its margin MOfW ≤ Λbar_j + Wocc(len_j) + widV(len_j·cB, max 1 cB, L) (P0222); hence restD ≤ Σ_j x_j·S'(C_j+N_j)·Mb_j + per-thread credit slack with |Wj| ≤ S'·C_j, and E_T[[G]·restD] ≤ that bound for v ≥ 0 (good_restD_le); margins clock-bounded (Λ x c ≤ Λbar(curT x c), Λbar antitone) and ALG slacks r ≤ Rb are HYPOTHESES; no parameter choice, no rate
tags: counting, threads, probing, upper-bound
depends: P0223, P0228, P0222, P0171, P0065

**What it is.** P0228's `slot_expect` leaves `E_T[[G]·restD]`, where `restD` (P0228) is P0223's pathwise bound without
the absorbed κ term: the end-rate term `Σ_x rate_x(b x − 1)·(MOfW_x + Bmin)` plus, per thread, the credit slack
`x_j·(S'ρ₀(2|Wj j|+1) + S'·V + S'c√T√(2|Wj j|+1) + Σ_{Wj j} r⁺)`. This PR bounds `restD` by deterministic per-thread
counts, which is the shape P0150's bookkeeping charges (x_j × number of copies × lifetime-scale margin).

**Declarations.**
- `Pool.P0238.endIn j`: copies entering before `T`, active before `T`, whose current thread at the end of the active
  window `[E x, bOf x)` is `j`. `endIn_cases`: such a copy started in thread `j` (`thr0 x = j`) or jumped into it
  (a pair of P0223's `Wj j`). `card_endIn_le`: `#endIn j ≤ S'·(C_j + N_j)`.
- `Pool.P0238.end_term_le`: the end-rate term is `≤ Σ_j x_j·S'(C_j + N_j)·Mb_j` whenever `MOf_x + Bmin ≤ Mb_j` for every
  copy ending in `j` (`Mb ≥ 0`, `x ≥ 0`); inactive copies contribute 0 (P0223's `rateD_inactive`), active ones
  `x_{curT}` (P0223's `rateD_active`).
- `Pool.P0238.life_le`: for `j ≥ 1` and entry threads `≤ Θn`, a copy in `endIn j` has `bOf x − E x ≤ Σ_{i∈[j,Θn]} Bt(i−1)`
  (its current thread stays in `[j, thr0 x]`; P0171's `card_curT_eq_le` per thread). `lenOf Θn T Bt j` is this bound
  for `j ≥ 1` and `T` for `j = 0`.
- `Pool.P0238.rmax1_const_le`, `Pool.P0238.MOfW_le`: with `Λ x c ≤ Λbar (curT x c)` (`Λbar ≥ 0`, antitone in the thread
  index) and P0222's occupancy hypotheses, `MOfW ≤ Λbar j + Wocc(len) + widV(len·cB, max 1 cB, L)` for a copy ending in
  `j` with lifetime `≤ len`.
- **`Pool.P0238.restD_le`**: on no overflow before `T`, with the hypotheses above, `ρ₀, c ≥ 0`, slacks `r ≤ Rb`
  (`Rb ≥ 0`): `restD ≤ Σ_j x_j·S'(C_j + N_j)·(Λbar j + Wocc(len_j) + widV(len_j·cB, max 1 cB, L) + Bmin)
  + Σ_j x_j·(S'ρ₀(2S'C_j + 1) + S'·V[0,T) + S'c√T√(2S'C_j + 1) + S'C_j·Rb)` (P0223's `card_Wj_le_canon`).
- `Pool.P0238.good_le`: if `restD ≤ Bd` on every no-overflow path (`Bd ≥ 0`) and `G` implies no overflow, then
  `E_T[[G]·restD] ≤ Bd` (the form of P0228's good term).
- **`Pool.P0238.good_restD_le`**: the composition `good_le ∘ restD_le` with `v ≥ 0` (which makes the count bound
  `≥ 0`): `E_T[[G]·restD] ≤` the explicit count bound of `restD_le`, for every event `G` implying no overflow.
- **About `N_j`.** In the Lean, `N_j = #{t < T : ∃ y, E y = t ∧ thr0 y = j}` ranges over ALL indices `y` of `ι`
  (potential copies; the sampling bits `ωs` are not read), i.e. rounds at which some index of `ι` has its entry round in
  thread `j`. It is `≤ T/Bt_j` only if `ι`'s entry times for thread `j` lie on that thread's boundaries (a schedule
  fact, not proved here).
- Tests (all show **parameter-hypothesis satisfiability**, not a computed run): `lenOf_zero`, `lenOf_one` (= 6 for
  `Bt ≡ 3`, threads 1..2), `rmax1_const_instance`; an `example` of `restD_le` on P0203's `parL` (`Λ = −1`, excluded by
  P0228's consumer); `parΛ_consumer` + an `example` of `restD_le` on P0223's `parΛ` (`Λ = 1 ≥ 0`, `cB·wB = 1`: the
  instance is compatible with P0228's `slot_expect`); `fits_par2` + an `example` of `restD_le` on P0223's two-thread
  `par2` (`D = 2`, `Bt = (2,1,…)`, rates `(1/4, 1/8)`, `M = 8`, `ρ = 2`), with Fits discharged for every run;
  `lenOf_par2` (computed lifetime bound `2` for a copy ending in thread 1, consistent with P0223's `curT_jump`);
  `hρ_fails_par2` (parameter negative control: P0171's growth hypothesis fails for `ρ = 1` on `par2`). **Not tested:**
  a run with a nonempty `endIn` (the jump branch of `endIn_cases`, `life_le` on an actual copy); exhibiting one needs
  unfolding P0194's pool process on a concrete coin path.

**Limitations.** Deterministic; no probability (the good-event probabilities are in P0228's `badTerm`). The counts
`C_j`, `N_j` and `lenOf` are not evaluated for P0150's schedule here (C_j ≈ T/Bt_j and N_j ≈ #entry rounds of thread j
are clock facts); the margin clock bound `Λbar` and the ALG slack bound `Rb` (for `r` from `AlgOK`) are hypotheses.
For `j = 0` the lifetime bound is the horizon `T`. No rate is claimed.
