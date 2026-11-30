type: lemma
title: P0194's probing term at thread-dependent rates, pathwise, with P0209's window, monotonicity and check hypotheses discharged (P0215 windows, rate = slot weight of the current thread on fitting rounds, P0219 checks with LIFETIME-scale widths and the largest margin over the window) and the credit term bounded via P0162 (jumps grouped by destination thread, multiplicity ≤ Σ_j sl_j, jump count ≤ Σ_j sl_j · #thread-j restarts): Σ_u Σ_s x_s(slotVal − bPol) ≤ Σ_x rate_end·(ΛM + widths + Bmin) + (Σ_j sl_j·Σ_j x_j)·(BASE − ALG)[0,T) + per-thread slack; ALG's interval guarantees (vs BASE, vs each copy over its active window), the good events and no overflow are HYPOTHESES; no expectation
tags: probing, threads, process, upper-bound
depends: P0194, P0209, P0215, P0219, P0162, P0154, P0203, P0216, P0191, P0176, P0065

**What it is.** P0166's C9, probing part, for the per-thread process P0194 (the main Design-Z line). P0209 proved
`Pool.P0209.probe_totalD_le`: the probing term (P0217's `slotT` integrand, P0210's slot part) is at most
`Σ_x [rate_x(b x − 1)·(M x + Bmin) + credit_x]` under four hypotheses (rate vanishes off the active window `[E x, b x)`,
rate nondecreasing on it, true gap at check boundaries ≤ `M x`, windows inside `[0,T)`). This PR discharges all of them
on the event "every thread fits before T ∧ P0203's slot good event ∧ P0216's B̂ good event", and then bounds the credit
term with P0162's `jump_cost_threads`.

**Declarations (RateD.lean).**
- `Pool.P0223.rateD_inactive`: a copy that is not active at `u` has P0209 rate 0 (layouts place only block members).
- `Pool.P0223.rateD_active`: if every thread fits at `u` (`Fits`) and the layouts place each member once
  (P0191's `LayOK`), an active copy's rate is `xr` of its current thread `curT x u` (`curT_lt`: that thread is < D).

**Declarations (PathD.lean).**
- `Pool.P0223.bOf`, `Pool.P0223.win_facts`: the end of a copy's active window from P0215's `active_interval`
  (`E x` if never active before `T`); a copy entering before `T` is active before `T` exactly on `[E x, bOf x)`.
- `Pool.P0223.ΛM` (`Λ_le_ΛM`, `ΛM_nonneg`): the largest rule margin `Λ x c` over `c ∈ [E x, e)`.
- `Pool.P0223.MOfW L e x := Pool.P0219.MOfB P L (ΛM P e x) x e`: margin over the window plus slot and B̂ widths over
  `[E x, e)` (lifetime scale, not horizon scale).
- `Pool.P0223.probe_pathD`: with `0 < L`, `0 < Bmin`, `LayOK`, rates `xr j > 0` and **antitone in the thread index**,
  `cB ≥ 0`, margins `Λ ≥ 0`, `Fits` at every `t < T` and the two good events on `pre P ω T`:
  `Σ_{u<T} Σ_s xr_s(slotVal − bPol) ≤ Σ_{x: E x<T} [rateD(bOf x − 1)·(MOfW (bOf x) x + Bmin) + Σ_{t∈(E x, bOf x)}
  (rate jump at t)·(lead of x over BASE on [E x,t))⁺]`. Proof: P0209 with window from P0215, monotonicity from
  `rateD_active` + `curT_mono` + antitone rates, check bound from `Pool.P0219.check_bound` plus monotonicity of the
  widths (`Pool.P0219.widV_mono2`, `rmax1_mono`).

**Declarations (CreditD.lean).**
- `Pool.P0223.jump_unique`: after entry a copy enters a given thread at most once (`curT` nonincreasing).
- `Pool.P0223.Wall`, `Pool.P0223.Wj`, `Pool.P0223.key`, `Pool.P0223.sum_wall_eq`: the credit sum over pairs
  (copy, round) equals the sum over the jumps grouped by destination thread (no thread change ⇒ no rate change).
- `Pool.P0223.jmp_bounds`: a jump into thread `j` lies in `[0, xr j]`.
- `Pool.P0223.card_active_le`, `Pool.P0223.mult_le`: when threads fit, #active copies ≤ `S' := Σ_j sl j`, so the lead
  windows `[E x, t)` of the jumps into one thread have multiplicity ≤ `S'`.
- `Pool.P0223.card_Wj_le` (≤ #copies entering before T), `Pool.P0223.canonT_of_mem_Wj` (a jump into `j` happens at a
  round with `canonT t = j`), `Pool.P0223.card_Wj_le_canon`: `|Wj j| ≤ S'·#{t < T : canonT t = j}`.
- `Pool.P0223.credit_D`: with `1 ≤ T`, the fits, rates as above, **`hint`** (ALG within `ρ₀ + V[a,b) + c√(b−a)` of
  BASE on every interval of `[0,T)`) and **`hA`** (ALG's policy loss ≤ copy `x`'s loss + `r x t` over every window
  `[E x, t)`, `t ≤ T`, on which `x` is active): credit ≤ `(S'·Σ_j xr j)·Σ_{u<T}(bPol − aPol) + Σ_j xr j·(S'ρ₀(2|Wj j|+1)
  + S'·V[0,T) + S'c·√T·√(2|Wj j|+1) + Σ_{i∈Wj j} (r i)⁺)` (P0162 `jump_cost_threads` + P0154 `lead_le`).
- `Pool.P0223.probe_credit_pathD`: `probe_pathD` + `credit_D` in one statement.
- Tests: `parL_margin_neg` (negative control: P0194's test instance has `Λ = −1`, excluded by `hΛ0`), `probe_credit_instance`
  (all parameter hypotheses hold on `parΛ = {parL with Λ := 1}`; the run-dependent ones remain hypotheses). **On `parΛ`
  there is ONE thread (`D = 1`), so no copy changes thread, every `Wj` is empty and the credit part is identically 0
  there**; this instance tests only the probe/window/check half. The credit half is exercised at the CLOCK level on a
  two-thread instance `par2` (`D = 2`, thread 0 restarting every 2 rounds, rates `x₀ = 1/4 ≥ x₁ = 1/8`):
  `curT_jump` (the copy is in thread 1 at round 1 and in thread 0 at round 2, a genuine jump), `jump_round_canon`
  (`canonT 2 = 0`, the fact behind `canonT_of_mem_Wj`), `only_jump` (`jump_unique` instantiated: round 2 is the only
  entry into thread 0), `rates_jump` (rates positive and antitone, and the jump value `x₀ − x₁ = 1/8 ∈ (0, x₀]`, the
  shape of `jmp_bounds`), `layOK_par2`, `params_par2` (all parameter hypotheses of `probe_credit_pathD` hold with
  `D = 2`). **Not exhibited:** a full process RUN in which the copy is actually active across the jump (so a nonempty
  `Wj` with `jmp > 0` computed from `rateD`), nor joint satisfiability of the run-dependent hypotheses (`hfit`, the
  `GoodV` events, `hint`, `hA`) on a run with an active copy; those would require unfolding P0194's pool process
  (merges, filters, rule (b″)), which these tests do not do.

**Why lifetime-scale widths and ΛM.** With P0150's rates x_j = n·B_j/T, horizon-scale widths (P0219's `MOf`, uniform
`Λb`) charge a copy that lives only in a fine thread x_j·√(T/x_max), about n√T in total, which would destroy the
√(nT) bookkeeping; widths over `[E x, b x)` and the margin actually used are what P0150's per-thread count needs.

**Limitations.** Pathwise only: fits, the two good events, `hint` and `hA` are hypotheses (probabilities: P0203,
P0216; ALG's guarantees: P0212/P0220/P0186 line, not combined). No expectation and no conversion to P0217's `slotT`
(per-round prefix form). The end term `Σ_x rate_end·(MOfW + Bmin)` and `Σ_{Wj} r⁺` are not bounded by counts here
(needs P0171 occupancy and per-thread copy counts). Requires margins `Λ ≥ 0` and rates antitone in the thread index.
