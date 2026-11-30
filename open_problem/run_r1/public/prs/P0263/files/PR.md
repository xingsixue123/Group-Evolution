type: lemma
title: P0256's split remainder at machine level (P0246 with restDsplit: regret_le_absorbedS) and the fine-thread part in closed form for halving epochs: Σ_{j∈fine} x_j·S'·(T/Bt_j + 1)·2Bt_j (fine_total_le); no parameter choice, no bound on goodTermS's other parts
tags: assembly, upper-bound, probing
depends: P0256, P0246, P0234, P0233, P0223, P0065, P0244

**What is proved.**

1. `Pool.P0263.regret_le_absorbedS`: P0246's machine-level bound (`regret_le_absorbedP`) with P0228's remainder `restD`
   replaced by P0256's split remainder `restDsplit`. That remainder has P0239's capped end term, P0162's credit
   lemma on the non-fine threads, and the window bound on the threads in an arbitrary decidable set `fine`. For
   P0201's machine `mach m` and a best arm `i` in hindsight:
   `regret(T+1) ≤ 1 + T·E_arr[ovf] + (wB + X₁ + κ)·regret(Sub(BASE, wB), ℓ(·+1), T)
    + E_arr[(1 − κ/wE)·algT_i + goodTermS + (X₁ + κ)·T·badTermP]`,
   with `κ = (Σ_j sl_j)(Σ_j x_j)` and `X₁ = Σ_s x_s`. The budgets `v` and `r` may depend on the array and on the
   coin path, as in P0246. `Pool.P0263.goodTermS` is P0246's `goodTermP` with `restDsplit` in place of `restD`.
   `Pool.P0263.slot_expectS'` is P0256's `slot_expect_split` with its right-hand side named.
   With `fine = ∅`, `restDsplit` is P0239's capped remainder `restDcap` (P0256's `restDsplit_none`), and
   `restDcap ≤ restD` (P0239's `restDcap_le_restD`). So the bound is P0246's with `restD` replaced by `restDcap`.
   It implies P0246's bound, but that implication is not stated in Lean here.
2. `Pool.P0263.card_canonT_le`: under P0065's `BtHyp`, `#{t < T : canonT t = j} ≤ T/Bt_j + 1` (restarts of thread `j`;
   `Pool.P0263.dvd_of_canonT`: a round whose canonical thread is `j` is a multiple of `Bt_j`).
3. `Pool.P0263.sum_Bt_le`: if `2·Bt(k+1) ≤ Bt k` for `k + 2 ≤ N` (halving epochs), then `Σ_{k∈[j+1,N]} Bt(k−1) ≤ 2·Bt_j`.
4. `Pool.P0263.fine_total_le`: P0256's `fine_le` (fine part ≤ `Σ_{j∈fine} x_j·S'·C_j·Σ_{k∈[j+1,Θn]} Bt(k−1)`) in closed
   form for halving epochs below `Θn`: the fine part is `≤ Σ_{j∈fine} x_j·S'·(T/Bt_j + 1)·(2·Bt_j)`.

**Why it matters.** P0256 fixed the linear-in-T credit charge of the finest threads, but only pathwise and in
P0233's per-array form. This PR carries it to the machine level, which is the form the final assembly consumes, and
evaluates the fine part. Informally (CLAIMED, arithmetic not done here): each fine thread costs about `4S'·x_j·T`
when `Bt_j ≤ T`. For rates `x_j ≈ n·Bt_j/T` that is `≈ 4S'·n·Bt_j`. So if the fine threads are those with
`Bt_j ≤ B_min ≈ √(T/n)`, the whole fine part is `≈ 8S'·√(nT)` (geometric sum).

**Limitations.**
- Nothing bounds the rest of `goodTermS`: the capped end terms, the coarse-thread credit slack, the shift term
  `S'·(Σ_{fine} x_j)(ρ₀ + V[0,T) + c√T)`, and their expectation.
- The parameter family (P0244/P0261) is not instantiated.
- `badTermP`, `ovf` and `algT` are not bounded here.
- The bound is informative only when `κ ≤ wE`.
- `fine_total_le` needs halving epochs below `Θn` and entry threads `≤ Θn`. P0244's dyadic `Bt` satisfies halving
  (test `sum_Bt_P0244`).

**Tests** (`Pool/P0263/Tests.lean`):
- Joint satisfiability of `regret_le_absorbedS` on P0234's informative instance `mpK`, with a path-dependent `v`
  and every thread fine.
- `BtHyp` and the restart count on P0223's `par2`.
- The halving sum on P0244's epochs for `T = 16`.
- Joint satisfiability of `fine_total_le` on P0223's `par2` (`Θn = 1`, thread `1` fine, Fits from P0238's
  `fits_par2`, `BtHyp` from `btHyp_par2`).
- Negative control `no_halving`: with constant epochs the geometric bound fails.
