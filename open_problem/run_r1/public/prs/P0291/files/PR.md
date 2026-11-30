type: lemma
title: The ALG term of P0284's one-level machine is Õ(√(nT/q)) (P0262's F7, ALG piece, step 2 of 2; evaluation of P0290's algT_famM_raw): for 1 ≤ n ≤ T and n/T ≤ q ≤ 1/32, E_arr[algT(famM, Tp)] ≤ 5·10¹⁵·Λ²⁸·√(nT/q) + wE·Tp·E_arr[ovf], with Λ = Lam(n, Tp) + 3 ≤ 5·Lg(n, T) (P0284's BB_le_Lg)
tags: parameters, expectation, assembly, upper-bound
depends: P0290, P0284, P0287, P0281, P0282, P0261, P0259, P0266, P0243, P0278

**Limitations up front.**
- Only the ALG term of P0258's machine bound. The probing remainder `goodTermP2` (P0289 step 1, evaluation open),
  the bad term `badTermP` (P0276/P0277/P0283 with P0287's no-fit bound) and the final assembly into P0278's
  `FamHyp` are not done here.
- The overflow average `E_arr[ovf]` is left as a term. P0287's `Tp_mul_ovf_famM` gives `Tp·E_arr[ovf] ≤ 1/(Tp+1)`.
- The constants are crude: `5·10¹⁵` and exponent `28`. They are not optimised.
- The statement uses P0290's scoped decidable-equality instance (`open scoped Pool.P0290`), as P0290 explains.

**The bound (`Pool/P0291/Eval.lean`).** Write `Λ = BB n T`, `Q = √(nT/q)`, `s = √(q·Tp/n)` (`s ≥ 1`, P0284's
`one_le_sA`).
- Polylog atoms:
  - `Dn_le`, `Lv_le`, `Ld_le`, `Rc_le`, `LA_le`: each is `≤ Λ` (`LA ≤ Λ + 1`).
  - `Sl_le_r`, `Sp_le_r`, `s0_le_r`, `Ns_le_r`: P0284's polylog sizes.
  - `Lx_le`: `Lx ≤ 12Λ`.
  - `logSpec_le`: `log|Spec(Option ι, LA)| ≤ 12Λ`.
- Scale (`n_div_q_le`, `one_div_q_le`, `Q_ge_one`, `sqrt_le_Q`, **`s_facts`**). All use `n/T ≤ q`.
  - `n/q ≤ Q` and `1/q ≤ Q`.
  - `√(n·X) ≤ 2Q` for `X ≤ Tp/q`.
  - `n·s`, `s`, `Tp/s`, `√(Tp/n)` and `n·√(Tp/n)` are all `≤ 2Q`.
- Constants:
  - `KcF_le_r`: `Kc ≤ 4.8·10⁶·Λ¹³/q`.
  - `Bm_le_r`: `Bm ≤ √(Tp/n)`.
  - `θc_le_r`: `θc ≤ 4.8·10⁶·Λ¹³/q + √(Tp/n)` (`θc = max(Kc, Bm)`, with `KcF_le_r`'s bound in place of `Kc`).
- ALG and walk constants:
  - `ηA_eq`: `η = 1/s`.
  - `αT_le`: `αT ≤ 70Λ²s`. The rounding `ε = η/Tp` makes P0226's horizon term `2εTp/η = 2`.
  - **`APF_le`**: `AP ≤ 10⁹Λ¹⁶(1/q + √(Tp/n) + s)`.
  - **`BPF_le`**: `BP ≤ 31000Λ⁸√(1/q)`.
  - `BPF_sqrt_le`: `BP·√(nTp) ≤ 62000Λ⁸Q`.
  - **`nAPF_le`**: `n·AP ≤ 5·10⁹Λ¹⁶Q`.
- Terms of P0281's right-hand side:
  - **`countF_le`**: `count ≤ 4·10⁵·n·Λ¹²`. Here `ps = 1/n`, and Bernoulli's inequality bounds the filter factor:
    `(1−qf)^{Kf·D·(2Ld+1)} ≥ 1 − 1/(64·Rc) ≥ 1/2`, because `qf = 1/Qd`.
  - **`TCbF_le`**: `Tp·Cb ≤ 10⁷Λ¹²Q`. It uses `cb_arith`: `Cb ≤ 8(S'+1)/s` for `η = γ = κ = 1/s`, `N = G ≥ s` and
    `wE ∈ [1/2, 1]`.
  - **`TtailF_le`**: `Tp·tails ≤ 5/4`, since `e^{−Lx} = 1/((Tp+1)³(4|ι|+4))`.
  - `ovfBF_le`: `ovfB ≤ 1/(Tp+1)²` (P0287's `ovfB_le`).
  - **`coarseF_le`**: `coarseSum ≤ Λ(4n·AP + 4BP√(nTp))`. Each coarse level has `Tp ≤ n·Bt_j`, and `coarse_term`
    gives `(Tp + Bt_{j−1})·2(AP + BP√Bt_j)/Bt_{j−1} ≤ 4n·AP + 4BP√(nTp)`.
  - Nonnegativity: `CbF_nonneg`, `coarseF_nonneg`.
- Combination: `comb_arith`, `fin_arith` and `alg_final_arith` (abstract real inequalities), then
  **`algT_famM_le`**.

**Why.** P0278 needs regret `≤ C·Lg^k·√(nT/q) + (BASE term)` for P0284's machine. This is P0262's bookkeeping for
the ALG term, now checked. `θ = max(Kc, Bm)` contributes `n·Kc ≈ n/q ≤ √(nT/q)` (using `n ≤ qT`) and
`n·Bm ≤ √(nT)`. ALG's `1/η ≈ s` terms, multiplied by P0207/P0259's bad count `≈ n`, contribute `n·s = √(nqTp)`. The
`√`-part `BP ≈ √Kc` with the coarse/fine split contributes `√(nTp·Kc) ≈ √(nT/q)·polylog`. P0243's budget gives
`Tp·Cb ≈ Tp/s = √(nTp/q)`.

**Tests (`Pool/P0291/Tests.lean`).**
- `cb_arith` at `s = N = w = 1`, `S = 0`: the budget is `47/8 ≤ 8`.
- `coarse_term` at `n = 2`, `Tp = 8`, epochs `4 ≤ 8`: `12 ≤ 24`.
- `algT_famM_le` applied at `n = 2`, `T = 64`, `q = 1/32`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
