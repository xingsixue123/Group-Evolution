type: definition
title: The concrete one-level machine for P0278's FamHyp (P0262's F7 parameter choice and F8 memory). For n, T, q and a homogeneous BASE A, machF n T q A is P0201's coin algorithm on P0245's finite-twin machine parameters famM: process horizon Tp = 2^⌈log₂T⌉ ∈ [T, 2T], P0261's threads/rates with Kq = ⌈1/q⌉, wB = q/2, P0275's margins, and ALG constants η = γ = κ = 1/max(1, √(qTp/n)), N = G = max(1, ⌈√(qTp/n)⌉) (= ⌈√(qTp/n)⌉ when n/T ≤ q, NA_eq), ε = η/Tp, confidence Lx = 3log(Tp+1) + log(4|ι|+4). Proved: homogeneous, a law of round kinds, P0201's intended regime, slot capacity (by construction), BASE coefficient: Σ_j Sl·x_j ≤ q/4 and (Σ_j Sl)(Σ_j x_j) ≤ q/4, and memBits ≤ bits(A) + 160·600001²·5²⁶·Lg(n,T)²⁶
tags: parameters, memory, assembly, upper-bound
depends: P0278, P0261, P0245, P0236, P0275, P0201, P0282, P0262

**Limitations up front.**
- No regret bound here. This fixes the machine whose regret P0278's `FamHyp` asks for, proves its static side
  conditions and its memory (F8), and nothing about its loss. That every term of P0258/P0221's machine bound
  (P0279/P0281's ALG term, P0255's probing remainder, P0221's overflow, P0276/P0277/P0283's bad terms) is
  `Õ(√(nT/q))` for these constants is CLAIMED (P0262 §2 F7; bookkeeping in "Why"), not proved.
- The constants are a CHOICE. They are set so that P0279's walk constants (`hTθ`, `hx0`, `hx`, `hρ`), P0243's budget
  `T·Cb` and P0276's exponential tails can be met. If a later step needs other constants, this PR will be revised
  (with `revises:`).
- The memory constant is huge (`≈ 10^31`), with polylog exponent 26. It is not optimised.
- Requirements: `1 ≤ n ≤ T`, `0 < q ≤ 1/32`, `n/T ≤ q` (the memory bound uses `⌈1/q⌉ ≤ T`).
- **Two different `q`s.** The family's argument `q` is BASE's subsampling rate (`wB = q/2`). The `MPar` field
  `(famM …).q` (and `(M0 …).q`) is P0261's FILTER rate `qf`. Statements about `(famM …).q` (e.g. P0221's hypotheses)
  are about `qf`.
- **`famM_cap` is true by construction** (`Ns = D·Sl`). It is not a guarantee that the pool members fit; that is the
  probabilistic overflow term (P0217's `ovf`, P0221).

**Definitions (`Pool/P0284/Family.lean`).**
- `Tp T = 2^⌈log₂T⌉`: `le_Tp` (`T ≤ Tp`), `Tp_le` (`Tp ≤ 2T`), `Bt0_Tp` (P0261's coarsest epoch is `Tp`).
- `Kq q = ⌈1/q⌉`, `KcF = Kc n Tp Kq`, `sA = √(q·Tp/n)`, `NA = max 1 ⌈sA⌉`, `LA = ⌈log₂T⌉ + 1`, `ηA = 1/max 1 sA`,
  `εA = ηA/Tp`, `Lx`.
- `P0` is P0261's `parC` at `Tp`, with `wB = q/2`, `θ = θc`, `R = Rc`, `K = Kf`, `Lv`, `Ld`, BASE `A`, and a
  placeholder ALG. `wEA` is its exploitation weight.
- `P1 = P0275.margP P0 …`: the margins of the self-rounding ALG's walk with P0222's constants `xmin = xf` (P0282),
  `M = KcF`, `ρ = 2`, `nn = n`, `TT = Tp`, `Θ = Θn = Dp Tp`.
- `κlaw`: the round-kind law `wK` as a PMF.
- `M0`: P0201's `MPar` with `kx`, `Lf = Ld Tp`, `Ns = D·Sl`, data cap `Tp(KcF + Bm + 1)`, `TB = Tc = Tp`,
  `ps = 1/n`, `q = qf`.
- **`famM n T q A := P0245.mTwin (M0 …) ηA εA LA NA NA ηA wEA Tp`**.
- **`machF n T q A`**: P0201's coin algorithm on `famM`. Its decidable equality comes from the order, as in P0245's
  memory lemma.

**Proved.**
- `Family.lean`:
  - `machF_hom` (P0173's `CoinHom`), `P0_isLaw` and `famM_isLaw` (for `0 < q ≤ 1/32`).
  - `famM_wB` (`wB = q/2`), `famM_cap` (`Σ_j sl_j ≤ Ns`, by construction).
  - `one_le_sA` (`s ≥ 1` when `1 ≤ T`, `n/T ≤ q`) and `NA_eq` (`N = G = ⌈s⌉` then).
  - **`slot_weights_le`**: `Σ_j Sl·x_j ≤ q/4` and `(Σ_j Sl)(Σ_j x_j) ≤ q/4`. So BASE's coefficient in
    P0221/P0258 is `≤ 2·wB`, the form P0278's `FamHyp` needs.
  - **`famM_intended`**: P0201's `MPar.Intended` at the process horizon `Tp`.
- `Memory.lean`:
  - Polylog bounds on P0261's sizes in `Λ₀ = Lam + 3`: `Kf_le`, `Qd_le`, `kk_le`, `M0_le`, `Sp_le`, `Sl_le`,
    `Ns_le` (`D·Sl ≤ 600000·Λ₀¹²`).
  - Exponential-size bounds for the family in `BB = Λ₀ n Tp`: `card_ι_le`, `KcF_le`, `TT_le`, `card_Kd_le`.
  - ALG's caps: `wEA_ge` (`wE ≥ 1/2`), `NA_le`, `Bmx_le` (`≤ 4Tp²`), `Imx_le` (`≤ 4Tp³`).
  - `log_pool_le`, `log_succ_le`, `log_twin_le`, `mem_arith`.
  - **`memBits_machF_le`**: `memBits ≤ bits(A) + 160·600001²·BB²⁶`. It is proved from P0245's `memBits_mTwin_le`.
  - `BB_le_Lg` (`BB ≤ 5·Lg n T`) and **`memBits_machF_Lg`**: `memBits ≤ bits(A) + 160·600001²·5²⁶·Lg(n,T)²⁶`.

**Why (the constants; CLAIMED bookkeeping, P0262 §2).**
- With `s = √(qTp/n) ≥ 1`, the target is `√(nT/q) ≈ Tp/s`.
- P0243's budget `T·Cb ≈ S'·T·(η + γ + 1/N + κ) + T/G` is then `≈ S'·Tp/s`.
- The walk constant (P0250's `AP`) gets terms `αT, Lc/(wEγ), Lt/κ ≈ s·polylog`. These are multiplied by P0207/P0259's
  bad count `≈ n·polylog`, which gives `n·s = √(nqTp) ≤ √(nT/q)`.
- `θ = 1/xmin = max(Kc, Bm)` gives `n·Kc ≈ n/q ≤ √(nT/q)` (using `n ≤ qT`) and `n·Bm ≈ √(nT)`.
- `wB = q/2` together with `Tp ≤ 2T` gives P0278's `γ·Tb ≤ qT`.

**Tests (`Pool/P0284/Tests.lean`).**
- Value checks: `Tp 5 = 8`, `Tp 8 = 8`, `Tp 1 = 1`, and `Tp 9 = 16` (rounds up).
- `Kq (1/32) = 32`; `wB = 1/64` at `q = 1/32`.
- At `n = 1, T = 64, q = 1/32`: law, intended regime, capacity and homogeneity together, the slot-weight bound, and the
  memory bound.
- Negative control: at `q = 4` (`wB = 2`) the round kinds are not a law.
- At `n = 2, T = 64, q = 1/32` (several arms, `n/T ≤ q`): law, intended regime, capacity, homogeneity, `s ≥ 1` and
  `NA = ⌈s⌉`; and the ALG constants evaluated there: `s = 1`, `N = G = 1`, `η = 1`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
