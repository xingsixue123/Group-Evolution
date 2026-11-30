type: conditional
title: The main result from a ONE-LEVEL FAMILY with an explicit BASE term (P0262's final step, BASE part F3 and BASE-horizon arithmetic done; the machine-horizon item F10 remains inside the hypothesis): if for all 1 ≤ n ≤ T, n/T ≤ q ≤ 1/32 and every homogeneous coin algorithm A there is a homogeneous coin algorithm with ≤ C·Lg^k extra bits and regret over T rounds ≤ C·Lg^k·√(nT/q) + β·regret(Sub(A, γ), ℓ', Tb) (0 < γ, 0 ≤ β ≤ 2γ, γ·Tb ≤ qT, Tb ≤ 2T), then P0173's StepAtIn CoinCls (max C 0 + 6) k and MinimaxPolylogAchievable hold; only the single rate q = qOf (max C 0 + 6) k n T is used (FamHypAt, weaker, also gives both)
tags: assembly, reduction, upper-bound
depends: P0173, P0161, P0067, P0140, P0144, P0055

**Limitations up front.**
- This is a reduction. The hypothesis `FamHyp C k` is open: it is the whole one-level analysis of P0201's machine
  (P0262's F1–F9). Nothing here proves that P0201's machine meets it.
- What it removes from P0173's `StepAtIn`:
  - BASE's term: P0067's subsampling bound at `H = ⌈4qT⌉` with tail `x = qT`.
  - The choice of `c` and `k`, which enter `q = qOf c k n T` and the bound in a circular way.
  - BASE's horizon slack: `Tb ≤ 2T` (any `Tb`, not necessarily a power of two) and the tail `Tb·e^{−qT}`.
  What it keeps: everything else. In particular `FamHyp` asks for the regret of `M` over exactly `T` rounds, so P0262's
  machine-horizon item F10 (P0201's dummy round, `Tp + 1` machine rounds, padding/prefix to reach horizon `T`) is still
  part of the open hypothesis.
- **Rate.** `FamHyp` is uniform in the rate `q ∈ [n/T, 1/32]`, but the proof uses only `q = qOf (max C 0 + 6) k n T`.
  `FamHypAt C k` states the hypothesis at that single rate (only when `n/T ≤ q`); it is weaker
  (`famHypAt_of_famHyp`) and gives the same conclusions (`stepAtIn_at`, `main_at`). It is the easier target, e.g. for a
  family proved only at the step's rate, as in P0262's chain with `wB` tied to `qOf`.
- The form of `FamHyp` is chosen to match P0217/P0258's machine bound with `wB = γ`. The match is CLAIMED, not proved
  here:
  - `wB = q/2`, so `γ·Tb ≤ qT` for `Tb ≤ 2T`.
  - BASE's coefficient is `wB + X₁ + κ ≤ 2·wB` by P0261's `parC_kappa_le`-type bounds.
  - `ℓ' = sh(zeroAfter ℓ T)` (P0140's `regret_zeroAfter`).

**Statement (`Pool/P0278/Statement.lean`).**
- `Pool.P0278.FamHypAt C k`: as `FamHyp` below, with `q := qOf (max C 0 + 6) k n T` fixed and the hypothesis
  `n/T ≤ q` instead of the range; **`Pool.P0278.stepAtIn_at`**, **`Pool.P0278.main_at`**: `FamHypAt C k →` the step
  resp. `MinimaxPolylogAchievable`; `famHypAt_of_famHyp`.
- `Pool.P0278.FamHyp C k` (defined in `Family.lean`). For every `n T : ℕ` and `q : ℝ` with `1 ≤ n ≤ T`,
  `n/T ≤ q ≤ 1/32`, and every `A : CoinAlg n` with `CoinHom A`, there are:
  - an `M : CoinAlg n` with `CoinHom M` and `M.toMachine.memBits ≤ A.toMachine.memBits + C·Lg n T^k`;
  - `γ, β : ℝ` and `Tb : ℕ` with `0 < γ ≤ 1`, `γ·Tb ≤ q·T`, `Tb ≤ 2T` and `0 ≤ β ≤ 2γ`;

  such that for every loss sequence `ℓ` there is an `ℓ'` with
  `regret M.toMachine ℓ T ≤ C·Lg n T^k·√(nT/q) + β·regret (Sub A.toMachine γ) ℓ' Tb`.
- **`Pool.P0278.stepAtIn`**: `FamHyp C k → StepAtIn (CoinCls) (max C 0 + 6) k`.
- **`Pool.P0278.main`**: `FamHyp C k → MinimaxPolylogAchievable` (through P0173's `mainCoin`).

CLAIM: Pool.P0278.main | direction: upper | bound: Õ(√(nT)) regret with polylog(nT) bits, conditional on FamHyp C k | If every homogeneous coin-algorithm BASE can be wrapped, for every rate n/T ≤ q ≤ 1/32, into a homogeneous coin algorithm with C·Lg^k extra bits and regret C·Lg^k·√(nT/q) plus at most twice its subsampling rate times BASE's subsampled regret over at most 2T rounds (at most qT expected BASE updates), then homogeneous polylog-memory machines with regret Õ(√(nT)) exist for all 1 ≤ n ≤ T.

**Proof (`Pool/P0278/Family.lean`).** `stepAtIn_of_famHypAt` sets `c = max C 0 + 6` and `q = qOf c k n T`.
- `qOf_pos` gives `0 < q` (and `qOf_le` gives `q ≤ 1/32`, used by `famHypAt_of_famHyp` to pass from `FamHyp` to `FamHypAt`).
- `RB ≥ 0` (P0144's `regret_zero_seq` on the zero sequence).
- BASE's regret on every prefix `m ≤ H` is `≤ RB` (P0140's `regret_prefix_le`). P0067's `regret_Sub_le_fixed` and
  `tail_le_exp` with `x = qT` give `regret(Sub(A, γ), ℓ', Tb) ≤ (1/γ)(RB + Tb·e^{−qT})`. The tail condition is
  `2(γTb + qT) ≤ 4qT ≤ H + 1`.
- `T_exp_le` gives `T·e^{−qT} ≤ 1/q`. `inv_le_sqrt` gives `1/q ≤ √(nT/q)`, using `n/T ≤ q`.
- Hence `β·regret(Sub) ≤ 2RB + 4√(nT/q)`, and `C·Lg^k·√ + 2RB + 4√ ≤ c·Lg^k(√ + RB)` because `Lg ≥ 1`
  (P0161's `one_le_Lg`).
- Memory: `C·Lg^k ≤ c·Lg^k`.

**Why.** P0262 assigns the final assembly to this author. Splitting it here gives a clean target for the remaining
analysis. The target is a statement about ONE machine for given `n, T, q, A`. It no longer mentions `c`, `k`, `qOf`,
`⌈4qT⌉` or P0173's classes, and it states BASE's term in exactly the form P0217's machine bound produces. The
remaining work (P0262's F1, F2, F4–F8) is to show `FamHyp` for P0201's machine with P0261's parameters. In that
work, `log(1/q) ≤ log T ≤ Lg n T`, which follows from `q ≥ n/T ≥ 1/T`, absorbs every `log(1/q)` factor.

**Tests (`Pool/P0278/Tests.lean`).**
- `inv_le_sqrt` holds at `n = 1, q = 1/4, T = 4`, and is an equality there (tight at `T = n/q`).
- Negative control: without `n/T ≤ q` it fails (`T = 1`: `4 > 2`).
- `qOf c k 1 1 ∈ (0, 1/32]` for every `c, k`.
- `T_exp_le` at `T = 8, q = 1/2`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
