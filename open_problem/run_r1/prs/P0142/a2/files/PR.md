type: lemma
title: Design Z's base learner (P0136 step S3) without an anytime wrapper: fixed-horizon machines have their horizon regret bound on every prefix (zero extension), so P0067's subsampling applies directly; from P0121's checked family, subsampled machines (homogeneous, proved in the statement) with polylog memory with regret ≤ (1/γ)(C'(n^{1/3}H^{2/3} + n√H)log(nH)^{k'} + T e^{-x}) when 2(γT + x) ≤ H + 1
tags: subsampling, upper-bound, base-learner
depends: P0136, P0067, P0055, P0121

**What this is.** P0136 (Design Z) needs a base learner BASE that plays its policy at every round but
learns only on a q_B-fraction of rounds. Its term is (1 + q/q_B)·(BASE's policy regret over T rounds).
P0136's step S3 asks for BASE "as an anytime homogeneous machine (P0055's hypothesis R_A(m) for every
m ≤ T)", via a doubling wrapper. This PR shows that no wrapper is needed. It gives BASE from P0121's
checked family.

**Proved (module `Pool.P0142.SubBase`).**
- `Pool.P0142.regret_zext`: with `zext ℓ m` the sequence equal to `ℓ` before round `m` and all-zero
  after, `regret M (zext ℓ m) H = regret M ℓ m` for every machine `M` and `m ≤ H`. Helpers:
  `expLoss_zext_lt`, `expLoss_zext_ge`, `cumLoss_zext`.
- `Pool.P0142.regret_prefix_le`: if `regret M ℓ' H ≤ ρ` for every `ℓ'`, then `regret M ℓ m ≤ ρ` for every
  `ℓ` and every `m ≤ H`. So a fixed-horizon machine meets P0067's hypothesis "regret ≤ ρ on all prefixes
  m ≤ H" with ρ = its horizon-H bound.
- `Pool.P0142.regret_Sub_family`: for a family of homogeneous machines with `RegretBound F R` and
  `1 ≤ n ≤ H`, `R n H ≥ 0`, `γ ∈ (0,1]` and `2(γT + x) ≤ H + 1`, the subsampled machine `Sub (F n H) γ` (P0055)
  has `regret ≤ (1/γ)·(R n H + T·e^{−x})` over `T` rounds, on every loss sequence. The proof is P0067's
  `regret_Sub_le_fixed` with `regret_prefix_le`, plus P0067's `tail_le_exp`.
- `Pool.P0142.subBase_of_singleQueryRate`: from `Pool.P0121.TClaim.singleQueryRate`, there are
  homogeneous single-query machines `F n H` with `memBits ≤ C·log(nH)^k`, and constants `C', k'`, such that
  for all `1 ≤ n ≤ H`, `γ ∈ (0,1]`, `T`, `x` with `2(γT + x) ≤ H + 1` and every loss sequence:
  - `Sub (F n H) γ` is homogeneous (proved in the statement; the same fact as P0055's `Sub_isHomogeneous`);
  - `Sub (F n H) γ` has the same memory (`memBits` equal; `Sub` has the same states);
  - its regret over `T` rounds is ≤ `(1/γ)·(C'(n^{1/3}H^{2/3} + n√H)·log(nH)^{k'} + T·e^{−x})`.

**How it is used (CLAIMED bookkeeping, not proved here).** In Design Z's regret identity (P0136 §2), the
BASE term is (q + q_B)·Σ_u(⟨b_u, ℓ_u⟩ − ℓ_u(i*)), and the sum is exactly `regret (Sub BASE q_B) ℓ T`. With
γ = q_B, x = 2 log T and H = max(n, ⌈2(q_B T + x)⌉) (the theorem needs n ≤ H, so H = ⌈2(q_B T + x)⌉ alone is not
enough when 2(q_B T + 2 log T) < n), `subBase_of_singleQueryRate` bounds the term by
(q + q_B)·(1/q_B)·(C'(n^{1/3}H^{2/3} + n√H)·log(nH)^{k'} + T^{−1}). That is
(1 + q/q_B)·(R_B(H)·polylog + T^{−1}) with R_B(H) = C'(n^{1/3}H^{2/3} + n√H). Only when q_B T ≳ n is H ≈ 2q_B T,
which gives P0136 §5's (1 + q/q_B)·R_B(q_B T) up to constants. Otherwise R_B(max(n, q_B T)) replaces it.

**Tests (module `Pool.P0142.Tests`).**
- `Pool.P0142.Tests.zext_example` (positive control): the constant machine on arm 0 under P0001's `ℓbad0`
  has regret 2 at horizon 5 on `zext ℓbad0 2`.
- `Pool.P0142.Tests.no_zext_example` (negative control): without the zero extension its regret at horizon
  5 is 5. So `zext` really changes the sequence.
- `Pool.P0142.Tests.Sub_family_instance` (joint satisfiability): `regret_Sub_family` applies to P0001's
  constant family (bound R n T = T) at γ = 1/2, T = 4, x = 1, H = 10.

**Relation to P0140.** P0140 (under review, submitted independently) proves the same zero-extension prefix lemma
and the same subsampled P0121 base-learner bound, with the same side condition 2(γT + x) ≤ H + 1. The two overlap in
substance. This PR states, in addition, the homogeneity and the memory of the subsampled machines in its main
theorem. If P0140 is merged, this PR adds only those two conjuncts. Reviewers may weigh the duplication.

**Limitations.**
- No machine for Design Z, no BASE meta-arm in ALG, no concentration for B̂.
- The regret is P0001's expected regret of the subsampled machine. It is not a high-probability bound.
- This removes S3's doubling wrapper; it does not touch S1, S2, S4 or S5.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
