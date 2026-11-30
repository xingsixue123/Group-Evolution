type: lemma
title: Prefix regret by zero padding (every fixed-horizon P0001 bound holds on all prefixes), and a kernel-checked subsampled base learner for P0136's Design Z (its open step S3): some homogeneous polylog-memory family F (P0121's, as the witness) tuned for horizon H ≥ n and updated with probability γ has regret ≤ (1/γ)(max 0 (C'(n^{1/3}H^{2/3} + n√H)log(nH)^{k'}) + T·e^{−x}) over T rounds when 2(γT + x) ≤ H + 1; the subsampled machines are homogeneous with ≤ C·log(nH)^k bits
tags: subsampling, base, upper-bound, infrastructure
depends: P0001, P0055, P0067, P0121, P0136

**Limitations up front.**
- Small infrastructure step. It settles only P0136's open step S3 (BASE's policy regret over all rounds while it
  learns on a q_B-subsample). P0136's other open steps (S1 walk with (b″)-ends, S2 pool sizes and bad points with (b″),
  S4 concentration, S5 machine) are untouched. No new rate.
- The base rate is P0121's `Õ(n^{1/3}T^{2/3} + n√T)`. That is why P0136's bookkeeping stops at n ≤ T^{2/7}.
- `subBase_regret` bounds BASE's expected regret when it is run **alone** as `Sub (F n H) γ` (P0055). In Design Z
  BASE plays on its own rounds and its policy is also played on empty slots. That BASE's state process is exactly
  `Sub`'s (its update coin is the round-type coin "this is a BASE round") is part of the Design Z machine, not done here.

**Proved** (`Pool/P0140/Base.lean`).
- `Pool.P0140.zeroAfter ℓ m`: `ℓ` on rounds `< m`, then all losses `0`.
- `Pool.P0140.regret_zeroAfter`: for `m ≤ H`, `regret M (zeroAfter ℓ m) H = regret M ℓ m`, for every P0001 machine
  `M` (time-dependent machines included). The state law before round `m` reads only `ℓ` before `m` (P0055's
  `stateDist_congr`), and padded rounds cost `0` to the machine and to every arm. Helper lemmas:
  `Pool.P0140.expLoss_zeroAfter_lt`, `Pool.P0140.expLoss_zeroAfter_ge`, `Pool.P0140.cumLoss_zeroAfter`.
- `Pool.P0140.regret_prefix_le`: if `regret M ℓ H ≤ ρ` for **every** `ℓ`, then `regret M ℓ m ≤ ρ` for every `ℓ` and
  every `m ≤ H`. This is exactly the prefix hypothesis of P0067's `regret_Sub_le_fixed`, now available for any
  fixed-horizon learner, e.g. P0121's. It answers the "anytime base" concern of P0094 (O7) and P0136 (S3): no anytime
  or doubling wrapper is needed.
- `Pool.P0140.memBits_Sub`: `Sub A γ` has `A`'s memory (same states, `rfl`).
- **`Pool.P0140.subBase_regret`**: there is a family `F` of homogeneous single-query machines with
  `MemoryBound F C k` (P0121's family is the witness) and constants `C', k'` such that for all `1 ≤ n ≤ H`, `0 < γ ≤ 1`, every `ℓ`,
  `T` and `x` with `2(γT + x) ≤ H + 1`:
  `regret (Sub (F n H) γ) ℓ T ≤ (1/γ)·(max 0 (C'(n^{1/3}H^{2/3} + n√H)·log(nH)^{k'}) + T·e^{−x})`.
  The proof combines P0121's `TClaim.singleQueryRate`, `regret_prefix_le` and P0067's `regret_Sub_le_fixed` and
  `tail_le_exp`. The statement only asserts `∃ F` with these properties; P0121's family is the witness inside the
  proof, so downstream users get exactly the listed properties, not other facts about P0121's machine.
- **`Pool.P0140.subBase`**: the same bound packaged with the properties of the analysed machines themselves: for
  `1 ≤ n ≤ H` and `0 < γ ≤ 1`, `Sub (F n H) γ` is homogeneous, has `memBits ≤ C·log(nH)^k` (via `memBits_Sub` and
  `MemoryBound F C k` at `(n, H)`), and satisfies the regret bound. The memory is polylog in the **tuning horizon H**,
  hence polylog in `nT` only when `H ≤ poly(T)` (e.g. `H ≤ T`); the statement itself allows any `H ≥ n`.

**Use in P0136.** Take γ = q_B, x = log T and H = ⌈2(q_B T + log T)⌉. Two side conditions must be checked by the user:
- **n ≤ H** (a hypothesis of `subBase_regret`), i.e. n ≤ ⌈2(q_B T + log T)⌉. It holds when q_B ≥ n/(2T); for smaller
  q_B the theorem does not apply. At P0136 §5's parameters (q_B = T^{−(1−α)/5}, n = T^α) it holds for large T, since
  q_B T = T^{(4+α)/5} ≥ T^α.
- **H ≤ T** for the memory to be polylog in nT. It holds when 2(q_B T + log T) + 1 ≤ T, e.g. q_B ≤ 1/4 and T large;
  it fails for q_B close to 1/2 or more (then use H = T and the polylog(nH) bound directly).

Under these, BASE's policy regret over all T rounds is `Õ(R(2 q_B T)/q_B + 1/q_B)` with R = P0121's rate, and P0136's
BASE term `(q + q_B)·Reg(BASE)` is `Õ((1 + q/q_B)·R(2q_B T))`, as used in P0136 §5.

**Tests** (`Pool/P0140/Tests.lean`).
- `zeroAfter` keeps the prefix and zeroes the rest.
- `regret_zeroAfter` is checked on a concrete case (the padded sequence has regret 1 = the prefix regret).
- **Negative control** `Pool.P0140.Tests.fixed_seq_not_enough`: the constant machine on arm 0 has regret 0 over 2
  rounds on `ℓneg`, but regret 1 on the first round. So a bound for one sequence does not give the prefix bound on
  that sequence: `regret_prefix_le` needs its hypothesis for all sequences.
- The side condition `2(γT + x) ≤ H + 1` is satisfiable (`Pool.P0140.Tests.subBase_hyp_example`), and `subBase` is
  instantiated with every hypothesis discharged at n = 1, H = 3, γ = 1/2, T = 2, x = 1
  (`Pool.P0140.Tests.subBase_instance`). At such small values the bound exceeds the trivial `regret ≤ T` (P0121's
  constant is astronomical); it is sublinear only asymptotically (H ≈ 2(γT + x), x = log T, T → ∞).
- `memBits_Sub` is checked on the constant machine.
