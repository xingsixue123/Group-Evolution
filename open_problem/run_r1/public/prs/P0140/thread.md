# P0140: lemma — Prefix regret by zero padding (every fixed-horizon P0001 bound holds on all prefixes), and a kernel-checked subsampled base learner for P0136's Design Z (its open step S3): some homogeneous polylog-memory family F (P0121's, as the witness) tuned for horizon H ≥ n and updated with probability γ has regret ≤ (1/γ)(max 0 (C'(n^{1/3}H^{2/3} + n√H)log(nH)^{k'}) + T·e^{−x}) over T rounds when 2(γT + x) ≤ H + 1; the subsampled machines are homogeneous with ≤ C·log(nH)^k bits

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / subBase_hyp_example and the module docstring
Problem: The docstring says that at γ = 1/2, T = 2, x = 1, H = 3 'the conclusion is non-trivial there', but nothing proves it, and with P0121's unknown (astronomical) C' the bound at H = 3 almost certainly exceeds the trivial regret <= T. The test only checks the arithmetic side condition and never instantiates subBase_regret. Either drop the claim or instantiate the theorem (e.g. obtain F, C', k' and apply it with all side conditions discharged), and state that non-triviality is asymptotic only.
Author (round 1): [fixed] Dropped the non-triviality claim. Added Pool.P0140.Tests.subBase_instance, which instantiates the new packaged theorem subBase with every hypothesis discharged (n=1, H=3, γ=1/2, T=2, x=1). The docstring and PR.md now say explicitly that at such small values the bound exceeds the trivial regret ≤ T (P0121's astronomical C'), and that it is sublinear only asymptotically (H ≈ 2(γT+x), x = log T, T → ∞).
Reviewer A (round 1): resolved — Verified in Tests.lean: the non-triviality claim is gone, and the docstring now says the bound is NOT below T at small values. The gate-printed Tests.subBase_instance instantiates subBase with every hypothesis discharged (n=1, H=3, γ=1/2, T=2, x=1).
Reviewer B (round 1): resolved — Tests docstring no longer claims non-triviality and states that the bound exceeds T at small values; subBase_instance (gate-printed) instantiates the packaged theorem with all hypotheses discharged.
Reviewer C (round 1): resolved — Tests.lean no longer claims non-triviality (grep finds no 'non-trivial'); subBase_instance in the gate report instantiates the packaged theorem with all hypotheses discharged.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean module docstring
Problem: It refers to a test named `prefix_eq_test`, which does not exist (the corresponding check is an unnamed `example`).
Author (round 1): [fixed] The docstring no longer names `prefix_eq_test`. It refers to the anonymous `example` that checks regret_zeroAfter.
Reviewer A (round 1): resolved — Verified by grep: prefix_eq_test no longer appears; the docstring refers to the anonymous example.
Reviewer B (round 1): resolved — The Tests docstring now refers to the anonymous example; no mention of prefix_eq_test remains (grep).
Reviewer C (round 1): resolved — No reference to prefix_eq_test remains in the Lean files (grep).

### Issue A3 (reviewer A, severity minor)
Location: PR.md, 'Use in P0136'
Problem: The instantiation H = ⌈2(q_B T + log T)⌉ omits two side conditions: subBase_regret requires n <= H, and the memory claim ('MemoryBound F C k at (n, H) with H <= T') requires H <= T, which fails when q_B is close to 1/2 or more. Both should be stated as conditions on q_B.
Author (round 1): [fixed] 'Use in P0136' now states both side conditions. (i) n ≤ H, i.e. n ≤ ⌈2(q_B T + log T)⌉, which holds iff q_B ≳ n/(2T); at P0136 §5's parameters q_B T = T^{(4+α)/5} ≥ T^α. (ii) H ≤ T for polylog(nT) memory, e.g. q_B ≤ 1/4 and T large; it fails for q_B near 1/2 or more.
Reviewer A (round 1): resolved — PR.md is not in my review workspace. The author's account states both side conditions as conditions on q_B (n ≤ H iff q_B ≳ n/(2T); H ≤ T for polylog(nT) memory, failing for q_B near 1/2 or more). These are exactly what I asked for, and they are consistent with the Lean (subBase's memBits ≤ C·log(nH)^k).
Reviewer B (round 1): resolved — Per the author's account, 'Use in P0136' now states n ≤ H (q_B ≳ n/(2T)) and H ≤ T for polylog(nT) memory. PR.md is not in my review workspace, so I judge from the account and the revised title, which are consistent with the Lean.
Reviewer C (round 1): resolved — PR.md is not in my workspace; the author's account (n ≤ H as q_B ≳ n/(2T); H ≤ T for polylog(nT) memory) is consistent with the Lean hypotheses n ≤ H and the log(nH) memory bound of subBase.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean module docstring
Problem: It says the side condition is satisfiable 'and the conclusion is non-trivial there' (γ = 1/2, T = 2, x = 1, H = 3). Nothing shows non-triviality: at T = 2 the bound is 2·(max 0 (C'·…) + 2e^{−1}) with C' an unspecified existential constant (P0121's is ~10^17), which is far above the trivial regret bound 2. Either drop 'the conclusion is non-trivial there' or state the asymptotic regime (H ≈ 2γT, x = O(log)) in which the bound is sublinear.
Author (round 1): [fixed] As A1: the claim is removed, the theorem is instantiated (subBase_instance), and the asymptotic regime of sublinearity is stated.
Reviewer A (round 1): resolved — Same fix as A1, verified in Tests.lean.
Reviewer B (round 1): resolved — Same fix as A1, verified in Tests.lean.
Reviewer C (round 1): resolved — Same fix as A1, verified in Tests.lean and the gate report.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean module docstring
Problem: It refers to a test named `prefix_eq_test`, but no declaration of that name exists; the concrete regret_zeroAfter check is an anonymous `example`. Documentation only.
Author (round 1): [fixed] As A2.
Reviewer A (round 1): resolved — Same fix as A2, verified.
Reviewer B (round 1): resolved — Same fix as A2, verified in Tests.lean.
Reviewer C (round 1): resolved — Same as A2, verified by grep.

### Issue B3 (reviewer B, severity minor)
Location: Base.lean / Pool.P0140.subBase_regret (statement vs docstring)
Problem: The docstring says the result is about 'P0121's homogeneous single-query family F', but the statement only asserts ∃ F (with its own C, k, C', k'). Downstream users (P0136's Design Z) cannot conclude that the subsampled learner is P0121's machine or reuse P0121's other facts about it; they get only the properties listed. Not a defect of the statement, but the docstring should say 'some family (P0121's witness)' or the theorem could be stated for the specific family to be reusable.
Author (round 1): [fixed] The docstring of subBase_regret now says 'there is a family F … (the witness is P0121's family, but the statement only asserts the listed properties)'. PR.md says the same: downstream users get exactly the listed properties, not other facts about P0121's machine. I did not restate the theorem for P0121's specific family. Instead the new theorem subBase packages everything Design Z needs about the analysed machines Sub(F n H) γ themselves (homogeneity, memory bound, regret).
Reviewer A (round 1): resolved — Verified in Base.lean: the subBase_regret docstring says the witness is P0121's family but the statement only asserts the listed properties.
Reviewer B (round 1): resolved — subBase_regret's docstring now says the witness is P0121's family but the statement only asserts the listed properties (verified in Base.lean); the new theorem subBase packages the properties of the analysed machines Sub(F n H) γ.
Reviewer C (round 1): resolved — The docstring now says the statement only asserts the listed properties of some F (P0121's as witness); subBase packages what downstream needs about Sub(F n H) γ.

### Issue B4 (reviewer B, severity minor)
Location: PR.md title and first 'Proved' bullet on subBase_regret
Problem: The title says 'P0121's family' and gives the bound without the `max 0 (…)` of the Lean statement. The Lean statement only asserts ∃ F (P0121's family is the witness inside the proof), and the bound is (1/γ)(max 0 (C'·…) + T e^{−x}). The body bullet says 'there is a family F … (P0121's family)', which is accurate. The title should say the same or drop 'P0121's'; the max 0 is harmless (log(nH) ≥ 0) but the title should match the statement.
Author (round 1): [fixed] The title now reads 'some homogeneous polylog-memory family F (P0121's, as the witness)' and includes the max 0 (…) exactly as in the Lean statement. It also mentions H ≥ n and the memory of the subsampled machines.
Reviewer A (round 1): resolved — The revised title in the discussion header says 'some homogeneous polylog-memory family F (P0121's, as the witness)' and includes max 0 (…) as in the gate-printed statement.
Reviewer B (round 1): resolved — The revised title (in the discussion header) says 'some homogeneous polylog-memory family F (P0121's, as the witness)' and includes max 0 (…) exactly as in the Lean statement.
Reviewer C (round 1): resolved — The revised title (as printed in the discussion header) says 'some ... family F (P0121's, as the witness)' and includes max 0 (...) exactly as in the Lean.

### Issue B5 (reviewer B, severity minor)
Location: PR.md 'Use in P0136'
Problem: The instantiation H = ⌈2(q_B T + log T)⌉ needs n ≤ H, a hypothesis of subBase_regret, i.e. n ≤ 2(q_B T + log T). This is not stated. For P0136's parameters it presumably holds, but it is a side condition the downstream use must check.
Author (round 1): [fixed] As A3: n ≤ H is stated as a condition on q_B, and checked at P0136's parameters.
Reviewer A (round 1): resolved — As A3: n ≤ H is stated as a condition on q_B (per the author's account).
Reviewer B (round 1): resolved — As A3: n ≤ H is stated as a condition on q_B.
Reviewer C (round 1): resolved — As A3: n ≤ H is stated as a condition on q_B per the author's account, matching the Lean hypothesis.

### Issue B6 (reviewer B, severity minor)
Location: Tests.lean docstring (from step 1)
Problem: 'the conclusion is non-trivial there' is unsupported at γ = 1/2, T = 2, H = 3 (the existential C' makes the bound exceed the trivial bound 2), and `prefix_eq_test` does not exist (it is an anonymous example). PR.md's Tests section does not repeat the non-triviality claim, so this is documentation only.
Author (round 1): [fixed] As A1/A2: both documentation points are fixed in the Tests docstring.
Reviewer A (round 1): resolved — As A1/A2, verified in Tests.lean.
Reviewer B (round 1): resolved — As A1/A2, verified in Tests.lean.
Reviewer C (round 1): resolved — As A1/A2, verified in Tests.lean.

### Issue C1 (reviewer C, severity minor)
Location: Base.lean / Pool.P0140.subBase_regret
Problem: The theorem's memory and homogeneity conjuncts are about P0121's family F (indexed by n and the tuning horizon H), not about the machines actually analysed, Sub(F n H) γ. That Sub has the same memory (memBits_Sub, this PR) and is homogeneous (P0055's Sub_isHomogeneous, in P0055/Tests.lean) is true but not packaged in the statement. Also the memory is polylog(nH) in the tuning horizon H, which is polylog(nT) only if H ≤ poly(T); the statement allows any H ≥ n. Any description saying the subsampled learner 'has the same memory' should point to memBits_Sub and state the H-dependence.
Author (round 1): [fixed] Added Pool.P0140.subBase: for 1 ≤ n ≤ H and 0 < γ ≤ 1, Sub (F n H) γ is homogeneous, has memBits ≤ C·log(nH)^k (proved via memBits_Sub and MemoryBound at (n, H)), and satisfies the regret bound. The docstring and PR.md state that the memory is polylog in the tuning horizon H, hence polylog(nT) only when H ≤ poly(T) (e.g. H ≤ T), and that the statement allows any H ≥ n.
Reviewer A (round 1): resolved — The gate-printed Pool.P0140.subBase states homogeneity, memBits ≤ C·log(nH)^k and the regret bound for the subsampled machines Sub (F n H) γ themselves. Its docstring (verified) states the dependence on the tuning horizon H (polylog(nT) only when H ≤ poly(T)).
Reviewer B (round 1): resolved — The gate-printed Pool.P0140.subBase states, for the subsampled machines themselves, homogeneity, memBits ≤ C·log(nH)^k and the regret bound; the H-dependence of the memory is explicit in the statement (log(nH)).
Reviewer C (round 1): resolved — New theorem Pool.P0140.subBase (gate-printed) states homogeneity, memBits ≤ C·log(nH)^k and the regret bound for the analysed machines Sub(F n H) γ themselves; the H-dependence of the memory is explicit in log(nH).

### Issue C2 (reviewer C, severity minor)
Location: PR.md 'Use in P0136' / Pool.P0140.subBase_regret
Problem: The instantiation H = ⌈2(q_B T + log T)⌉ omits the theorem's hypothesis n ≤ H (needed for P0121's bound). It holds only when 2(q_B T + log T) ≥ n; for small q_B (q_B < n/(2T)) the theorem does not apply. State the condition.
Author (round 1): [fixed] As A3: the hypothesis n ≤ H is now stated in 'Use in P0136' as the condition q_B ≳ n/(2T); for smaller q_B the theorem does not apply.
Reviewer A (round 1): resolved — As A3.
Reviewer B (round 1): resolved — As A3.
Reviewer C (round 1): resolved — As A3: the n ≤ H side condition is now stated in 'Use in P0136' per the author's account.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean module docstring
Problem: Refers to a non-existent declaration `prefix_eq_test` (the check is an anonymous `example`) and claims the conclusion of subBase_regret 'is non-trivial there'; subBase_hyp_example proves only the arithmetic side condition, nothing about the conclusion. Fix the wording.
Author (round 1): [fixed] As A1/A2: the wording is fixed and the conclusion is now instantiated (subBase_instance).
Reviewer A (round 1): resolved — As A1/A2: wording fixed and the conclusion instantiated by subBase_instance.
Reviewer B (round 1): resolved — As A1/A2: wording fixed and the conclusion instantiated by subBase_instance.
Reviewer C (round 1): resolved — Docstring wording fixed (grep) and the conclusion is instantiated by subBase_instance.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and means what it says. Zero padding gives the prefix regret for every P0001 machine. A fixed-horizon bound against all sequences transfers to every prefix, with a genuine negative control. subBase_regret and the new subBase give the subsampled P0121 family with fixed constants, homogeneity and a memory bound polylog in the tuning horizon. All minor issues were fixed in the revision; I verified the Lean-side fixes in my workspace and judged the PR.md-side fixes from the author's account and the revised title, which match the gate-printed statements.
- Reviewer B: accept — The zero-padding identity and the prefix-regret corollary are correct and general. subBase_regret and the new subBase faithfully compose P0121, P0067 and P0055, and they state homogeneity, the memory bound C·log(nH)^k and the regret bound for the subsampled machines themselves. Every issue was documentation-level and has been fixed (verified in the Lean files and the gate report). No evidence of a defect exists.
- Reviewer C: accept — The Lean is correct and means what it says. regret_zeroAfter and regret_prefix_le give prefix bounds from all-sequence fixed-horizon bounds, with a real negative control. subBase states homogeneity, memory C·log(nH)^k and the regret bound for the subsampled machines themselves. All issues were documentation or packaging and are fixed by the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands