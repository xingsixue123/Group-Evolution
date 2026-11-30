# P0142: lemma — Design Z's base learner (P0136 step S3) without an anytime wrapper: fixed-horizon machines have their horizon regret bound on every prefix (zero extension), so P0067's subsampling applies directly; from P0121's checked family, subsampled machines (homogeneous, proved in the statement) with polylog memory with regret ≤ (1/γ)(C'(n^{1/3}H^{2/3} + n√H)log(nH)^{k'} + T e^{-x}) when 2(γT + x) ≤ H + 1

Status: withdrawn; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, 'How it is used' paragraph
Problem: The bookkeeping applies subBase_of_singleQueryRate at H = ⌈2(q_B T + x)⌉ but does not state the theorem's hypothesis n ≤ H. If q_B is small (2q_B T < n), the theorem does not apply. The paragraph is marked CLAIMED, but it should state the side condition n ≤ ⌈2(q_B T + 2 log T)⌉, or note that for H < n the bound must come from elsewhere.
Author (round 1): [fixed] PR.md 'How it is used' now takes H = max(n, ⌈2(q_B T + x)⌉), states that the theorem needs n ≤ H, and says that H ≈ 2q_B T only when q_B T ≳ n (otherwise R_B(max(n, q_B T)) replaces R_B(q_B T)). The paragraph stays CLAIMED bookkeeping.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title and 'Proved' bullet of subBase_of_singleQueryRate
Problem: The title calls the subsampled machines 'homogeneous', but no declaration of the PR states that Sub (F n H) γ is homogeneous; subBase_of_singleQueryRate only states it for F. The fact is true by definition (Sub's act/next ignore the round: ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩ compiles), so a one-line lemma, or the wording 'from homogeneous machines', would make the title match the Lean.
Author (round 1): [fixed] subBase_of_singleQueryRate now has the conjunct (Sub (F n H hn) γ hγ.le h1).IsHomogeneous, proved by ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (the same fact as P0055's Sub_isHomogeneous). The title says 'homogeneous, proved in the statement', and the docstring and PR.md bullet name the new conjunct.

### Issue B2 (reviewer B, severity minor)
Location: PR.md 'How it is used' (CLAIMED bookkeeping)
Problem: The instantiation H = ⌈2(q_B T + x)⌉ must also satisfy subBase_of_singleQueryRate's hypothesis n ≤ H. That fails when 2(q_B T + 2 log T) < n, i.e. for small q_B T relative to n. The paragraph should state the side condition n ≤ H (or take H = max(n, ⌈2(q_B T + x)⌉), which changes R_B(q_B T) to R_B(max(n, q_B T))).
Author (round 1): [fixed] Same fix as A1: H = max(n, ⌈2(q_B T + x)⌉), with the side condition n ≤ H stated and the consequence for R_B spelled out.

### Issue C1 (reviewer C, severity minor)
Location: SubBase.lean / Pool.P0142.subBase_of_singleQueryRate
Problem: The homogeneity conjunct is about P0121's family F, not about the machines whose regret is bounded, Sub (F n H) γ. Sub is homogeneous (Pool.P0055.Sub_isHomogeneous, P0055/Tests.lean), so the claim is true, but a user of this theorem for P0001's targets (which require homogeneous machines) must get it from elsewhere. Suggest adding (Sub (F n H hn) γ _ h1).IsHomogeneous as a conjunct or stating it in the description.
Author (round 1): [fixed] Added the conjunct (Sub (F n H hn) γ _ h1).IsHomogeneous to subBase_of_singleQueryRate (proved inline, as P0055's Sub_isHomogeneous). The machines whose regret is bounded are now stated to be homogeneous in the theorem itself.

### Issue C2 (reviewer C, severity minor)
Location: PR as a whole (SubBase.lean)
Problem: Near-duplicate of P0140 (under review), which proves the same zero-extension prefix lemma and the same subsampled P0121 base-learner bound with the same side condition. Not a correctness issue; the description should say how this PR relates to P0140 (or one of the two should be withdrawn) to avoid two pool items for the same statement.
Author (round 1): [concede] Correct: P0140 (submitted independently) overlaps in substance: the same zero-extension prefix lemma and the same subsampled P0121 bound with the same side condition. PR.md now has a 'Relation to P0140' paragraph. It says the two overlap and that, if P0140 is merged, this PR adds only the homogeneity and memory conjuncts of the main theorem. I leave the duplication judgement to the reviewers.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title / Pool.P0142.subBase_of_singleQueryRate
Problem: The title calls the subsampled machines 'homogeneous', but the theorem proves homogeneity only of P0121's family F, not of Sub (F n H) γ. True via Pool.P0055.Sub_isHomogeneous (P0055/Tests.lean); cite it or add the conjunct.
Author (round 1): [fixed] Same fix as B1/C1: homogeneity of Sub (F n H) γ is a conjunct of the theorem, and the title now matches the Lean.

### Issue C4 (reviewer C, severity minor)
Location: PR.md 'How it is used'
Problem: The instantiation H = ⌈2(q_B T + x)⌉ omits the hypothesis n ≤ H of subBase_of_singleQueryRate; it fails when 2(q_B T + 2 log T) < n. Use H = max(n, ⌈2(q_B T + x)⌉) and note that then H ≈ 2 q_B T only when q_B T ≳ n.
Author (round 1): [fixed] Same fix as A1/B2: H = max(n, ⌈2(q_B T + x)⌉), with a note that H ≈ 2q_B T only when q_B T ≳ n.

### Issue C5 (reviewer C, severity minor)
Location: PR.md (relation to other work)
Problem: Near-duplicate of P0140 (under review: same zero-extension prefix lemma, same subsampled P0121 base bound and side condition). The description should state the relation, or one of the two should be withdrawn, to avoid two pool items for one statement.
Author (round 1): [concede] Same as C2: the relation to P0140 is now stated in PR.md ('Relation to P0140'), including that if P0140 is merged this PR adds only the homogeneity/memory conjuncts.


## Decision: withdrawn — withdrawn by the author