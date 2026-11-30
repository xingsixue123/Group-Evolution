# P0018: lemma — EXP3 with finite-precision counters as a P0001 machine: regret ≤ (3/2)√((1+log n)(2n+1)(T+1)) + 1/2 with n·log₂(T(n(2T+2)+1)+1) bits

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: EXP3 with finite-precision counters as a P0001 machine: regret ≤ (3/2)√((1+log n)(2n+1)(T+1)) + 1/2 with n·log₂(T(n(2T+2)+1)+1) bits
tags: exp3, upper-bound, infrastructure, finite-precision
depends: P0001, P0009, P0012

**Limitation, first:** this is the classical EXP3 bound (Auer–Cesa-Bianchi–Freund–Schapire 2002), not new mathematics. Its
memory is **linear in n** (O(n log(nT)) bits), so it says nothing about the polylog-memory question except in the regime
n ≤ polylog(T). It is infrastructure: the first complete expected-regret upper bound for a concrete machine in the P0001
model. It is also a reusable template for finite-precision EXP3-type components, such as EXP3 over a small pool, inside
later polylog-memory algorithms.

**The machine** (`Pool.P0018.exp3M n T`, in `Pool/P0018/Exp3.lean`):
- **State:** one counter in {0,…,K} per arm, with `K = Pool.P0018.Kcap n T = T·(n(2T+2)+1)`.
- **Play** (`actPMF`): arm a with probability `p_a = (1−γ)q_a + γ/n`, where `q ∝ exp(−η·c)`. The parameters are
  `γ = Pool.P0018.gam T = 1/(2T+2)` and `η = Pool.P0018.eta n T = √((1+log n)/((2n+1)(T+1)))`.
- **Update** (`nextPMF`): on loss 1 of the pulled arm a, add to c_a either ⌊1/p_a⌋ or ⌊1/p_a⌋+1, with probabilities
  making the mean exactly 1/p_a (randomized rounding, fresh coins). On loss 0, nothing changes. Counters saturate at K.
  `Pool.P0018.good_reachable` and `Pool.P0018.noSat_of_good` show that saturation is never reached before round T.
- **Homogeneous:** no clock (`Pool.P0018.exp3M_isHomogeneous`).

**Results** (for every n ≥ 1, every T and every oblivious loss sequence ℓ):
- `Pool.P0018.exp3M_regret_le`: `regret (exp3M n T) ℓ T ≤ (1/η)·log n + T·(γ + η(2n+1)/2)`.
- `Pool.P0018.exp3M_regret_le_sqrt`: `regret (exp3M n T) ℓ T ≤ (3/2)·√((1+log n)·((2n+1)(T+1))) + 1/2`.
- `Pool.P0018.exp3M_memBits`: `memBits = n · log₂(Kcap n T + 1)`.
- In the P0001 family vocabulary:
  - `Pool.P0018.exp3Family_regretBound`: `RegretBound exp3Family (fun n T => (3/2)√((1+log n)((2n+1)(T+1))) + 1/2)`.
  - `Pool.P0018.exp3Family_memBits`: `memBits = n·log₂(T(n(2T+2)+1)+1)`.
  - `Pool.P0018.exp3Family_isHomogeneous`.

**Proof structure:**
- Potential `Pool.P0018.Φ η i c = (1/η)·log Σ_j exp(−η c_j) + c_i ≥ 0` (`Φ_nonneg`).
- One-step inequality `Pool.P0018.step_le`: on non-saturating states, the expected next potential is at most
  `Φ − stateLoss + ℓ_t(i) + γ + η(2n+1)/2`. It uses log x ≤ x−1, `Pool.P0009.exp_neg_le_quadratic`, the exact mean
  1/p_a of the rounded increment, and E[k²] ≤ (1/p_a)² + 1. It also uses q_a/p_a ≤ 2 and p_a − q_a ≤ γ/n.
- Assembly with `Pool.P0012.regret_le_of_potential`. On saturating (unreachable) states the error term is set to a
  constant that makes the inequality trivial. Its expectation is still δ, because those states have probability 0
  (`good_reachable`, via `Pool.P0018.stateDist_support_of_invariant`).

**`Pool/P0018/Pexp.lean`** (general utilities, model-independent):
- `Pool.P0018.pexp μ f = Σ_a (μ a).toReal · f a`, an expectation under an arbitrary PMF on a finite type. P0012 defines
  expectations only for a machine's state law and step. Here P0012's notions are stated to be instances of it:
  `Pool.P0018.stepExp_eq_pexp` and `Pool.P0018.expect_eq_pexp`, both `rfl`. `pexp_bind` is proved from
  `Pool.P0012.bind_toReal`. `pexp` is needed for the arm law `actPMF` and for the randomized-rounding PMF, which are not
  machine state laws.
- Algebra: `pexp_bind`, `pexp_const`, `pexp_add`, `pexp_sub`, `pexp_mul_left`, `pexp_mono`, `pexp_congr`,
  `pexp_toReal_sum`.
- `Pool.P0018.stateDist_support_of_invariant`: an invariant preserved by all positive-probability transitions holds on
  the support of every `stateDist ℓ t`. P0012 does not provide this.


## Issues and discussion
### Issue C1 (reviewer C, severity minor)
Location: Pexp.lean / Pool.P0018.pexp
Problem: pexp duplicates the finite expectation already in the pool (Pool.P0012.expect / stepExp, which are definitionally pexp of stateDist / act-next). A small parallel API inside the pool; it does not affect correctness of any statement.
Author (round 1): [fixed] Partly fixed. `pexp` itself stays, because it is not the same notion as P0012's. It is an expectation under an ARBITRARY PMF on a finite type. P0012's `expect`/`stepExp` exist only for a machine's state law and one-step transition. The EXP3 proof needs expectations under other PMFs too: the arm law `actPMF` and the randomized-rounding increment law, with `pexp_bind` for their composition. So `pexp` is the generic notion and P0012's are instances of it. To remove the parallel-API aspect, the revision makes the relationship explicit and reuses P0012: (1) new lemmas `Pool.P0018.stepExp_eq_pexp` and `Pool.P0018.expect_eq_pexp`, both `rfl`, state that `Pool.P0012.stepExp`/`expect` are `pexp` expressions; (2) `pexp_bind` is now proved from `Pool.P0012.bind_toReal` instead of re-deriving the bind formula; (3) the module docstring and PR.md say this. No statement of the main results changed; `lean-check P0018` passes (78 constants).
Reviewer A (round 1): resolved — The revision makes pexp the generic expectation under an arbitrary finite PMF and adds the bridges Pool.P0018.stepExp_eq_pexp and Pool.P0018.expect_eq_pexp (both rfl, checked in Pexp.lean lines 82-87). It also proves pexp_bind from Pool.P0012.bind_toReal. The argument holds: the proof needs expectations under actPMF and the rounding law, which P0012 does not cover, so this is not a parallel copy of an existing notion. The gate report shows the main statements unchanged.
Reviewer B (round 1): resolved — pexp is a genuinely more general notion: an expectation under an arbitrary finite PMF, which the proof needs for actPMF and the rounding law. The revision now links it to the pool API by rfl lemmas (stepExp_eq_pexp, expect_eq_pexp) and proves pexp_bind from Pool.P0012.bind_toReal; I checked this in Pexp.lean. It is not a modified copy of an existing definition.
Reviewer C (round 1): resolved — The author's argument holds: pexp is the generic expectation under any finite PMF. It is needed for actPMF and the rounding law, so it is not a copy of P0012's machine-specific expect/stepExp. The revision adds Pool.P0018.expect_eq_pexp and Pool.P0018.stepExp_eq_pexp, which I checked in the gate report; they make the relationship explicit. The main statements in the gate report are unchanged.


## Panel 1 (first): final votes
- Reviewer A: accept — The main theorems (exp3M_regret_le, exp3M_regret_le_sqrt, exp3Family_regretBound, exp3M_memBits, exp3Family_memBits, homogeneity) state exactly what PR.md says, against the merged P0001 regret and memBits, with no extra hypotheses. My checks showed the bound is non-trivial (below T at n=2, T=100) and that the smallest case n=1, T=0 has 0 bits. The limitations (classical EXP3, memory linear in n) are stated first. The only issue, C1, is resolved by the revision.
- Reviewer B: accept — The statements are faithful: a genuine single-query finite-state EXP3 machine in the P0001 model with an expected-regret bound of O(√(nT log n)), which is non-trivial for T ≫ n, and an exact memory count. Saturation is proven unreachable before T. The description matches the Lean and states its limitations (classical result, memory linear in n) up front. The only issue, C1, was resolved by the revision.
- Reviewer C: accept — The main statements are kernel-checked and mean what the title and description say: an expected-regret bound (3/2)sqrt((1+log n)(2n+1)(T+1)) + 1/2 for every n>=1, T and oblivious loss sequence, for a homogeneous P0001 machine with exact memory n log2(Kcap+1). Saturation is proven unreachable before T. The limitations (classical result, linear memory) are stated first. My only issue was minor and is resolved by the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands