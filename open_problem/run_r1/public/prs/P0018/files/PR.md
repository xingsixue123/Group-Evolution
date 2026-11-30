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
