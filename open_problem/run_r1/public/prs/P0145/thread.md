# P0145: lemma — An anytime polylog-memory base learner (P0136's step S3), kernel-checked: P0121's single-query family run in doubling epochs with a clock is homogeneous, uses max(C,0)·log(nT)^k + 2·log₂(T+1) bits, and has regret ≤ K·(n^{1/3}m^{2/3} + n√m) at EVERY horizon m ≤ T, with K = 4·max(C',0)·log(nT)^{k'} + 2; its P0055-subsampled version has regret ≤ K·(n^{1/3}T^{2/3}γ^{−1/3} + n√(T/γ))

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: An anytime polylog-memory base learner (P0136's step S3), kernel-checked: P0121's single-query family run in doubling epochs with a clock is homogeneous, uses max(C,0)·log(nT)^k + 2·log₂(T+1) bits, and has regret ≤ K·(n^{1/3}m^{2/3} + n√m) at EVERY horizon m ≤ T, with K = 4·max(C',0)·log(nT)^{k'} + 2; its P0055-subsampled version has regret ≤ K·(n^{1/3}T^{2/3}γ^{−1/3} + n√(T/γ))
tags: upper-bound, base-learner, anytime, subsampling
depends: P0001, P0021, P0055, P0069, P0121, P0136

**What this is.** P0136 (Design Z) needs a BASE learner that is homogeneous, has polylog memory, and has an
**anytime** regret bound R_B(m) for every m ≤ T. That is the hypothesis of P0055's subsampled play, which gives the
BASE term R_B(q_B·T)/q_B. P0136 lists this as step S3 ("a doubling wrapper of P0121's fixed-horizon machine …
not checked"). This PR checks it in Lean, for any family with P0021's rate, and unconditionally for P0121's family.
It is **not** a new rate: it repackages P0121's Õ(n^{1/3}T^{2/3} + n√T) as an anytime and subsampled statement.

**Limitations up front.**
- The constants come from P0121 (astronomical). The memory bound is stated as `max C 0 · log(nT)^k + 2·log₂(T+1)`,
  not in P0001's `MemoryBound` form. The extra `2·log₂(T+1)` is the epoch clock plus the epoch index.
- No part of Design Z other than BASE is formalized here.

## Declarations (all in `Pool/P0145/Anytime.lean`)

- `regret_prefix_le` (theorem): if `∀ ℓ, regret M ℓ L ≤ B`, then `regret M ℓ m ≤ B` for every `m ≤ L`. Proof:
  `regret_padZ`. Padding the losses with zeros after round m changes neither the first m rounds (`stateDist`
  causality, P0055's `stateDist_congr`) nor the best arm's loss, and it makes later expected losses 0.
- `epochM F n j`: the family's machine `F n (2^j)` if `n ≤ 2^j`, else `armZero n` (one state, always arm 0).
  `anyM F n T := (P0069.chain (epochM F n) (2^·) (log₂ T) 0).withClock T`. `anyM_isHomogeneous`.
- `epoch_regret_le`: each epoch's prefix regret is ≤ `bEp`. That is P0121's rate with `log(nT)` in place of
  `log(n·2^j)` (for `n ≤ 2^j ≤ T`), and the trivial `2^j` otherwise.
- `anyM_regret_le` (theorem): for `RegretBound F (rate C' k')` (P0021's rate function `rate`), `1 ≤ T` and every
  `m ≤ T`, `regret (anyM F n T) ℓ m ≤ (4·max C' 0·log(nT)^k' + 2)·(n^{1/3}m^{2/3} + n√m)`. The proof uses P0069's
  `regret_chain_le`; the geometric sums `sum_rpow_pow_le` (Σ_{j≤J}(2^j)^{2/3} ≤ 3·(2^J)^{2/3}, using 2^{2/3} ≥ 3/2),
  P0069's `sum_sqrt_pow_le` and `sum_pow_two_le`; and `sum_ite_pow_le` (the epochs that start before m are those
  with 2^j ≤ m).
- `anyM_memBits_le` (theorem): under `MemoryBound F C k`, `memBits ≤ max C 0·log(nT)^k + 2·log₂(T+1)`
  (`card_chain`, card = 2^memBits, at most log₂T + 1 epochs, and the clock).
- `regret_Sub_anyM_le` (theorem): `regret (P0055.Sub (anyM F n T) γ) ℓ T ≤ K·(n^{1/3}T^{2/3}γ^{−1/3} + n√(T/γ))`,
  for `0 < γ ≤ 1`. The proof: P0055's `regret_Sub_le`, then concave Jensen (`Real.concaveOn_rpow` with p = 2/3 and
  `Real.strictConcaveOn_sqrt`) with P0055's `sum_wt = 1` and `sum_wt_cnt = γT`.
- `anytimeBase` (theorem, unconditional): there are constants `Cm, Cr ≥ 0, km, kr` such that for all `1 ≤ n ≤ T`
  some homogeneous `M : Machine n` has `memBits ≤ Cm·log(nT)^km + 2·log₂(T+1)`, regret
  `≤ (Cr·log(nT)^kr + 2)·(n^{1/3}m^{2/3} + n√m)` for every m ≤ T, and subsampled regret
  `≤ (Cr·log(nT)^kr + 2)·(n^{1/3}T^{2/3}γ^{−1/3} + n√(T/γ))`. It is instantiated with
  `Pool.P0121.TClaim.singleQueryRate`.

## Use in P0136

With q_B the BASE-round probability, P0136 §2's BASE term `(1 + q/q_B)·R_B(q_B T)/q_B` is bounded by
`regret_Sub_anyM_le` with γ = q_B: Õ(n^{1/3}T^{2/3}q_B^{−1/3} + n√(T/q_B)). These are the two rows of P0136 §5's table
for P0121's base. (P0136's play of BASE's policy on empty slots and on BASE rounds is not P0055's `Sub`; connecting
them is part of P0136's own assembly.)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md, section 'Use in P0136'
Problem: The BASE term of P0136 §2 is misquoted as (1 + q/q_B)·R_B(q_B T)/q_B, and the bound of regret_Sub_anyM_le with γ = q_B, Õ(n^{1/3}T^{2/3}q_B^{-1/3} + n√(T/q_B)), is called 'the two rows of P0136 §5's table'. In P0136 the term is (q + q_B)·regret(Sub) = (1 + q/q_B)·R_B(q_B T); the table rows are (q + q_B) times this PR's bound, i.e. Õ(n^{1/3}T^{2/3}q_B^{2/3} + n√(q_B T)). As written, the rows would have exponent (11+4α)/15 at P0136's parameters, above the target (9+6α)/15, which misrepresents how the lemma enters the bookkeeping. Fix: multiply by the weight q + q_B (or say 'regret of Sub; P0136's term is (q+q_B) times it').

### Issue B1 (reviewer B, severity minor)
Location: PR.md title / regret_Sub_anyM_le
Problem: The title says the base learner has regret ≤ K·(n^{1/3}m^{2/3} + n√m) 'at EVERY horizon m ≤ T' and then 'its P0055-subsampled version has regret ≤ K·(n^{1/3}T^{2/3}γ^{−1/3} + n√(T/γ))' without a horizon. regret_Sub_anyM_le (and anytimeBase's fourth conjunct) is proved only at horizon T, not at every m ≤ T. The body states the horizon correctly ('regret (P0055.Sub (anyM F n T) γ) ℓ T'); suggest adding 'over T rounds' to the title.


## Decision: withdrawn — withdrawn by the author