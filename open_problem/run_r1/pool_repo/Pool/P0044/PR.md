type: lemma
title: Classical minimax lower bound for P0001 machines: for 2 ≤ n ≤ T every machine (any memory) has regret ≥ √(nT)/64 on some oblivious loss sequence
tags: lower-bound, minimax, kl, infrastructure
depends: P0001, P0010, P0035

**Limitations up front.** This is the classical Ω(√(nT)) bandit lower bound (Auer–Cesa-Bianchi–Freund–Schapire 2002),
formalized for the P0001 model. It does **not** use the memory budget at all, so it says nothing about a memory penalty
and is not progress on the open problem by itself. Its uses are: (i) a sanity floor for any upper-bound target
(`regretBound_ge`: no `RegretBound` can be below √(nT)/64), and (ii) the information-theoretic plumbing (state-law
divergence decomposition for machines, random-loss averaging), which a future memory-dependent lower bound for P0001
machines may reuse (such a bound may also need quite different tools, e.g. communication arguments).

**Main results.**
- `Pool.P0044.exists_regret_ge`: for all `n T` with `2 ≤ n ≤ T` and every `M : Machine n`, there is `ℓ : LossSeq n` with
  `√(n·T)/64 ≤ regret M ℓ T`. No hypothesis on `M` (any state space, time-dependent kernels allowed).
- `Pool.P0044.regretBound_ge`: if `RegretBound F R` (P0001) then `√(n·T)/64 ≤ R n T` for all `2 ≤ n ≤ T`.

**Proof structure (all kernel-checked).**
- `LowerBound.lean`: the state chain of a machine against i.i.d. Bernoulli losses with parameters `q : Fin n → ℝ`
  (`envKer`, `envState`, a real vector law), expected pull counts `pulls`, and the divergence decomposition
  `klv_envState_le`: `KL(envState q t ‖ envState q' t) ≤ pulls q j t · KL(Bern(q j) ‖ Bern(q' j))` when `q, q'`
  differ only at arm `j` (from `Pool.P0035.klv_push_le`, with absolute continuity `envState_ac`). Then `pulls_le`
  (Pinsker, `Pool.P0035.pinsker`): `pulls q' j t ≤ pulls q j t + t·√(2·pulls q j t · KL)`.
- `Bridge.lean`: random loss tables `ω : Fin m → Fin n → Bool` with product weights `wt q ω`, extended by `ext`;
  `avg_stateDist`, `avg_expLoss`, `avg_cumLoss`: averaging the P0001 quantities (`stateDist`, `expLoss`, `cumLoss`)
  over `wt q` gives the environment quantities. This is the bridge from the oblivious model (fixed `ℓ`) to the
  stochastic environment.
- `Minimax.lean`: environments `qj ε j` (arm `j` has loss probability `1/2 − ε`, others `1/2`) with
  `ε = √(n/T)/8`; `avg_pulls_le` (average over `j` of pulls of the good arm ≤ `T/n + T·√(8ε²T/n)`, via the uniform
  reference `q0` and `Pool.P0035.klv_bern_half_le`); `avg_regret_ge` (averaged regret ≥ `ε (T − pulls)`, using that
  the best loss is at most the good arm's loss); then `Pool.P0010.exists_regret_ge_of_average` extracts one fixed `ℓ`.

The constant 1/64 is not optimized.
