type: lemma
title: Subsampled play (the boosting device of P0020/P0043, kernel-checked): play a homogeneous machine A's policy every round but update A only w.p. γ; regret ≤ (1/γ)·E[R_A(Binomial(T,γ))], and ≤ c√(T/γ) when R_A(m) ≤ c√m for all horizons m ≤ T (anytime hypothesis)
tags: boosting, subsampling, recursion, upper-bound
depends: P0001, P0012

**Limitation up front:**
- This is the formal core of one device: the inner instance A′ of P0020/P0043 learns only on a fixed-rate random
  subset of rounds and acts on all rounds.
- It does **not** formalize the flat-EXP3 combination of P0043, nor any pool baseline. It proves no new rate by itself.
- A must be homogeneous. A clocked machine A₀ can be used through `Pool.P0001.Machine.withClock` (log₂(T+1) extra
  bits). Inside `Sub`, the state, including the clock, changes only on learning rounds. So the clock counts A₀'s own
  rounds, and `Pool.P0001.regret_withClock` transfers A₀'s regret bound. This last step is not stated as a separate
  lemma here.
- **The hypotheses are all-horizon (anytime) bounds.** Both `regret_Sub_le` and `regret_Sub_le_sqrt` assume a bound
  on `regret A ℓ' m` for **every** horizon m ≤ T, with one function R (one constant c in the √ corollary), because
  the number of learning rounds is random.
  - The pool's EXP3 machines (P0016/P0018) are tuned to one fixed horizon. As far as I know, they meet the √
    hypothesis only with c ≳ (nT log n)^{1/4}: their prefix regret near m ≈ c² is about min(m, √(nT log n)).
  - An anytime (for example doubling-trick or decreasing-rate) base learner would meet it with c = Õ(√n). No merged
    pool machine is known to do so.
  - So a user of the recursion with constant polylog·√n needs such an anytime base learner.

**Definitions** (`Pool/P0055/Subsample.lean`)
- `Pool.P0055.Sub A γ h0 h1`: the P0001 machine with A's state type. On every round it plays `A.act 0 s`. After
  observing the pulled arm's loss, a fresh γ-coin (`Pool.P0055.coin`) decides whether to update via `A.next 0 s a b`
  or keep the state. Memory = A's memory (test `Sub_memBits`).
- `Pool.P0055.runF A ℓ f`: the flagged run (A updates only on rounds with flag `f t`).
- `Pool.P0055.cnt f t`: the number of flagged rounds before t.
- `Pool.P0055.compress ℓ f t`: the loss sequence seen on those rounds.
- `Pool.P0055.wt γ F = ∏ (γ or 1−γ)`: the product weight of a flag tuple. `Pool.P0055.ext F` extends a flag tuple by
  false.

**Main results**
- `Pool.P0055.runF_eq_stateDist` (compression): for homogeneous A, `runF A ℓ f t = A.stateDist (compress ℓ f t) (cnt f t)`.
- `Pool.P0055.stateDist_Sub_toReal` (mixture identity): the state law of `Sub A γ` at round t is
  `Σ_{F : Fin t → Bool} wt γ F · runF A ℓ (ext F) t`.
- `Pool.P0055.sum_wt_flag` (marginalization): `Σ_{F : Fin T → Bool} wt γ F·1[F t]·Φ(F|_{<t}) = γ·Σ_{F'} wt γ F'·Φ F'`.
  Also `Pool.P0055.sum_wt` (weights sum to 1) and `Pool.P0055.sum_wt_cnt` (`E[cnt] = γT`).
- `Pool.P0055.regret_Sub_le` (main). For `[NeZero n]`, homogeneous A, 0 < γ ≤ 1, and `R` with
  `regret A ℓ' m ≤ R m` for every ℓ' and every m ≤ T:

    `regret (Sub A γ) ℓ T ≤ (1/γ)·Σ_{F : Fin T → Bool} wt γ F · R (cnt (ext F) T)`,

  i.e. (1/γ)·E[R(#learning rounds)], where #learning rounds ~ Binomial(T, γ).
- `Pool.P0055.regret_Sub_le_sqrt`: if `regret A ℓ' m ≤ c·√m` for all ℓ', m ≤ T (c ≥ 0), then
  `regret (Sub A γ) ℓ T ≤ c·√(T/γ)`, by Cauchy–Schwarz and `E[cnt] = γT`.

**Proof idea.** By the mixture identity and the independence of the coin at round t from the policy at round t,
Σ_t E[loss of Sub at t] = (1/γ)·E_F[Σ_{t: F t} loss of the flagged run at t]. For each flag tuple, compression and
reindexing (`Pool.P0055.sum_flag_reindex`, `Pool.P0055.flagged_round_eq`) turn the inner sum into A's expected loss on
`compress ℓ F T` over `cnt F T` rounds. So it is ≤ (loss of any fixed arm on the flagged rounds) + R(cnt)
(`Pool.P0055.per_flag_bound`). Marginalizing the comparator gives γ·L_i. The bound follows for the best arm.

**Tests** (`Pool/P0055/Tests.lean`)
- `Sub_isHomogeneous`, `Sub_memBits`.
- `cnt_all_true`.
- `regret_Sub_const`: the hypotheses are satisfiable (constant machine with R m = m). The conclusion is then exactly
  regret ≤ T.

**Why it matters.** P0020/P0043's boosting step needs the A′-policy's expected loss over an epoch to be at most
L_best + R_{k−1}(γB)/γ, with A′ never learning from the exploitation algorithm's choices. `regret_Sub_le_sqrt` is that
statement for a single fixed comparator. Its √(T/γ) form is the R(γB)/γ term of the recursion with β = 1/2, *provided*
the base learner satisfies the all-horizon hypothesis with a small constant (see the limitations above). With the pool's
fixed-horizon EXP3 machines, the constant degrades as noted there.
