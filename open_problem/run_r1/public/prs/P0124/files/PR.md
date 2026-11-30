type: lemma
title: High-probability regret of subsampled play (P0101's G3, base-learner form, part 2 of 2): if a homogeneous A has WhpRegret B w.p. ≥ 1−δA on every sequence and horizon ≤ H, then Sub(A,γ) has WhpRegret B/γ + 4√(T L/γ) w.p. ≥ 1−δA−3δ at each horizon m ≤ T separately, under H ≥ 2γT + L, 0 < L ≤ γT, T ≤ R (L = log(1/δ)); P0110's EXP3-IX satisfies the hypothesis, giving whp subsampled EXP3-IX
tags: concentration, boosting, subsampling, infrastructure
depends: P0114, P0110, P0055, P0039, P0023, P0018, P0012, P0001

**Limitations up front.**
- This is infrastructure: high-probability bookkeeping for known constructions (subsampled play, EXP3-IX). It is not
  a new rate.
- It closes P0101's (G3) **only in its base-learner form**. A whp bound for the subsampled instance follows from a
  whp bound for the instance it subsamples, in the same `Pool.P0114.WhpRegret` form, so it can be iterated. G3 for
  the actual recursive instance of P0101 also needs a whp bound for that instance's own pool design, which is open
  (P0101 G1/G2, P0107, P0108, P0117). For EXP3-IX as the base, this PR gives the whp bound end to end.
- The hypothesis on A is uniform over loss sequences, because Sub runs A on a random compressed sequence.
- `WhpRegret` bounds the failure probability at **each** horizon m ≤ T **separately** (prefixes [0, m) of one run).
  It is not uniform over all m at once, and it is not a bound on an arbitrary epoch [a, a+B). The selection-robust
  form that P0101's G3 uses (bad epochs selected by realized performance) needs restarts at epoch starts plus a union
  bound over epochs, which multiplies the δ budget by the number of epochs. That step is **not** formalized here.
- The side conditions 0 < log(1/δ) ≤ γT (δ < 1, T ≥ log(1/δ)/γ) and T ≤ R rule out short horizons and small
  counters.
- The bounds hold for the realized-loss counter of P0114's `withLoss`, which needs capacity R ≥ T. The counter is
  an analysis device: `withLoss_eq_augment` (P0114) shows it does not change play.

## Main results
Notation: `Sub A γ` is P0055's subsampled play, `WhpRegret M R H i B δ` is P0114's predicate, `L = log(1/δ)`.

- **`Pool.P0124.whp_Sub_tuned`**. Hypotheses: A homogeneous, 0 < γ ≤ 1, T ≤ R, `WhpRegret A R H i B δA`, δ > 0,
  0 < L ≤ γT, and H ≥ 2γT + L. Conclusion:
  `WhpRegret (Sub A γ) R T i (B/γ + 4√(T·L/γ)) (δA + 3δ)`.
- **`Pool.P0124.whp_Sub`**: the same with free Freedman parameters κ₁ ∈ (0,1] and κ₃ ∈ (0,γ], at every horizon
  t ≤ T. The threshold is `B/γ + (κ₁t/γ + L/κ₁) + (κ₃t/γ + L/κ₃)`.
- **`Pool.P0124.exp3ix_whpRegret`**. P0110's machine (η, γ, ε, K, R0) satisfies
  `WhpRegret … R' H i (log n/η + (γ+η/2)(nH + L/(2γ)) + H(1+γ)ε + L/(2γ)) (2δ)`, given `H·Mb γ ε ≤ K`, H ≤ R0 and
  H ≤ R'. The proof shows that its internal loss counter and the `withLoss` counter agree on reachable states
  (`Pool.P0124.counters_agree`), then applies P0110's `regret_whp` at every horizon m ≤ H with Σ_j L_j(m) ≤ nH.
- **`Pool.P0124.sub_exp3ix_whp`**: the composition, i.e. whp subsampled EXP3-IX. With EXP3-IX tuned to horizon
  H ≈ 2γ'T, the threshold is about √(nH log n)/γ' + (√(nH)/γ')·L + 4√(TL/γ') = Õ(√(nT/γ')).

## Proof structure
**The analysis machine `Pool.P0124.Nan`** (`Whp.lean`) is Sub with four ghosts: the learning-round count m, arm i's
loss on learning rounds Ll, A's own counter rL (updated only on learning rounds), and Sub's realized loss rS.
- `Pool.P0124.stateDist_proj` and `Pool.P0124.stateDist_fst`, via P0114's lumping lemma: its projections are
  `withLoss (Sub A γ) R` and P0114's `SubC (withLoss A R)`.
- `Pool.P0124.inv_reach`: the ghosts do not saturate before T.
- `Pool.P0124.stepExp_Nan_ghost`, `Pool.P0124.Nan_support`: one-step laws.

**The decomposition** is `rS − L_i = Z₁ + (rL − Ll)/γ + Z₃`, where `Z₁ = rS − rL/γ` and `Z₃ = Ll/γ − L_i`.
- `Pool.P0124.freedman_Z1`, `Pool.P0124.freedman_Z3`: P0039's Freedman bound, with conditional variance ≤ 1/γ per
  round and increments κ-bounded by 1.
- `Pool.P0124.freedman_Zm`: P(m ≥ 2γt + L) ≤ δ.
- `Pool.P0124.term2` (`Main.lean`): P(rL − Ll ≥ B, m ≤ H) ≤ δA. The proof uses P0114's mixture identity
  `stateDist_SubC_toReal` and P0055's compression `runF_eq_stateDist`. Given the coins, A runs on the compressed
  sequence, and the ghost (m, Ll) is a function of the coins with Ll = `cumLoss (compress ℓ f t) (cnt f t) i`
  (`Pool.P0124.gpath_lghost`, `Pool.P0124.flagged_loss_eq`). So the hypothesis applies flag tuple by flag tuple.
- Union bound (P0114's `probP_le_add`).
- The tuning κ = √(γL/T) ≤ γ gives each deviation ≤ 2√(TL/γ).

## Tests (`Pool/P0124/Tests.lean`)
- `Pool.P0124.whp_Sub_constArm` (**informative**): `whp_Sub_tuned` with all hypotheses discharged, for P0114's
  constant machine with T = 1000, R = H = 1005, γ = 1/2 and δ = e⁻⁵. The test also proves that the bound equals
  401 < T and that the failure probability 3e⁻⁵ is < 1, so this instance is not trivially true.
- `Pool.P0124.sub_exp3ix_instance` (**satisfiability only**): `sub_exp3ix_whp` for P0110's machine with
  η = γ = ε = 1, K = R0 = R' = 101, T = 100, γ' = 1/2 and δ = e⁻¹. Its failure bound 5e⁻¹ exceeds 1, so the
  instantiated conclusion is trivially true. It shows only that the hypotheses can be met jointly.

## Why it matters
Boosting designs (P0020, P0043, P0094, P0101, P0103) select bad epochs by the realized performance of a subsampled
recursive instance, so they need whp bounds that survive subsampling. This PR proves that subsampling preserves whp
regret with an additive Freedman term 4√(T log(1/δ)/γ). That is dominated by the (1/γ)-scaled base bound
√(nγT)/γ = √(nT/γ), which P0101 §5 assumed for G3.
