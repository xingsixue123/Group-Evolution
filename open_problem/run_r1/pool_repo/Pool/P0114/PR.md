type: lemma
title: Tools for high-probability bounds on subsampled play (part 1 of 2 for P0101's G3): the WhpRegret predicate (counter capacity R ≥ horizon H built in; the counter is the realized loss), a lumping lemma for P0001 machines, events and the union bound, and the mixture identity for P0055's Sub with a coin-driven ghost and its bridge SubC_fst to Sub
tags: concentration, boosting, infrastructure, subsampling
depends: P0001, P0012, P0018, P0023, P0055

**Limitations up front.**
- This is infrastructure. It proves no regret bound by itself.
- It is part 1 of 2. Part 2 (already written and building locally, 640 lines, so too large to include here) proves
  P0101's open step **G3** in a black-box form (to be restated with this PR's definition, which now includes H ≤ R):
  if a homogeneous A satisfies `WhpRegret A R H i B δA`, then
  `Sub A γ` satisfies `WhpRegret (Sub A γ) R T i (B/γ + 4√(T log(1/δ)/γ)) (δA + 3δ)`, given `T ≤ R`,
  `0 < log(1/δ) ≤ γT` and `H ≥ 2γT + log(1/δ)`.
  Part 2 will be submitted after this PR is decided, because it imports these modules.
- Everything here is standard probability bookkeeping on finite state laws. Nothing is new mathematics.

## Contents (`Pool/P0114/Basic.lean`)

**Realized loss and the whp predicate.**
- `Pool.P0114.withLoss M R`: M with a saturating counter `Fin (R+1)` of its realized loss.
  `Pool.P0114.withLoss_eq_augment` proves that it is *definitionally* P0023's `augment M … (counterNext …)`, so this
  is not a parallel API. It is restated only so that its state type unfolds reducibly.
- `Pool.P0114.withLoss_isHomogeneous`: withLoss preserves homogeneity.
- `Pool.P0114.WhpRegret M R H i B δ`: **`H ≤ R`** and, on every loss sequence and every horizon `m ≤ H`,
  P(counter − `cumLoss ℓ m i` ≥ B) ≤ δ under the state law of `withLoss M R`.
  The conjunct `H ≤ R` was added after review. Without it the saturating counter undercounts for horizons above R, and
  the predicate held trivially, for example for every machine when R = 0 (the reviewers' evidence).
- `Pool.P0114.withLoss_counter_le`: on reachable states at round t the counter is ≤ t, so it never saturates before
  round R.
- `Pool.P0114.expect_withLoss_counter`: for m ≤ R, the expected counter is `Σ_{t<m} M.expLoss ℓ t`. So for the horizons
  allowed by `WhpRegret`, the counter is the realized loss. This is the form in which the recursive instance of
  P0043/P0101 needs its guarantee: it is required uniformly over loss sequences and prefixes, because the
  sub-instance runs on a random compressed sequence.

**Lumping.**
- `Pool.P0114.stateDist_map_lump`: if `π : N.State → M.State` maps N's initial law to M's, keeps the arm law
  (`N.act t x = M.act t (π x)`) and pushes N's next-state kernel at x to M's kernel at `π x`, then
  `(N.stateDist ℓ t).map π = M.stateDist ℓ t` for all t.
- `Pool.P0114.probGe_lump` and `Pool.P0114.probP_lump` transfer probabilities along such a π. This is how an analysis
  machine with extra ghost components gives statements about the actual machine. P0023's `augment_stateDist_fst` is
  the special case `π = Prod.fst`.

**Events.**
- `Pool.P0114.probP M ℓ t P`: the probability of a Prop-valued event under the state law.
- `Pool.P0114.probP_def`: probP with any decidability instance.
- `Pool.P0114.probGe_eq_probP`.
- `Pool.P0114.probP_le_add`: the union bound. Its hypothesis is required only on the support of the state law.
- `Pool.P0114.probP_mono`, `Pool.P0114.probP_nonneg`.

**Subsampled play with a coin-driven ghost.**
- `Pool.P0114.SubC A γ G g0 h`: P0055's `Sub A γ`, with an extra ghost `g ∈ G` updated by `h t g c` from the round and
  the round's coin only.
  - The ghost does **not** read the A-state, the pulled arm or the loss bit. So SubC cannot track loss-dependent
    quantities such as the realized loss of the subsampled play. Part 2 must not rely on it for those; it uses
    `withLoss` for the realized loss.
  - `Pool.P0114.SubC_fst` (added after review; the proof is reviewer C's): the A-component of SubC has exactly the
    state law of P0055's `Sub A γ`.
- **`Pool.P0114.stateDist_SubC_toReal`** (mixture identity): the law of (A-state, ghost) at round t is
  `Σ_{F : Fin t → Bool} wt γ F · runF A ℓ (ext F) t s · 1[g = gpath g0 h (ext F) t]`.
  - With P0055's `runF_eq_stateDist`, this says: given the coins, the A-component is A run on the compressed sequence
    of learning rounds, and the ghost is a deterministic function of the coins.
  - With `SubC_fst` it extends P0055's `stateDist_Sub_toReal` to a ghost. The Sub identity is not re-derived from it
    here. The ghost is what lets one couple coin-path quantities, such as
    the number of learning rounds or arm i's loss on them, with A's run. Part 2 uses it for exactly that.
- Helper lemmas: `Pool.P0114.SubC_kernel_toReal`, `Pool.P0114.SubC_collapse`, `Pool.P0114.gpath_congr`,
  `Pool.P0114.map_pair_toReal`, `Pool.P0114.bump` (the value of P0023's `counterNext`), and
  `Pool.P0114.cumLoss_succ'`.

## Tests (`Pool/P0114/Tests.lean`)
- `Pool.P0114.constArm n a` is the one-state machine that always pulls arm a.
- **Positive control** `Pool.P0114.whp_constArm`: `WhpRegret (constArm n a) R H a (1/2) 0` holds for all R and H.
  Its realized loss never exceeds `L_a`, by the invariant `Pool.P0114.constArm_counter_le`. It needs H ≤ R and shows
  that the predicate is satisfiable.
- **Negative control** `Pool.P0114.not_whp_constArm`: on two arms, with the sequence `ell1` where only arm 1 loses,
  `WhpRegret (constArm 2 1) 1 1 0 (1/2) (1/2)` is false. The event has probability 1 at m = 1. So the predicate is
  not trivially true in the regime H ≤ R.
- `Pool.P0114.not_whp_capacity_lt`: the degenerate regime R < H, where a saturating counter would undercount, is
  excluded by the definition (`WhpRegret M 0 1 i B δ` is false).
- An instance of `expect_withLoss_counter` (expected counter = expected loss) on `ell1`.
- `Pool.P0114.withLoss_counts`: the counter is exactly 1 after that round.
- **Mixture identity check** `Pool.P0114.SubC_coin_ghost`: when the ghost records the last coin, the identity gives
  P(ghost = true at round 1) = γ.

## Why it matters
P0101's (G3) and P0043's inherited steps need high-probability regret of the subsampled recursive instance. The
bad epochs are selected by the instance's realized performance, so expectation bounds do not transfer. This PR
gives the bookkeeping that part 2 assembles:
- the predicate, stated uniformly over loss sequences and prefixes, which is the form a recursive (level-by-level)
  use needs. Iterating it is not shown here. Each level must keep R ≥ its horizon, which the definition now enforces;
- the transfer from an analysis machine to the actual one;
- the coupling of coin-path quantities with the base learner's run.

My P0110 (EXP3-IX as a P0001 machine, whp) is the intended base learner. Bridging its internal counter to
`withLoss` is a separate small step.
