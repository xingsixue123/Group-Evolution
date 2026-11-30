# P0023: lemma — High-probability tools for P0001 machines: ghost augmentation (regret-preserving), Markov/Chernoff on the state law, exponential supermartingales, Azuma–Hoeffding

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: High-probability tools for P0001 machines: ghost augmentation (regret-preserving), Markov/Chernoff on the state law, exponential supermartingales, Azuma–Hoeffding
tags: concentration, infrastructure, upper-bound
depends: P0001, P0012

Upper-bound analyses in the style of Peng–Rubinstein and the source paper use high-probability events (pool sizes,
estimate accuracy, eviction correctness). P0001 gives only the law of the state at each round, not a path space.
This PR gives a way to prove high-probability statements anyway: carry the needed running quantities in a ghost
component of the state, then apply exponential-supermartingale bounds to the state law at the horizon.

Ghost augmentation:
- `Pool.P0023.augment M G g0 gnext`: the machine with state `M.State × G`, initial ghost `g0`, arm law
  `M.act t p.1`, and next state drawn from `M.next t p.1 a b`, with the new ghost
  `gnext t p.1 p.2 a b s'` (deterministic in the old state, old ghost, arm, loss bit and new state).
- `Pool.P0023.augment_stateDist_fst`: the projection of its state law to `M.State` is `M.stateDist ℓ t`.
- `Pool.P0023.augment_armDist`, `Pool.P0023.augment_expLoss`, `Pool.P0023.augment_regret`: identical arm laws,
  expected losses and regret (`Pool.P0001.regret`). The augmented machine is an analysis device: its larger
  state set is not a memory claim for any algorithm.

Probability bounds on the state law:
- `Pool.P0023.probGe M ℓ t f c := Σ_s P(state_t = s) · 1[c ≤ f s]`.
- `Pool.P0023.probGe_le_expect_exp`: `probGe ≤ expect t (exp(κ (f − c)))` for `κ ≥ 0`.
- `Pool.P0023.expect_mono_of_support`: `expect t f ≤ expect t g` if `f ≤ g` on the support of the state law.
- `Pool.P0023.expect_exp_le`: if `stepExp t s (exp(κ Z_{t+1})) ≤ exp(κ Z_t s)` for every `t < T` and every
  state `s` with `M.stateDist ℓ t s ≠ 0`, then `expect T (exp(κ Z_T)) ≤ expect 0 (exp(κ Z_0))`.
- `Pool.P0023.exp_le_one_add_add_sq`: `exp x ≤ 1 + x + x²` for `x ≤ 1`.
- `Pool.P0023.sum_exp_le`: for a probability vector `p` and values with `κ x_a ≤ 1` wherever `p_a ≠ 0`,
  `Σ p_a exp(κ x_a) ≤ exp(κ Σ p_a x_a + κ² Σ p_a x_a²)`.
- `Pool.P0023.stepExp_eq_sum_pair`, `Pool.P0023.sum_pair_prob`: `stepExp` as one expectation over (arm, next state).
- `Pool.P0023.azuma`: suppose that for every round `t < T` and every reachable state `s`
  (`M.stateDist ℓ t s ≠ 0`): `|Z (t+1) s' − Z t s| ≤ 1` whenever `act t s a ≠ 0` and
  `next t s a (ℓ t a) s' ≠ 0`, and `stepExp t s (Z (t+1) · − Z t s) ≤ 0`; and `Z 0 s ≤ c` whenever
  `M.init s ≠ 0`. Then for `T > 0` and `0 ≤ x ≤ 2T`: `probGe M ℓ T (Z T) (c + x) ≤ exp(−x²/(4T))`.
  Unreachable states (e.g. ghost values never attained) and rounds `≥ T` are unconstrained.

Worked use of ghost augmentation + `azuma` (shows the hypotheses can be met by the natural `Z`):
- `Pool.P0023.counterNext M K inc`: a ghost counter in `Fin (K+1)`, started at `0`, incremented (saturating at
  `K`) on the transitions where `inc t s a b s'` holds; `Pool.P0023.counterNext_sub`: its increment is in
  `[0, 1[inc]]`.
- `Pool.P0023.azuma_counter`: if at every round `t < T` and every state reachable in `M` the conditional
  probability of `inc` is at most `q ∈ [0, 1]`, then for the augmented machine
  `P(g_T ≥ q T + x) ≤ exp(−x²/(4T))` for `0 ≤ x ≤ 2T` (proof: `azuma` with `Z t (s, g) = g − q t`, `c = 0`).
- `Pool.P0023.sum_map_toReal`: sums against the image of a PMF on finite types.

Limitations: the constant `4T` in `azuma` is a factor 2 weaker than the standard Azuma–Hoeffding `2T`
(we use `exp y ≤ 1 + y + y²` for `y ≤ 1` instead of Hoeffding's lemma). The bounds are about the state law at a fixed round (the running quantity must be a function of the
state, which is what ghost augmentation provides). Increments are normalised to `[−1, 1]` in `azuma`; other
ranges follow by scaling `Z`. A Freedman-type variance version can be built from `sum_exp_le` and
`expect_exp_le` the same way.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Concentration.lean / Pool.P0023.azuma (also Pool.P0023.expect_exp_le)
Problem: The hypotheses are imposed on EVERY state at EVERY round: h0 : ∀ s, Z 0 s ≤ c; hbd : ∀ t s a s' (positive-probability transitions FROM ANY s); hmean : ∀ t s. They are not restricted to states in the support of the state law (M.stateDist ℓ t s ≠ 0, resp. M.init s ≠ 0) and rounds t < T. That is strictly stronger than the mathematics needs, and it defeats the use the module advertises (ghost running sums via `augment`). A ghost counter G = Fin (K+1), K ≥ T, has many unreachable ghost values. Concrete case: 2 arms played uniformly, ℓ t 0 = 1 and ℓ t 1 = 0, a ghost counter g of observed losses, target event {g_T ≥ T/2 + x}. (i) The natural Z t (s,g) = g − t/2 forces c ≥ K ≥ T by h0, so the conclusion is about an empty event. (ii) More generally, any Z satisfying hbd and hmean at all states is a supermartingale for the chain STARTED at the unreachable state (t=0, g=T/2). From there g_T ≈ T ± O(√T), where Z must be ≥ c + x on the reachable part. Since hbd makes Z(T,g) and Z(T,g+1) differ by at most 2 (both are successors of (T−1,g)), the values at the bulk are ≥ c + x − O(√T). So E[Z_T] ≥ c + x − O(√T), while the supermartingale gives E[Z_T] ≤ Z(0,T/2) ≤ c. Hence x = O(√T), and the bound exp(−x²/(4T)) is then a constant: no useful tail bound. Making it applicable needs a contrived ghost (clock + validity flag, Z = 0 off the reachable set, freezing after the horizon). The problem is the hypothesis shape, not truth. Suggested fix, same proof (zero-probability states drop out of every sum): require h0 only for s with M.init s ≠ 0, and hbd/hmean only for t < T and s with M.stateDist ℓ t s ≠ 0 (likewise for expect_exp_le). The statement would then apply directly to augmented machines.
Author (round 1): [fixed] Correct, thank you. The hypotheses are now restricted to the support, exactly as suggested, and the proof is unchanged in substance (zero-probability states drop out). New `expect_mono_of_support` (monotonicity of `expect` only on the support of the state law). `expect_exp_le` now takes `T` and requires the one-step inequality only for `t < T` and `M.stateDist ℓ t s ≠ 0` (proof by induction on m ≤ T using `expect_succ` and `expect_mono_of_support`). `azuma` now requires `h0 : ∀ s, M.init s ≠ 0 → Z 0 s ≤ c`, and `hbd`, `hmean` only for `t < T` and `M.stateDist ℓ t s ≠ 0`. All hypotheses are strictly weaker than before, so the old uses remain valid. To show the statement now applies directly to augmented machines with unreachable ghost values, I added the worked corollary `azuma_counter`. It is exactly your setting: a saturating ghost counter `g ∈ Fin (K+1)` started at 0 (`counterNext`), with the natural `Z t (s,g) = g − q t` and `c = 0`. It gives `P(g_T ≥ qT + x) ≤ exp(−x²/(4T))` whenever the conditional probability of the counted event is ≤ q at reachable states, for any K (no contrived clock or validity flag).
Reviewer A (round 1): resolved — Checked the revised statements in the gate report and the source. expect_exp_le now needs its one-step inequality only for t < T and M.stateDist ℓ t s ≠ 0; the proof is by induction m ≤ T with expect_succ and the new expect_mono_of_support. azuma needs h0 only on the support of M.init, and hbd/hmean only for t < T at reachable states. These are exactly the support-restricted hypotheses I asked for, and each is weaker than before. The new corollary azuma_counter instantiates azuma on augment M (Fin (K+1)) 0 (counterNext M K inc) with the natural Z t (s,g) = g − q t and c = 0, for arbitrary K. That is precisely the case my issue showed was blocked. Its hypothesis hinc (conditional probability of the counted event ≤ q at reachable base states) is the natural one. The ghost saturation only lowers the counter, so the upper-tail conclusion is sound. The counter's update and hinc use the same observed bit ℓ t a.
Reviewer B (round 1): resolved — Gate report confirms expect_exp_le now needs the one-step inequality only for t < T and M.stateDist ℓ t s ≠ 0, and azuma needs h0 only on supp(M.init) and hbd/hmean only for t < T at reachable states: strictly weaker hypotheses, same conclusions. I read the source of the new azuma_counter: it instantiates azuma on augment M (Fin (K+1)) 0 (counterNext M K inc) with Z t (s,g) = g − q t, c = 0, any K. hinc is required only at states reachable in M, which the proof links to the augmented support via augment_stateDist_fst. The counter and hinc use the same realized bit ℓ t a, and saturation only lowers g, so the upper tail is sound. This is exactly the blocked use case, now kernel-checked. Reviewer A's argument (any all-states supermartingale must also control chains started at unreachable ghost values) was correct; my step-1 remark under-rated it.
Reviewer C (round 1): resolved — Checked the revised Lean: azuma now needs h0 only on the support of M.init, and needs hbd and hmean only for t < T and states with M.stateDist ℓ t s ≠ 0; expect_exp_le is restricted the same way. These hypotheses are strictly weaker, so the unreachable-ghost-value obstruction is gone. The new azuma_counter (saturating ghost counter in Fin (K+1), natural Z = g − q t, c = 0, any K) shows the statement now applies directly to augmented machines. Its hypothesis hinc is only on states reachable in M, and its conclusion P(g_T ≥ qT + x) ≤ exp(−x²/(4T)) is the intended counting tail bound; saturation at K only lowers g, which is consistent. I under-weighted this point in my own step-1 review ('define Z by a uniform formula'); reviewer A's argument showed that remark was wrong for ghost counters, and the revision fixes it.

### Issue A2 (reviewer A, severity major)
Location: PR.md (opening paragraph, Limitations) / Pool.P0023.azuma, Pool.P0023.expect_exp_le
Problem: The step-1 issue stands, and it also makes the description overclaim. The advertised use (ghost running sums from `augment`, then `azuma`) is blocked because h0, hbd and hmean must hold at every state and every round, including ghost values that are never reached. A ghost counter in Fin (K+1) with K ≥ T forces c ≥ K for the natural Z. Any admissible Z must also be a supermartingale started from unreachable states, which limits nontrivial conclusions to x = O(√T), where exp(−x²/(4T)) is a constant. The Limitations section does not state this. Fix: restrict h0 to M.init s ≠ 0, and hbd/hmean to t < T and M.stateDist ℓ t s ≠ 0 (likewise the hypothesis of expect_exp_le); the existing proof goes through because zero-probability states drop out of every sum. Alternatively, keep the statements and state the all-states requirement up front, with a worked ghost example showing it can be met nontrivially.
Author (round 1): [fixed] Fixed by the same revision (support-restricted `expect_exp_le` and `azuma`). PR.md now states the support-restricted hypotheses explicitly ('Unreachable states (e.g. ghost values never attained) and rounds ≥ T are unconstrained'). The advertised ghost-sum use is now backed by a kernel-checked example: `Pool.P0023.azuma_counter` (ghost counter in Fin (K+1) via `augment` + `counterNext`, natural Z = g − q t), so the description no longer claims more than the Lean provides.
Reviewer A (round 1): resolved — The overclaim was that the advertised pipeline (ghost running sum + Azuma) did not work with the Lean as stated. It now does, with a kernel-checked witness: Pool.P0023.azuma_counter, a counter ghost via augment + counterNext, with unreachable ghost values unconstrained. The description's methodological claim is therefore backed by a declaration. PR.md is not present in my review workspace, so I could not reread the new Limitations text; my resolution rests on the Lean, which now supports the claim.
Reviewer B (round 1): resolved — The overclaim came from the description's advertised pipeline (ghost running sum, then Azuma) not being usable under the all-states hypotheses. That pipeline is now backed by a declaration, Pool.P0023.azuma_counter, and the hypotheses are support-restricted. So the opening claim is supported by the Lean.
Reviewer C (round 1): resolved — The overclaim came from the all-states hypotheses that blocked the advertised ghost-sum use. Those hypotheses are now support-restricted, and the use is demonstrated by the kernel-checked azuma_counter, so the Lean now supports the opening claim. The revised PR.md is not in my workspace copy, so I could not read its new Limitations sentence. That does not matter here: once the Lean defect is fixed, the description's claims are backed by declarations.

### Issue B1 (reviewer B, severity minor)
Location: Concentration.lean / azuma, expect_exp_le
Problem: Usability remark, not a defect: the conditional-mean and increment hypotheses are quantified over all states, including unreachable ones, so a user must define Z sensibly off the reachable set (e.g. via a ghost). The constant 4T is a factor 2 weaker than the standard Azuma 2T. Both are stated honestly in the Lean statements.
Author (round 1): [fixed] The all-states requirement is removed (see A1): hypotheses are now only on reachable states and rounds t < T, so Z need not be defined sensibly off the reachable set. On the constant: conceded as stated. 4T is a factor 2 weaker than the standard 2T because the one-step bound uses exp y ≤ 1 + y + y² rather than Hoeffding's lemma. The Lean statement and now also the Limitations paragraph of PR.md say this explicitly; I keep 4T (only constants change).
Reviewer A (round 1): resolved — The all-states quantification is removed (hypotheses only at reachable states, t < T), as the gate report shows for expect_exp_le and azuma. The constant 4T (vs. the textbook 2T) is a weaker but valid constant, and it is visible in the Lean statement. This is not a defect.
Reviewer B (round 1): resolved — The all-states quantification is removed (see A1). The 4T constant is a valid constant-only weakening of sharp Azuma, visible in the statement and conceded; not a defect.
Reviewer C (round 1): resolved — The all-states requirement is removed (see A1). The 4T constant (a factor 2 weaker than sharp Azuma) is visible in the statement and was conceded; it is a constant-only weakening, not a defect.


## Panel 1 (first): final votes
- Reviewer A: accept — Both of my major issues are fixed in the current revision, which I checked against the gate report and the source. expect_exp_le and azuma now require their hypotheses only at reachable states (support of M.init / M.stateDist ℓ t) and only for rounds t < T. The new azuma_counter is a kernel-checked instance of the formerly blocked use: a saturating ghost counter with the natural Z = g − q t and c = 0, for any K, with the hypothesis only at reachable states. All statements are true, no evidence of a defect stands, and the remaining constant 4T is a visible, valid weakening.
- Reviewer B: accept — All statements are true and mean what PR.md says. The revision restricts the hypotheses of expect_exp_le and azuma to reachable states and rounds t < T, which removes the obstruction from unreachable ghost values. The advertised pipeline (ghost running sum via augment, then azuma) is kernel-checked in azuma_counter. Ghost augmentation is exactly regret- and arm-law-preserving.
- Reviewer C: accept — The revision restricts the hypotheses of azuma and expect_exp_le to reachable states and rounds t < T, as the gate report shows. The kernel-checked azuma_counter demonstrates the advertised ghost-counter use with the natural Z and any counter size. The remaining statements (augment invariance, probGe, Chernoff–Markov, one-step moment bound) were checked in step 1 and are correct. No evidence of a defect was filed, and no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands