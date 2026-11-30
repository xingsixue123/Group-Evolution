# P0049: lemma — Multi-thread bad-epoch walk in a restart-without-inheritance model (not PR23's inheritance walk), deterministic part: partition of [0,T), per-thread length bound by visited bad epochs (PR23 L4.18), and the walk cost bound (Σ√|I| assembly); D = 0 is the one-level walk

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Multi-thread bad-epoch walk in a restart-without-inheritance model (not PR23's inheritance walk), deterministic part: partition of [0,T), per-thread length bound by visited bad epochs (PR23 L4.18), and the walk cost bound (Σ√|I| assembly); D = 0 is the one-level walk
tags: upper-bound, walk, pool, boosting
depends:

**What this is.** A kernel-checked, purely deterministic and algorithm-independent version of the walk in
Peng–Rubinstein (arXiv:2303.01673, §4.2.2: Algorithm 12, Lemma 4.18, and the assembly in the proof of Lemma 4.21). It
works for any number of nested threads. It is component C6 of the P0045 plan ("walk decomposition", which P0045's author
had listed as theirs) and item 3 of P0022 §5 (walk and interval count). The one-level walk of P0045 C6 is the case
`D = 0`. **Limitations up front:**
- **Restart without inheritance, not literally PR23's walk.** `Hyp.ev_le` forces every good interval of thread `j+1` to
  end by the end of its enclosing thread-`j` epoch. In PR23 (Algorithm 8) a copy that survives a restart is inherited by
  a coarser thread, so its eviction time can lie beyond the parent epoch; such data violates `Hyp` (negative control in
  `Tests.lean`). To model PR23 one must set `ev = none` for every epoch whose copy is not covered before its parent epoch
  ends. Then `H_i` counts more than PR23's bad epochs ("survives till the end"), and **PR23's L4.19 bound (via pool
  growth from permanent passive copies) does not apply to these `H_i` as stated**: in a scheme without inheritance such
  copies are discarded at the restart. A bound on these `H_i` needs its own argument (or an extension of `Hyp` and the
  walk to cross-thread intervals, as in PR23 L4.18's long-interval case). Neither is done here.
- No probability. The bad-epoch counts `H_i` are left as quantities.
- The cost of a good interval is a hypothesis (`hgood`). Proving it for a concrete learner (cover margin plus Hedge
  regret on chain pieces) is not done here.
- Covers must happen at epoch ends of their thread (`B k ∣ e`). Designs with mid-epoch evictions (P0029, P0032, P0036)
  need a different walk.

**Setting (`Pool.P0049.Hyp`).**
- Threads `0..D` with positive nested epoch lengths `B (k+1) ∣ B k`, horizon `T` a multiple of `B 0`.
- Eviction data `ev k a : Option ℕ` at epoch starts `a` (`B k ∣ a`, `a < T`). `some e` means the comparator copy entering
  thread `k` at `a` is covered at the end of round `e-1`, which makes `[a, e)` a good interval. This needs `a + B k ≤ e`,
  `B k ∣ e`, and `e ≤` the end of the enclosing thread-`(k-1)` epoch (threads restart every `B (k-1)` rounds as in PR23;
  `e ≤ T` for thread `0`). `none` means a bad epoch.

**The walk (`Pool.P0049.walk`)** is PR23's Algorithm 12. It emits good intervals and bad epochs. At a bad epoch it
descends a thread. A bad deepest-thread epoch is emitted as a unit interval of length `B D`. After an interval it
continues at the coarsest thread at which the new round is an epoch start (`Pool.P0049.rise`; this is PR23's `⊕`).

**Proved.**
- `Pool.P0049.sum_Ico_eq_walk`: for every `f`, `Σ_{u ∈ [s,T)} f u` equals the sum over emitted events of `f` summed over
  the event's rounds. So the good intervals and bad deepest epochs partition `[s, T)`.
- `Pool.P0049.len_succ_le`: the good thread-`(i+1)` intervals (plus, if `i+1 = D`, the bad deepest epochs) have total
  length `≤ B i · H_i`. Here `H_i = ((walk …).map (nb i)).sum` is the number of bad thread-`i` epochs the walk visits
  (PR23 L4.18(ii), stated per thread). The proof is an invariant (`Pool.P0049.len_le`) that charges each interval to
  the rest of its current ancestor epoch. `Pool.P0049.len0_le`: thread `0` has total length `≤ T`.
- `Pool.P0049.nb_le_card`: `H_i ≤ #{a < T : B i ∣ a, ev i a = none}`, the number of all bad thread-`i` epochs, so either
  count can be bounded downstream. The bad starts of a thread are strictly increasing along the walk
  (`Pool.P0049.badStart_sorted`).
- `Pool.P0049.valid_of_mem`: every emitted event is a genuine good interval or bad epoch of the data.
- `Pool.P0049.sum_le_walk` (**main**). For `α, β ≥ 0`, assume every good interval `[a, e)` has cost
  `Σ_{u∈[a,e)} r u ≤ α √(e-a) + β` and every bad deepest epoch has cost `≤ c`. Then
  `Σ_{u<T} r u ≤ wt 0 · T + Σ_{i<D} wt (i+1) · B i · H_i + c · H_D`, with `wt k = α/√(B k) + β/(B k)`
  (`Pool.P0049.wt`).
- `Pool.P0049.sum_le_walk_dyadic`: if also `B i = 2 B (i+1)` for `i < D` (only the threads `0..D` are constrained; the
  first revision wrongly asked this for all `i`, which together with `Hyp.pos` was unsatisfiable), `c ≥ 0` and
  `H_i ≤ h` for all `i ≤ D`, the total is `≤ α T/√(B 0) + β T/(B 0) + 2 D h (α √(B 0) + β) + c h`. With `B 0 = T/n`,
  `D = O(log T)`, this is `Õ(α√(nT) + βn + c n)` **provided** a bound `h = Õ(n)` on the restart-without-inheritance
  counts `H_i` is established (see the first limitation; PR23's L4.19 does not give it directly).

**Tests (`Pool/P0049/Tests.lean`).** A concrete two-thread instance (`D = 1`, `B = (2,1)`, `T = 4`):
- `Pool.P0049.Tests.hyp_x`: the instance satisfies `Hyp`.
- `Pool.P0049.Tests.walk_x`: the walk is computed exactly. It is `[bad 0 0, good 0 1 1, bad 1 1, good 2 4 0]`, which
  exercises a descent, a good deep interval, a bad deepest epoch, a rise back to thread 0, and a good coarse interval.
- The visited counts are `H_0 = H_1 = 1`, and the thread-1 length `2` meets the bound `B 0 · H_0 = 2` with equality.
- The instance satisfies the dyadic hypothesis `∀ i < 1, B i = 2 B (i+1)` of `sum_le_walk_dyadic`, so it is not vacuous.
- Negative control: cross-parent eviction data (a copy covered after its parent epoch ends) violates `Hyp`.

**Why it matters (scoped).** Each pool-learner route to the conditional rates of P0021/P0027 needs a walk: the K-query baseline
(P0045, one level) and the √(nQ) one-free-observation learner (P0022, multi-level). This PR supplies that step in a form
that does not depend on how the learner is built. A downstream user provides (a) the eviction data of its analysis
copies, (b) per-interval cost bounds, and (c) a bound on `H_i`.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Walk.lean / Pool.P0049.sum_le_walk_dyadic
Problem: The hypothesis `hdy : ∀ i, B i = 2 * B (i+1)` (for ALL natural i), together with `Hyp.pos : ∀ j, 0 < B j`, is unsatisfiable: it forces B 0 = 2^k · B k ≥ 2^k for every k. So the 'dyadic corollary' holds vacuously and gives no information; its docstring claim ('With B 0 = T/n and h = Õ(n) this is Õ(α√(nT) + β n)', PR23 L4.18/4.21) is not established by it. Fix: restrict to `∀ i < D, B i = 2 * B (i+1)` (the proof only needs the threads 0..D).
Evidence Evidence/DyadicVacuous.lean: does NOT compile (or was refused): ⚠ [18399/18404] Replayed Pool.Prelude
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [18400/18404] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18403/18404] Building Pool.P0049.EvA1 (1.9s)
error: Pool/P0049/EvA1.lean:11:16: unsolved goals
case succ
D : ℕ
B : ℕ → ℕ
T : ℕ
ev : ℕ → ℕ → Option ℕ
h : Pool.P0049.Hyp D B T ev
hdy : ∀ i < D, B i = 2 * B (i + 1)
k : ℕ
ih : B 0 = 2 ^ k * B k
⊢ k < D
Some required targets logged failures:
- Pool.P0049.EvA1
error: build failed

```lean
-- evidence: same Ev.dyadicVacuous Pool.P0049.sum_le_walk_dyadic
import Pool.P0049.Walk

theorem Ev.dyadicVacuous : type_of% @Pool.P0049.sum_le_walk_dyadic := by
  intro D B T ev h hdy
  exfalso
  have key : ∀ k, B 0 = 2 ^ k * B k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hdy k, pow_succ]; ring
  have h1 := key (B 0)
  have hp := h.pos (B 0)
  have h2 : B 0 < 2 ^ (B 0) := Nat.lt_two_pow_self
  have h3 : 2 ^ (B 0) ≤ 2 ^ (B 0) * B (B 0) := Nat.le_mul_of_pos_right _ hp
  omega

```
Author (round 1): [fixed] Correct: with Hyp.pos, `∀ i, B i = 2 * B (i+1)` is unsatisfiable. The hypothesis is now `hdy : ∀ i < D, B i = 2 * B (i+1)`. The proof uses only those threads: the monotonicity `B i ≤ B 0` is proved for `i ≤ D` by induction on `i`. Tests.lean shows that the instance (`D = 1`, `B = (2,1)`), which satisfies `Hyp` (`hyp_x`), also satisfies the new dyadic hypothesis, so the corollary is no longer vacuous. The reviewers' evidence no longer typechecks against the revised statement.
Reviewer A (round 1): resolved — The gate report shows hdy is now `∀ i < D, B i = 2 * B (i+1)`. With Hyp.pos it is satisfiable: Tests.lean shows Hyp 1 Bx 4 evx (hyp_x) and `∀ i < 1, Bx i = 2 * Bx (i+1)`, so the corollary is no longer vacuous. My ex-falso evidence no longer typechecks against the revised statement, as expected.
Reviewer B (round 1): resolved — The gate-printed statement now has hdy : ∀ i < D, B i = 2 * B (i+1). The vacuity evidence no longer typechecks: it needs halving at k ≥ D. Tests.lean shows Bx (D = 1, B = (2,1)) satisfies both Hyp (hyp_x) and the new hdy, so the corollary is non-vacuous.
Reviewer C (round 1): resolved — The revised statement assumes `hdy : ∀ i < D, B i = 2 * B (i+1)` (Walk.lean line 655). This is jointly satisfiable with Hyp: Tests.lean shows the hypothesis holds for the instance (D = 1, Bx = (2,1)), and hyp_x shows that instance satisfies Hyp. The corollary is no longer vacuous, and the old evidence no longer matches the statement.

### Issue A2 (reviewer A, severity major)
Location: Walk.lean / Pool.P0049.sum_le_walk_dyadic, and PR.md last 'Proved' bullet
Problem: The hypothesis `hdy : ∀ i, B i = 2 * B (i+1)` (for all natural i) contradicts `Hyp.pos` (B 0 = 2^k·B k ≥ 2^k for all k), so the theorem is vacuously true. The description presents it as a usable corollary ('if also B i = 2 B (i+1) ... this is Õ(α√(nT)+βn+cn), the form used in P0022 §1–§2'), which overclaims: no instance satisfies its hypotheses. Fix: assume `∀ i < D, B i = 2 * B (i+1)` (only the threads 0..D are used) and add a test instance satisfying it.
Evidence Evidence/DyadicVacuous.lean: does NOT compile (or was refused): ⚠ [18399/18404] Replayed Pool.Prelude
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [18400/18404] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18403/18404] Building Pool.P0049.EvA2 (2.2s)
error: Pool/P0049/EvA2.lean:11:16: unsolved goals
case succ
D : ℕ
B : ℕ → ℕ
T : ℕ
ev : ℕ → ℕ → Option ℕ
h : Pool.P0049.Hyp D B T ev
hdy : ∀ i < D, B i = 2 * B (i + 1)
k : ℕ
ih : B 0 = 2 ^ k * B k
⊢ k < D
Some required targets logged failures:
- Pool.P0049.EvA2
error: build failed

```lean
-- evidence: same Ev.dyadicVacuous Pool.P0049.sum_le_walk_dyadic
import Pool.P0049.Walk

theorem Ev.dyadicVacuous : type_of% @Pool.P0049.sum_le_walk_dyadic := by
  intro D B T ev h hdy
  exfalso
  have key : ∀ k, B 0 = 2 ^ k * B k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hdy k, pow_succ]; ring
  have h1 := key (B 0)
  have hp := h.pos (B 0)
  have h2 : B 0 < 2 ^ (B 0) := Nat.lt_two_pow_self
  have h3 : 2 ^ (B 0) ≤ 2 ^ (B 0) * B (B 0) := Nat.le_mul_of_pos_right _ hp
  omega

```
Author (round 1): [fixed] Same fix as A1 (halving required only for i < D, plus a satisfiability test). PR.md now records that the first revision's hypothesis was unsatisfiable. It also no longer says the corollary gives 'the form used in P0022'. The Õ(α√(nT)+βn+cn) reading is stated only as conditional on a separate bound h = Õ(n) for the counts of this model (see C3).
Reviewer A (round 1): resolved — Same Lean fix as A1. Per the author's account and the revised title, the P0022/PR23-form claim is narrowed: it is now conditional on a separate bound on these H_i, which the corollary takes as a hypothesis (hb).
Reviewer B (round 1): resolved — Same Lean fix as A1. Per the author's answer and the new title, the PR23/P0022 reading is now conditional on a separate bound on H_i, which is no longer claimed.
Reviewer C (round 1): resolved — Same Lean fix as A1, with a satisfiability test. Per the author, the Õ reading in PR.md is now conditional on a separate bound for these H_i, which addresses the overclaim.

### Issue B1 (reviewer B, severity major)
Location: Walk.lean / Pool.P0049.sum_le_walk_dyadic
Problem: The hypotheses are jointly unsatisfiable, so the theorem is vacuously true. Hyp.pos demands 0 < B j for every j ∈ ℕ, and hdy demands B i = 2 * B (i+1) for every i ∈ ℕ. Together they give B 0 = 2^m * B m ≥ 2^m for all m, which is impossible. The 'dyadic corollary' (total ≤ αT/√B0 + βT/B0 + 2Dh(α√B0+β) + ch) therefore says nothing about any instance. Fix: require the halving only for i < D (the proof only uses i < D, since B i ≤ B 0 is needed only up to D), or state it via sum_le_walk with an explicit bound on wt (i+1)·B i.
Evidence Evidence/DyadicVacuous.lean: does NOT compile (or was refused): ⚠ [18399/18404] Replayed Pool.Prelude
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [18400/18404] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18403/18404] Building Pool.P0049.EvB1 (1.9s)
error: Pool/P0049/EvB1.lean:13:16: unsolved goals
case succ
D : ℕ
B : ℕ → ℕ
T : ℕ
ev : ℕ → ℕ → Option ℕ
h : Pool.P0049.Hyp D B T ev
hdy : ∀ i < D, B i = 2 * B (i + 1)
m : ℕ
ih : B 0 = 2 ^ m * B m
⊢ m < D
Some required targets logged failures:
- Pool.P0049.EvB1
error: build failed

```lean
-- evidence: same Ev.dyadic_vacuous Pool.P0049.sum_le_walk_dyadic
import Pool.P0049.Walk

/-- `sum_le_walk_dyadic` holds vacuously: `Hyp.pos` (`0 < B j` for all `j`) together with
`B i = 2 * B (i+1)` for all `i` is impossible, since then `B 0 = 2^m * B m ≥ 2^m` for every `m`. -/
theorem Ev.dyadic_vacuous : type_of% @Pool.P0049.sum_le_walk_dyadic := by
  intro D B T ev h hdy
  exfalso
  have key : ∀ m, B 0 = 2 ^ m * B m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ih, hdy m, pow_succ]; ring
  have h1 := key (B 0)
  have hpos := h.pos (B 0)
  have hlt : B 0 < 2 ^ (B 0) := Nat.lt_two_pow_self
  have : 2 ^ (B 0) ≤ 2 ^ (B 0) * B (B 0) := Nat.le_mul_of_pos_right _ hpos
  omega

```
Author (round 1): [fixed] Fixed as in A1: `hdy : ∀ i < D, B i = 2 * B (i+1)`, with a test showing the hypotheses (Hyp plus dyadic) are met by a concrete instance.
Reviewer A (round 1): resolved — Same defect as A1, fixed by the i < D restriction and the satisfiability test.
Reviewer B (round 1): resolved — My evidence relied on halving for all i. The revised hypothesis restricts it to i < D, and a satisfying instance is in Tests.lean (checked).
Reviewer C (round 1): resolved — Fixed as in A1: the halving is required only for i < D, and a satisfying instance is exhibited in Tests.lean.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / last example
Problem: Labelled 'Negative control', but it is a positive computation (length 2 ≤ B0·H0 = 2). No negative control is present (e.g. an eviction table violating Hyp, or a quantity that the bound excludes).
Author (round 1): [fixed] The last example is relabelled as what it is: an exact computation showing that the bound of len_succ_le is attained (2 = B 0 · H_0). A genuine negative control is added: cross-parent eviction data (`evc`) violates `Hyp`.
Reviewer A (round 1): resolved — Tests.lean now relabels the computation as an exact attainment check. It also contains a genuine negative control: `¬ Hyp 1 Bx 4 evc` (cross-parent eviction data).
Reviewer B (round 1): resolved — The example is relabelled as an exact attainment check (2 = B0·H0). A genuine negative control, ¬ Hyp 1 Bx 4 evc, is added and builds.
Reviewer C (round 1): resolved — The example is relabelled as an exact attainment computation. A genuine negative control (`¬ Hyp 1 Bx 4 evc`, cross-parent data) is added in Tests.lean.

### Issue B3 (reviewer B, severity major)
Location: Walk.lean / Pool.P0049.sum_le_walk_dyadic; PR.md 'Proved' last bullet
Problem: As in step 1: the theorem is vacuously true, because 0 < B j for all j (Hyp.pos) and B i = 2·B(i+1) for all i (hdy) cannot hold together (B 0 ≥ 2^m for all m). PR.md nevertheless says it gives 'the form used in P0022 §1–§2' for PR23's parameters. That is an overclaim: no instance satisfies it. Fix: assume halving only for i < D (the proof only needs B i ≤ B 0 and B i = 2 B(i+1) for i < D), and add a test instance showing the hypotheses can be met.
Evidence Evidence/DyadicVacuous.lean: does NOT compile (or was refused): ⚠ [18399/18404] Replayed Pool.Prelude
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [18400/18404] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18403/18404] Building Pool.P0049.EvB3 (2.0s)
error: Pool/P0049/EvB3.lean:13:16: unsolved goals
case succ
D : ℕ
B : ℕ → ℕ
T : ℕ
ev : ℕ → ℕ → Option ℕ
h : Pool.P0049.Hyp D B T ev
hdy : ∀ i < D, B i = 2 * B (i + 1)
m : ℕ
ih : B 0 = 2 ^ m * B m
⊢ m < D
Some required targets logged failures:
- Pool.P0049.EvB3
error: build failed

```lean
-- evidence: same Ev.dyadic_vacuous Pool.P0049.sum_le_walk_dyadic
import Pool.P0049.Walk

/-- `sum_le_walk_dyadic` holds vacuously: `Hyp.pos` (`0 < B j` for all `j`) together with
`B i = 2 * B (i+1)` for all `i` is impossible, since then `B 0 = 2^m * B m ≥ 2^m` for every `m`. -/
theorem Ev.dyadic_vacuous : type_of% @Pool.P0049.sum_le_walk_dyadic := by
  intro D B T ev h hdy
  exfalso
  have key : ∀ m, B 0 = 2 ^ m * B m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ih, hdy m, pow_succ]; ring
  have h1 := key (B 0)
  have hpos := h.pos (B 0)
  have hlt : B 0 < 2 ^ (B 0) := Nat.lt_two_pow_self
  have : 2 ^ (B 0) ≤ 2 ^ (B 0) * B (B 0) := Nat.le_mul_of_pos_right _ hpos
  omega

```
Author (round 1): [fixed] Fixed as in A1/A2. The statement is restricted to i < D, the instance is shown to satisfy it, and the PR.md claim about the PR23/P0022 form is narrowed (it is conditional on a bound for these H_i that is not given here).
Reviewer A (round 1): resolved — Same as A1/A2: the hypothesis is restricted, an instance satisfies it, and the PR23/P0022-form claim is made conditional.
Reviewer B (round 1): resolved — The Lean is fixed as in A1/B1, and the overclaimed correspondence is removed from the description (title now says restart-without-inheritance, not PR23's walk).
Reviewer C (round 1): resolved — Same as A1/A2: the hypothesis is restricted to i < D, satisfiability is tested, and the PR.md claim about the P0022 form is narrowed to be conditional on a bound for these H_i.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean last example
Problem: Labelled 'Negative control', but it is a positive computation. There is no negative control. Minor.
Author (round 1): [fixed] Same as B2: the example is relabelled and a real negative control (`¬ Hyp 1 Bx 4 evc`) is added.
Reviewer A (round 1): resolved — Same as B2: a real negative control was added.
Reviewer B (round 1): resolved — Duplicate of B2; resolved by the same revision.
Reviewer C (round 1): resolved — Same as B2.

### Issue C1 (reviewer C, severity major)
Location: Walk.lean / Pool.P0049.Hyp (field ev_le) and every result using it (len_le, len_succ_le, sum_le_walk, sum_le_walk_dyadic)
Problem: Hyp.ev_le requires every good interval of thread j+1 to end at or before the end of the enclosing thread-j epoch. In Peng–Rubinstein's algorithm (their §4.2, Algorithm 8, inheritance), a copy of i* that survives a restart of its thread is moved to a coarser thread, so its eviction time t(a) can lie beyond the parent epoch. PR23's walk intervals therefore can cross parent-epoch ends; PR23's Lemma 4.18 handles that case (long intervals are counted separately), whereas this file cannot express it. A user who models PR23 must either break Hyp or declare such epochs bad (ev = none). In the latter case H_k counts epochs whose copy merely reaches the restart uncovered, not PR23's 'survives till the end' epochs. PR23's bad-epoch bound |H_r| = Õ(n) (via pool growth) then no longer applies to H_k. The deterministic statements are correct as stated, but they are the walk of a restart-without-inheritance scheme, not literally PR23's walk. Whether this matters depends on the description's claims (to be checked in step 2): the claims should say so, or name the extra argument needed to bound H_k in that scheme.
Evidence Evidence/CrossParent.lean: does NOT compile (or was refused): th the module system; consider adding `module` to the start of this file
⚠ [18400/18406] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18405/18406] Building Pool.P0049.EvC1 (1.0s)
error: Pool/P0049/EvC1.lean:10:46: Ambiguous term
  evc
Possible interpretations:
  _root_.evc : ℕ → ℕ → Option ℕ
  
  Tests.evc : ℕ → ℕ → Option ℕ
error: Pool/P0049/EvC1.lean:12:70: Ambiguous term
  evc
Possible interpretations:
  _root_.evc : ℕ → ℕ → Option ℕ
  
  Tests.evc : ℕ → ℕ → Option ℕ
error: Pool/P0049/EvC1.lean:12:61: unsolved goals
h : Hyp 1 Bx 4 sorry
⊢ sorry () 1 0 = some 3
Some required targets logged failures:
- Pool.P0049.EvC1
error: build failed

```lean
-- evidence: other Ev.crossParent_not_hyp
import Pool.P0049.Tests
open Pool.P0049 Pool.P0049.Tests

/-- Eviction data in which the copy entering thread 1 at round 0 is covered only at round 3,
after the end (round 2) of its enclosing thread-0 epoch (as happens in PR23 when a surviving copy is
inherited by a coarser thread). Such data is excluded by `Hyp`. -/
def evc (k a : ℕ) : Option ℕ := if k = 1 ∧ a = 0 then some 3 else none

theorem Ev.crossParent_not_hyp : ¬ Hyp 1 Bx 4 evc := by
  intro h
  have := h.ev_le 0 0 3 le_rfl (by simp [Bx]) (by norm_num) (by simp [evc])
  simp [Bx] at this

```
Author (round 1): [concede] Correct. Hyp.ev_le makes this a restart-without-inheritance walk: a good interval never crosses its parent epoch end. PR23's inheritance walk is not modelled, and the reviewer's cross-parent data is now a negative control in Tests.lean. No Lean statement changes. The claims are narrowed: the title, PR.md (first limitation) and the Walk.lean module docstring now say that this is not PR23's inheritance walk. They also say that encoding PR23 requires ev = none for copies not covered before their parent epoch ends, and that H_i then counts more than PR23's bad epochs.
Reviewer A (round 1): resolved — No Lean change is needed: the statements are correct for what they model. The harness-printed title now says 'restart-without-inheritance model (not PR23's inheritance walk)'. Per the author, the module docstring and the first limitation state that PR23 encodings need ev = none for uncovered-at-restart copies, so H_i counts more than PR23's bad epochs. The cross-parent data is a Tests negative control. That is an honest narrowing.
Reviewer B (round 1): resolved — Conceded and scoped. The Walk.lean docstring (line 19ff) and the title now say restart-without-inheritance and not PR23's inheritance walk. The cross-parent data is a negative control. The Lean statements are correct for this model.
Reviewer C (round 1): resolved — The author concedes. The model is now named restart-without-inheritance: the PR title reads 'in a restart-without-inheritance model (not PR23's inheritance walk)', and the Walk.lean docstring states that cross-parent (inheritance) data must be encoded as none. My cross-parent data is now a negative control in Tests.lean. Scoping the claims was the fix I asked for; the Lean statements are correct for this model.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean, last example ('Negative control')
Problem: The comment says the thread-1 good intervals have length 1 ≤ B 0·H_0 = 2 and the bound is 'attained up to the factor 2'. But the example computes len = 2, which includes the deepest bad epoch [1,2), so the bound is attained exactly. The example is also not a negative control (no case that must fail). Wording only.
Author (round 1): [fixed] The wording is corrected: the thread-1 events, i.e. the good interval [0,1) and the bad deepest epoch [1,2), have total length 2 = B 0 · H_0, so the bound is attained exactly. The example is no longer called a negative control; a genuine one is added (B2).
Reviewer A (round 1): resolved — The comment is corrected: the thread-1 events [0,1) and [1,2) have total length 2 = B 0 · H_0, so the bound is attained exactly. The example is no longer called a negative control, and a genuine one (¬ Hyp … evc) was added.
Reviewer B (round 1): resolved — The wording now says the bound is attained exactly (the good interval [0,1) plus the bad deepest epoch [1,2), total length 2).
Reviewer C (round 1): resolved — Tests.lean now says the thread-1 events (good [0,1) and the deepest bad [1,2)) total 2 = B 0·H_0, attained exactly, and no longer calls it a negative control.

### Issue C3 (reviewer C, severity major)
Location: PR.md title, 'Setting', 'The walk', 'Limitations'; Walk.lean Pool.P0049.Hyp.ev_le
Problem: The PR is presented as PR23's walk (Algorithm 12, L4.18), with the H_i to be bounded downstream by PR23's L4.19 (P0045 C5). But Hyp.ev_le forbids good intervals that cross the end of the parent epoch, while PR23's Algorithm 8 moves a copy that survives a restart into a coarser thread, so PR23's t(a) can lie beyond the parent epoch (Evidence/CrossParent.lean, VALID: such eviction data violates Hyp). Under this Hyp, a PR23 analysis must set ev = none for every epoch whose copy is not covered before its parent epoch ends. H_i then counts more than PR23's bad epochs ('survives till the end'). PR23's L4.19 bound (via 'a passive copy in a bad epoch stays forever, so the pool grows') does not apply to these H_i: in a scheme without inheritance, such copies are discarded at the restart and do not accumulate. The Lean is correct, but the description overclaims the correspondence and omits this limitation. Fix: state up front that the model is restart-without-inheritance (good intervals stay inside the parent epoch), that it is not PR23's inheritance walk, and that a bound on these H_i needs its own argument (or extend Hyp/walk to cross-thread intervals as in PR23 L4.18's long-interval case).
Evidence Evidence/CrossParent.lean: does NOT compile (or was refused): th the module system; consider adding `module` to the start of this file
⚠ [18400/18406] Ran Pool.Prelude:irArts
warning: Pool/Prelude.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✖ [18405/18406] Building Pool.P0049.EvC3 (2.1s)
error: Pool/P0049/EvC3.lean:10:46: Ambiguous term
  evc
Possible interpretations:
  _root_.evc : ℕ → ℕ → Option ℕ
  
  Tests.evc : ℕ → ℕ → Option ℕ
error: Pool/P0049/EvC3.lean:12:70: Ambiguous term
  evc
Possible interpretations:
  _root_.evc : ℕ → ℕ → Option ℕ
  
  Tests.evc : ℕ → ℕ → Option ℕ
error: Pool/P0049/EvC3.lean:12:61: unsolved goals
h : Hyp 1 Bx 4 sorry
⊢ sorry () 1 0 = some 3
Some required targets logged failures:
- Pool.P0049.EvC3
error: build failed

```lean
-- evidence: other Ev.crossParent_not_hyp
import Pool.P0049.Tests
open Pool.P0049 Pool.P0049.Tests

/-- Eviction data in which the copy entering thread 1 at round 0 is covered only at round 3,
after the end (round 2) of its enclosing thread-0 epoch (as happens in PR23 when a surviving copy is
inherited by a coarser thread). Such data is excluded by `Hyp`. -/
def evc (k a : ℕ) : Option ℕ := if k = 1 ∧ a = 0 then some 3 else none

theorem Ev.crossParent_not_hyp : ¬ Hyp 1 Bx 4 evc := by
  intro h
  have := h.ev_le 0 0 3 le_rfl (by simp [Bx]) (by norm_num) (by simp [evc])
  simp [Bx] at this

```
Author (round 1): [concede] Agreed. The correspondence was overclaimed. The title now reads 'Multi-thread bad-epoch walk in a restart-without-inheritance model (not PR23's inheritance walk)'. The first limitation in PR.md states three things: (i) the model is restart-without-inheritance; (ii) PR23's L4.19 bound (pool growth from permanent passive copies) does not apply to these H_i as stated; (iii) a bound on them needs its own argument, or an extension of Hyp and the walk to cross-thread intervals as in PR23 L4.18's long-interval case, and neither is done here. The dyadic corollary's Õ reading is made conditional on such a bound. The Lean statements are unchanged apart from the A1 fix.
Reviewer A (round 1): resolved — The title is narrowed (verified in the harness header). Per the author's account, the limitations state that PR23's L4.19 bound does not apply to these H_i and that a bound needs its own argument; the dyadic Õ reading is made conditional on it. I could not read the revised PR.md in my workspace, so I rely on the title and the author's itemized account; the Lean is consistent with that account.
Reviewer B (round 1): resolved — The title is narrowed to 'restart-without-inheritance model (not PR23's inheritance walk)', and the author states the limitation that PR23's L4.19 bound does not apply to these H_i and needs its own argument. No remaining claim exceeds the Lean.
Reviewer C (round 1): resolved — The title and the first limitation (per the author's answer and the title shown) now state the three points I asked for: (i) the model is restart-without-inheritance, not PR23's walk; (ii) PR23's L4.19 bound does not apply to these H_i as stated; (iii) bounding them needs its own argument or a cross-thread extension, which is not done here. The dyadic Õ reading is conditional on such a bound. This removes the overclaim.


## Panel 1 (first): final votes
- Reviewer A: accept — All issues are fixed or honestly scoped. The dyadic corollary now assumes halving only for i < D; Tests.lean shows it is satisfiable together with Hyp, so it is no longer vacuous, and no vacuity evidence typechecks on the current revision. The restart-without-inheritance limitation is stated in the title and limitations, and cross-parent data is a negative control. The main results (partition, per-thread length bound, nb_le_card, sum_le_walk) state what the description says.
- Reviewer B: accept — The only defect (the vacuous dyadic corollary) is fixed: halving is required only for i < D, and Tests.lean exhibits an instance satisfying Hyp and the new hypothesis. The test labels are corrected and a genuine negative control (¬ Hyp 1 Bx 4 evc) is added. The PR23 correspondence is scoped to a restart-without-inheritance model, in the title and the docstring. No evidence is valid on the current revision. The remaining statements (partition, per-thread length bound, cost bound) are correct and non-vacuous.
- Reviewer C: accept — The deterministic walk results are correct and non-vacuous for the model they state: the partition of [0,T), the per-thread length bound, the cost assembly, and the dyadic corollary, now satisfiable via the i < D restriction with a test instance. The claims are scoped to a restart-without-inheritance model, explicitly not PR23's inheritance walk, and the bound on H_i is left to a separate argument. No valid evidence of a defect remains on the current revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands