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
