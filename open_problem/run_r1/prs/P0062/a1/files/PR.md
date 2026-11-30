type: lemma
title: Clock slots of the P0052 process: a copy's level and its merges are fixed by the schedule, so passivity is a fixed-coordinate event (P0048-ready), with at most 2L + NE/2^L + 1 slots under Peng–Rubinstein's capped schedule
tags: pool, counting, passive, upper-bound
depends: P0042, P0052

**Limitations first.** Deterministic, no probability. The setting is P0052's process: a fixed cover function, i.e.
the K-query setting. This PR does not instantiate P0048 (coin index type, opportunity probability). It does not
handle the survival/cap condition of P0048 or good runs. It is the step P0052 leaves as "a characterization … (which
C5 would use) is not proved here", for its passivity event.

**Why it matters.** P0048 counts bad opportunities when the opportunity is a **fixed-coordinate** event, i.e. fixed
coins take fixed values. P0052's non-interference needs `PassiveRun`, which is run-dependent: a copy's bit must be
false at the merges whose input contains it. This PR shows those merges are determined by the clock alone. So
`PassiveRun` follows from finitely many fixed coordinates, namely the copy's sampling bit and its filter bits in its
**slots**. With P0048 this gives a bad-opportunity count with
`π = (1/n)(1−q)^{K·(2L + NE/2^L + 1)}`. That is a constant over `n` once `qK(2L+2) ≤ 1/2` and `NE ≤ 2^L`.

**`Pool/P0062/Slots.lean`**:
- `Pool.P0062.lvl lev e a`: the level at the start of epoch `a` of a surviving copy that entered at `e`. It is `0` at
  entry (`Pool.P0062.lvl_self`), and `Pool.P0062.lvl_succ`: `lvl e (a+1) = max (lvl e a) (lev a + 1)` for `e ≤ a`.
  The reason: the cascade carries everything at levels `≤ lev a` to level `lev a + 1`.
- `Pool.P0062.mem_stage_level`: during the cascade of epoch `a`, a copy in level `j` of
  `beforeMerge … a m` (after merges `0..m−1`) has `j = max (lvl (E c) a) m`.
- **`Pool.P0062.mem_level`**: for every run and every copy `c`:
  - if `c` is in sub-pool `j` after `a` epochs, then `E c < a` and `j = lvl (E c) a`;
  - if `c` is in level `j` of the start pool of epoch `a`, then `E c ≤ a` and `j = lvl (E c) a`.
- `Pool.P0062.InSlots lev e a ℓ :⇔ e ≤ a ∧ ℓ ≤ lev a ∧ lvl lev e a ≤ ℓ + 1`.
  `Pool.P0062.inSlots_of_mem_input`: a copy in the input
  `beforeMerge … a ℓ (ℓ+1) ∪ beforeMerge … a ℓ ℓ` of merge `(a, ℓ)` (with `ℓ ≤ lev a`) satisfies
  `InSlots lev (E c) a ℓ`.
- `Pool.P0062.passiveIter_of_not_mem`: a copy outside a merge's input is trivially passive there.
- **`Pool.P0062.passiveRun_of_slots`**: if `φ a ℓ k c = false` for all `k` and all `(a, ℓ)` with
  `InSlots lev (E c) a ℓ`, then `PassiveRun … c ωs φ` holds for **every** `ωs` and every value of the other coins.
- `Pool.P0062.levPR L a = min (padicValNat 2 (a+1)) L`: PR23's schedule (merge levels `0..ν₂(a+1)`), capped at `L`.
  `Pool.P0062.le_levPR_iff`: for `j ≤ L`, `j ≤ levPR L a ↔ 2^j ∣ a+1`.
- `Pool.P0062.lvl_mono`: levels never decrease. `Pool.P0062.lev_le_of_inSlots`: in a slot `(a, ℓ)`, every earlier
  epoch since entry merged at most up to `ℓ`.
- Counting lemmas:
  - `Pool.P0062.card_two`: at most two `a ∈ [e, NE)` with `2^ℓ ∣ a+1` precede the first multiple of `2^{ℓ+1}`.
  - `Pool.P0062.card_mult`: at most `NE/2^L + 1` epochs in `[e, NE)` have `2^L ∣ a+1`.
- `Pool.P0062.slots L e NE`: the finite set of slots `(a, ℓ)` with `a < NE`. **`Pool.P0062.card_slots_le`**:
  `|slots L e NE| ≤ 2L + NE/2^L + 1`. Each level below `L` contributes at most 2 slots; the top level contributes the
  multiples of `2^L`. `Pool.P0062.mem_slots` (membership).
- **`Pool.P0062.passiveRun_of_slots_lt`**: assume `c`'s filter bits are false at the finitely many coordinates
  `slots L (E c) NE × Fin K`, and every filter bit from epoch `NE` on is false (a run that stops filtering at the
  horizon). Then `PassiveRun … (levPR L) c ωs φ`.

**How it is used (CLAIMED, not done here).**
- Take P0048's opportunity for the copy `c = (a, i*)` to be: sampling bit true, filter bits false on
  `slots L a NE × Fin K`.
- Its probability is `(1/n)(1−q)^{K|slots|}`. `passiveRun_of_slots_lt` gives `PassiveRun` on it.
- That is what P0052's `pools_erase_of_passive` needs, and P0061's `cert_transfer` (under review) builds on it.
