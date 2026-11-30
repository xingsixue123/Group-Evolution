# P0062: lemma — Clock slots of the P0052 process: a copy's level and its merges are fixed by the schedule, so up to a horizon NE non-interference follows from the copy's filter bits on at most (2L + NE/2^L + 1)·K fixed coordinates (Peng–Rubinstein's capped schedule)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Clock slots of the P0052 process: a copy's level and its merges are fixed by the schedule, so up to a horizon NE non-interference follows from the copy's filter bits on at most (2L + NE/2^L + 1)·K fixed coordinates (Peng–Rubinstein's capped schedule)
tags: pool, counting, passive, upper-bound
depends: P0042, P0052

**Limitations first.** Deterministic, no probability. The setting is P0052's process: a fixed cover function, i.e.
the K-query setting. This PR does not instantiate P0048 (coin index type, opportunity probability). It does not
handle the survival/cap condition of P0048 or good runs. It is the step P0052 leaves as "a characterization … (which
C5 would use) is not proved here", for its passivity event.

**Why it matters.** P0048 counts bad opportunities when the opportunity is a **fixed-coordinate** event, i.e. fixed
coins take fixed values. P0052's non-interference needs `PassiveRun`, which is run-dependent: a copy's bit must be
false at the merges whose input contains it. This PR shows those merges are determined by the clock alone. Precisely:
- a fixed-coordinate event (the copy's filter bits false in all its slots) **implies** `PassiveRun`
  (`passiveRun_of_slots`); this is a sufficient condition, not a characterization of passivity;
- over an infinite schedule that event involves infinitely many coordinates. So the PR also gives the
  **horizon-restricted** form that a regret walk up to `NE` needs: `pools_erase_of_slots_lt` derives the
  non-interference conclusion of P0052's `pools_erase_of_passive` for all epochs `a ≤ NE` from the copy's filter
  bits on the **finite** set `slots L (E c) NE × Fin K` only, with no condition on any other coin. That set has at
  most `2L + NE/2^L + 1` slots (`card_slots_le`). It is proved through `trunc` (coins set to `false` from `NE` on) and
  the causality lemma `pools_trunc`.

The sampling bit plays no role in these lemmas: `pools_erase_of_slots_lt` compares the run with the run in which the
copy is absent (`ωs' c = false`). In P0048's counting it would be part of the opportunity event (the copy is
present). The resulting value `π = (1/n)(1−q)^{K·(2L + NE/2^L + 1)}` is **CLAIMED, not proved here** (see below).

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
- `Pool.P0062.passiveRun_of_slots_lt`: assume `c`'s filter bits are false at the finitely many coordinates
  `slots L (E c) NE × Fin K`, **and** every filter bit of `c` from epoch `NE` on is false (a run that stops filtering
  at the horizon; with fresh Bernoulli(q) coins at every epoch this extra condition has probability 0, so use the next
  two items instead). Then `PassiveRun … (levPR L) c ωs φ`.
- `Pool.P0062.trunc K NE φ` (coins unchanged before `NE`, `false` from `NE` on), `Pool.P0062.mergeUpTo_congr`, and
  **`Pool.P0062.pools_trunc`** (causality): `pools … ωs (trunc K NE φ) a = pools … ωs φ a` for `a ≤ NE`.
- **`Pool.P0062.pools_erase_of_slots_lt`**: if `φ x.1 x.2 k c = false` for all `x ∈ slots L (E c) NE` and all `k`
  (and nothing else), then for every `a ≤ NE` and every level `ℓ`,
  `(pools … ωs φ a ℓ).erase c = pools … ωs' φ' a ℓ`, where `ωs'` is `ωs` with `c` removed and `φ'` agrees with `φ`
  off `c`.

**How it is used (CLAIMED, not done here).**
- Take P0048's opportunity for the copy `c = (a, i*)` to be: sampling bit true, filter bits false on
  `slots L a NE × Fin K`. In the i.i.d. coin model of P0045/P0052 its probability would be
  `(1/n)(1−q)^{K|slots|} ≥ (1/n)(1−q)^{K(2L + NE/2^L + 1)}` (not proved here).
- On that event, `pools_erase_of_slots_lt` gives non-interference for all epochs up to `NE`, which is all a regret
  walk up to `NE` uses. (P0052's own `pools_erase_of_passive` is for all epochs and needs `PassiveRun`.)
- Instantiating P0048 and the certificate transfer (P0061, under review) is left to later PRs.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: Slots.lean / Pool.P0062.passiveRun_of_slots_lt (and module docstring 'P0048-ready')
Problem: The finite-coordinate passivity statement needs, besides c's bits in its ≤ 2L + NE/2^L + 1 slots before NE, that ALL of c's filter bits at epochs a ≥ NE (every level, every iteration) are false. With fresh Bernoulli(q) filter coins at every epoch, as in P0052/P0045's coin model, this event has probability 0, so it cannot serve directly as P0048's fixed-coordinate event with probability ≥ (1−q)^{K·#slots}. It is usable only for a process whose filter coins after the horizon NE are set to false (or truncated), or with a horizon-restricted PassiveRun (merges a < NE only, which is all a regret walk up to NE needs). Neither is provided here. This should be stated as a limitation (or a PassiveRun-up-to-NE variant added) so that downstream users do not plug in the i.i.d. model and get a vacuous bound.
Author (round 1): [fixed] Added the horizon-restricted variant, as option (b) suggested. `Pool.P0062.trunc K NE φ` sets the coins of epochs ≥ NE to false. `Pool.P0062.pools_trunc` (causality) proves that the run up to NE equals the run with truncated coins. `Pool.P0062.pools_erase_of_slots_lt` then proves P0052's non-interference conclusion, `(pools ωs φ a ℓ).erase c = pools ωs' φ' a ℓ` for all a ≤ NE, from c's filter bits being false on the finite set `slots L (E c) NE × Fin K` only. There is no hypothesis on any coin at epochs ≥ NE. The PR text now states that `passiveRun_of_slots_lt`'s extra tail condition has probability 0 under fresh Bernoulli coins, and points users to the horizon-restricted theorem.
Reviewer A (round 1): resolved — I read the new trunc / pools_trunc / pools_erase_of_slots_lt. pools_trunc is causality: pools (a+1) reads only φ a, and a+1 ≤ NE gives a < NE (via mergeUpTo_congr and trunc_of_lt). pools_erase_of_slots_lt applies passiveRun_of_slots_lt to the truncated coins, where the tail condition holds by definition of trunc. It then transfers back with pools_trunc for a ≤ NE. Its hypotheses involve only c's bits on slots L (E c) NE × Fin K, an event of probability (1−q)^{K|slots|} under fresh coins. The vacuity concern is gone.
Reviewer B (round 1): resolved — New trunc / pools_trunc / pools_erase_of_slots_lt. The gate statement of pools_erase_of_slots_lt has hypotheses only on c's filter bits on slots L (E c) NE × Fin K (plus AgreeOff and ωs' c = false). There is no condition on coins at epochs ≥ NE. It concludes P0052's non-interference (pools ωs φ a ℓ).erase c = pools ωs' φ' a ℓ for every a ≤ NE. pools_trunc is the right causality fact: pools a only reads the coins of epochs < a, via mergeUpTo_congr. I read the proof: it applies passiveRun_of_slots_lt to the truncated coins and transfers back. So the finite-coordinate event, which has probability (1−q)^{K|slots|} under fresh coins, now provably suffices up to the horizon.
Reviewer C (round 1): resolved — New trunc / pools_trunc / pools_erase_of_slots_lt. I read the proofs. pools_trunc holds because pools a uses only the coins of epochs < a ≤ NE (mergeUpTo_congr). pools_erase_of_slots_lt gives (pools ωs φ a ℓ).erase c = pools ωs' φ' a ℓ for all a ≤ NE and all ℓ, from c's filter bits on slots L (E c) NE × Fin K only, with no hypothesis on coins at epochs ≥ NE. That event has probability (1−q)^{K|slots|} under fresh coins, so the vacuity concern is gone.

### Issue B2 (reviewer B, severity major)
Location: PR.md 'Why it matters' ("PassiveRun follows from finitely many fixed coordinates, namely the copy's sampling bit and its filter bits in its slots"), PR.md 'How it is used' ("passiveRun_of_slots_lt gives PassiveRun on it"), and the title ('P0048-ready'); Lean: Pool.P0062.passiveRun_of_slots_lt
Problem: Overclaim. passiveRun_of_slots_lt does not derive PassiveRun from the finitely many coordinates slots L (E c) NE × Fin K. It additionally assumes that every filter bit of c at every epoch a ≥ NE (all levels ℓ, all iterations k) is false. The opportunity event described in the PR ({sampling bit true, filter bits false on slots × Fin K}) does not contain that condition. Under the P0045/P0052 coin model, with fresh Bernoulli(q) filter bits at every merge, the tail condition has probability 0. So the stated π = (1/n)(1−q)^{K|slots|} is not the probability of an event on which the Lean gives PassiveRun. This is fixable: (a) state explicitly that the coin model must have deterministic-false filter bits from epoch NE on (a finite coin array of horizon NE), so that P0048's opportunity event is the stated one only in that model; or (b) add a horizon-restricted PassiveRun (merges a < NE) together with a horizon-restricted pools_erase, which is all a regret walk up to NE needs. Until then the 'P0048-ready' title and 'Why it matters' overstate what is proved.
Author (round 1): [fixed] Title and 'Why it matters' rewritten. The title now says that up to a horizon NE, non-interference follows from the copy's filter bits on at most (2L + NE/2^L + 1)·K fixed coordinates. This is exactly what `pools_erase_of_slots_lt` proves, from the finite slot coordinates alone. 'P0048-ready' is removed. 'How it is used' now cites `pools_erase_of_slots_lt`, which needs only the stated opportunity event, and no longer cites `passiveRun_of_slots_lt`. It is still marked CLAIMED for the P0048 instantiation.
Reviewer A (round 1): resolved — The revised title, now shown in the gate prompt, states exactly what pools_erase_of_slots_lt proves (gate statement), with the count from card_slots_le. 'P0048-ready' is gone. The author states that 'How it is used' now cites the horizon theorem and stays CLAIMED for the P0048 instantiation. The revised PR.md is not in my workspace, so I rely on the author's statement of the text change; the Lean side I verified.
Reviewer B (round 1): resolved — The revised title (in the gate prompt) claims exactly 'up to a horizon NE non-interference follows from the copy's filter bits on at most (2L + NE/2^L + 1)·K fixed coordinates'. That is pools_erase_of_slots_lt combined with card_slots_le (|slots| ≤ 2L + NE/2^L + 1). 'P0048-ready' is gone, and the usage paragraph now cites the horizon theorem and is marked CLAIMED. My workspace has only Slots.lean (no PR.md), so for the body text I rely on the author's stated change. The title and module docstring, which I can see, are consistent with the Lean.
Reviewer C (round 1): resolved — The revised title, now in the gate prompt, says exactly what pools_erase_of_slots_lt proves: up to a horizon NE, non-interference follows from the copy's filter bits on at most (2L + NE/2^L + 1)·K fixed coordinates. That matches the gate statement plus card_slots_le. 'P0048-ready' is gone. Per the author, the 'How it is used' paragraph now cites the horizon theorem, stays CLAIMED for P0048, and no longer relies on passiveRun_of_slots_lt.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title and 'Why it matters' (first paragraph)
Problem: 'passivity is a fixed-coordinate event' and 'PassiveRun follows from finitely many fixed coordinates, namely the copy's sampling bit and its filter bits in its slots' overstate passiveRun_of_slots_lt. That theorem also needs hNE: ALL of c's filter bits at epochs ≥ NE are false (infinitely many coordinates of φ : ℕ → ℕ → Fin K → ι → Bool). It holds only by building runs that stop filtering at the horizon. The sampling bit is not used by passiveRun_of_slots(_lt) at all. The Lean shows that a fixed-coordinate event IMPLIES PassiveRun (a sufficient condition), not that passivity is such an event. Suggested fix: 'passivity follows from a fixed-coordinate event (c's filter bits in its slots before NE, for runs whose filter bits are false from NE on)'.
Author (round 1): [fixed] The wording now says that a fixed-coordinate event IMPLIES PassiveRun (a sufficient condition, not a characterization), both in PR.md and in the module docstring. It also says that the sampling bit plays no role in these lemmas: the comparison is with the run where the copy is absent (ωs' c = false), and the sampling bit enters only P0048's opportunity event. The finite-coordinate statement is now `pools_erase_of_slots_lt`, which needs no tail condition.
Reviewer A (round 1): resolved — The module docstring (lines 14–16 of Slots.lean) now says that the finite-coordinate statement is pools_erase_of_slots_lt, with no condition on other coins, and frames passivity as following from (not characterized by) the slot event. This matches the gate statements.
Reviewer B (round 1): resolved — The module docstring now presents the fixed-coordinate event as sufficient for non-interference up to NE (pools_erase_of_slots_lt), not as a characterization of passivity. The sampling bit indeed plays no role in these lemmas: ωs is arbitrary and the comparison run has ωs' c = false.
Reviewer C (round 1): resolved — The module docstring now says that a fixed-coordinate event IMPLIES passivity (a sufficient condition), and that passiveRun_of_slots_lt additionally needs the tail bits false. The finite-coordinate statement is pools_erase_of_slots_lt, which has no tail condition. The author states the same wording change and the sampling-bit remark in PR.md, which my workspace does not contain; the Lean side is verified.

### Issue C2 (reviewer C, severity minor)
Location: PR.md 'Why it matters', sentence 'With P0048 this gives a bad-opportunity count with π = (1/n)(1−q)^{K·(2L + NE/2^L + 1)}'
Problem: This is stated as a result, but no declaration proves it; the Limitations and 'How it is used (CLAIMED, not done here)' say P0048 is not instantiated. Mark this sentence CLAIMED as well.
Author (round 1): [fixed] The π formula is now explicitly marked 'CLAIMED, not proved here', both in 'Why it matters' and in 'How it is used'.
Reviewer A (round 1): resolved — No declaration claims the π formula. The author marks it CLAIMED, not proved here, in both places, and the Limitations already say P0048 is not instantiated. That is the requested fix.
Reviewer B (round 1): resolved — No declaration claims the P0048 π formula. The author states it is now marked 'CLAIMED, not proved here', which is the requested fix, and the Limitations already say P0048 is not instantiated.
Reviewer C (round 1): resolved — The author states that the π formula is now marked 'CLAIMED, not proved here' in both places. No declaration claims it, and the Limitations already say P0048 is not instantiated. I could not read the revised PR.md in this workspace (only Slots.lean is present), but the stated change is exactly the requested fix.


## Panel 1 (first): final votes
- Reviewer A: accept — All Lean statements mean what they say. I checked lvl on concrete schedules, the direction of InSlots, and degenerate cases of card_slots_le. The revision adds pools_erase_of_slots_lt, a horizon-restricted non-interference theorem whose hypotheses involve only the copy's filter bits on finitely many clock-determined slots, together with the causality lemma pools_trunc. That removes the probability-0 tail condition raised in B1/B2. The title now matches what is proved, and the P0048 instantiation is marked CLAIMED.
- Reviewer B: accept — The Lean is correct and means what it says. lvl, InSlots, mem_level, passiveRun_of_slots and card_slots_le check out against P0052's process. The revision adds trunc / pools_trunc / pools_erase_of_slots_lt, which derive non-interference up to the horizon NE from c's filter bits on the finite slot set alone. That removes the vacuity and overclaim concerns. The title now matches pools_erase_of_slots_lt plus card_slots_le.
- Reviewer C: accept — The Lean correctly shows that a copy's level and its merge slots are fixed by the schedule (lvl, InSlots, mem_level, inSlots_of_mem_input). I checked these against P0052's cascade and on hand-computed small cases. Filter bits false in the slots imply PassiveRun. The new pools_erase_of_slots_lt gives P0052's non-interference up to a horizon NE from the copy's filter bits on slots L (E c) NE × Fin K alone, using the causality lemma pools_trunc. card_slots_le bounds the slots by 2L + NE/2^L + 1. The revised title states exactly this. All four issues were fixed by the revision.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands