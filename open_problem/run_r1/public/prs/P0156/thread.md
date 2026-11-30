# P0156: lemma — Design Z's member process with (b″) as RETIREMENT, data/pool side only (a retired member's cover data grow by a fake 1 per round until a merge removes it; the play side — it leaves ALG and its slot plays BASE — is design intent, not formalized), and its pool sizes: P0109's bound holds for every FIXED slot sequence and retirement rule (averaging needs both independent of the sampling/filter coins); via a generic adapted-data threaded process (any per-unit data update, P0095 as an instance) whose pools obey P0109's bound; plus the copy-last coupling with retirement and its copy-free bridge. Part of P0136's open step S2 (sizes only; P0119's bad-point count is not done)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Design Z's member process with (b″) as RETIREMENT, data/pool side only (a retired member's cover data grow by a fake 1 per round until a merge removes it; the play side — it leaves ALG and its slot plays BASE — is design intent, not formalized), and its pool sizes: P0109's bound holds for every FIXED slot sequence and retirement rule (averaging needs both independent of the sampling/filter coins); via a generic adapted-data threaded process (any per-unit data update, P0095 as an instance) whose pools obey P0109's bound; plus the copy-last coupling with retirement and its copy-free bridge. Part of P0136's open step S2 (sizes only; P0119's bad-point count is not done)
tags: pool, capacity, upper-bound, coin-model
depends: P0136, P0109, P0095, P0073, P0065, P0148

**What this is.** P0136 (Design Z) evicts a member by rule (b″) at **any round**. In P0065/P0095's threaded process,
copies leave the pools only at merges, and P0109's pool-size bound is proved for P0095's process only. P0136 lists
"FO pool sizes with (b″)" as open step S2. This PR closes the **pool-size half** of S2 for a slightly modified design.
It does not touch the bad-point half (P0119).

**The design change: (b″) as retirement (CLAIMED harmless, see the end).** Only the data/pool side below is in Lean:
`zRun` models the cover data, the pools and the retired set. Neither ALG nor BASE appears in the Lean, and the
play-side items (leaving ALG, the slot playing BASE) are design intent. A member that triggers (b″):
- **retires**: it leaves ALG, and when its slot comes up the round plays BASE (like an empty slot);
- stays in its pools until a later merge removes it (by a cover, as for any copy);
- from then on, its cover data grow by a **fake 1 per round**, instead of its slot estimates.

The fake increment dominates every per-round loss in `[0, 1]`, ALG's included (`Pool.P0156.Lint_retired`). So a
chain member's data still upper-bound ALG's loss on the segments where it is retired.

**Generic process (`Pool/P0156/GRun.lean`).** P0109's proof uses only three facts:
- the pools are P0065's `tpools` on the process's own data;
- the data up to `a + 1` read only filter bits of units `< a`;
- the increments are bounded.

So:
- `Pool.P0156.gRun`: a threaded process with an arbitrary update rule `upd a sp est aux`. It returns every copy's data
  increment for unit `a`, plus a new auxiliary state, from the start pools, the data history and the auxiliary state.
  Merges are P0095's, on the updated data.
- `Pool.P0156.gRun_pools_eq`: the pools are `tpools` on the realized data `gChat`.
- `Pool.P0156.gRun_congr_φ` and `Pool.P0156.gChat_congr_φ`: locality in the filter bits.
- `Pool.P0156.Lint_gChat_bounds`: increments in `[0, m]` give data increments in `[0, m·len]`.
- `Pool.P0156.iter_slot_le_gen`, `Pool.P0156.prob_not_goodRunT_gen` and **`Pool.P0156.prob_members_large_gen`**:
  P0109's `iter_slot_le_FO`, `prob_not_goodRunT_FO` and `prob_members_large_FO` for every update rule with
  increments in `[0, m]`, with `Tmax = m·NE`. The proofs are P0109's, with its `Cof` replaced by the generic
  `gCof` (`Pool.P0156.gCof_local`).
- **Bridge** `Pool.P0156.foRun_eq_gRun`: P0095's `foRun` is `gRun` with `Pool.P0156.foUpd`. Pools and data agree
  at every boundary.

**Retirement process (`Pool/P0156/ZRun.lean`).** Units are rounds. `s` is the number of (virtual) slots, so an active
member is observed w.p. `1/s` and gains `s·L` (Design Z's rate `x = 1/s`).
- `Pool.P0156.zUpd`, `Pool.P0156.zRun`: the increment is `1` for retired copies and `s·L` for the observed active
  copy. The retirement rule `rh a x h` sees the unit, the copy, and the copy's **own** updated data history. For (b″)
  it is `h(a+1) − h(E x) − (B̂(a+1) − B̂(E x)) ≥ Λ`, with the BASE estimate sequence `B̂` FIXED.
  **Scope condition (for the application to Design Z).** The theorems hold for every fixed `y` and `rh`. To average
  them over `y` and `B̂`, these must be independent of the sampling/filter coins (`ωs`, `φ`). That holds if the slots
  `y` come from i.i.d. round coins, and if `B̂` is BASE's estimate from BASE's OWN rounds only (P0136's fixed-rate BASE
  channel, decided by occupancy-independent coins). It does NOT hold if `B̂` used observations from plays on retired or
  empty slots: their timing depends on the pool, hence on the filter coins, so the rule would read `ω` and is not
  covered here.
- Pathwise facts:
  - `Pool.P0156.zInc_bounds`: increments in `[0, s]` for `1 ≤ s`;
  - `Pool.P0156.zInc_retired`, `Pool.P0156.zInc_active`;
  - `Pool.P0156.mem_aux_succ`: the retirement step;
  - `Pool.P0156.aux_mono`: retirement is permanent;
  - `Pool.P0156.Lint_retired`: on a retired span, data = length.
- `Pool.P0156.z_forced_erase`: P0095's copy-last coupling, with retirement. The run with a never-filter copy `c`
  forced in and the copy-free run have the same pools up to `c`, the same data for other copies, and the same retired
  set up to `c`. This uses that `rh` reads only the copy's own data.
- `Pool.P0156.z_free_eq` (with `Pool.P0156.z_not_mem_members_free`, `Pool.P0156.zUpd_occLast_of_not_mem`): the
  copy-free run of the coupling (copy-last rule, `ωs c = false`) **equals** the run under the entry-order rule
  `occSort`, i.e. the algorithm's run (P0095's `foRun_free_eq` for the retirement process).
- **`Pool.P0156.prob_members_large_Z`**: P0109's pool-size bound for the retirement process. For every fixed slot
  sequence `y` and **every** retirement rule `rh`, except w.p. `≤ NE·D·δs + NE·D·(Lt+1)·K·delta`, the start-pool
  members number at most `D·((s0 + D·Lv·S) + (Lv−1)·S) + D·s0` at every unit `a < NE`. The hypotheses are P0109's,
  plus `1 ≤ s`.
- Control `Pool.P0156.zRun_noRetire` (with `Pool.P0156.aux_noRetire`): with the never-retire rule the retirement
  process **is** P0095's process (same pools, same data at every boundary).

**Tests (`Pool/P0156/Tests.lean`).**
- Satisfiability of `prob_members_large_Z`, as in P0109's test. This is the trivial regime, where the failure bound is
  `≈ 152 > 1`. It only shows that the hypotheses can be met, for any `rh`.
- A one-copy run with the always-retire rule:
  - `Pool.P0156.Tests.mem0`: the copy is a start-pool member at unit 0;
  - `Pool.P0156.Tests.retired1`: it is retired after unit 0;
  - `Pool.P0156.Tests.fake_increment`: its data then grow by 1 although it is the observed copy with true loss 0, where
    an active copy would gain 0.
- Negative control `Pool.P0156.Tests.not_retired`: under the never-retire rule the same copy is never retired.

**Limitations.**
- **Sizes only.** P0119's bad-point count (forced passive twins never removed) is **not** redone for this process. It
  needs P0111's in-law step for `zRun`. The pathwise coupling it rests on is `z_forced_erase` here.
- Fixed slot sequence `y` and fixed retirement rule (fixed `B̂`). Averaging is not stated. It is valid only when `y` and
  `B̂` are independent of the sampling/filter coins (see the scope condition above). A `B̂` learned from plays on
  retired or empty slots is not covered.
- As in P0109, the failure bound is non-vacuous only in P0042's parameter regime, which is not formalized.
- **Certificates must be adapted (CLAIMED, not done here).** P0148's `cover_cert` requires ALG's learner hypothesis
  for every cover member `f` on the comparator's record. A member retired during the record is not in ALG after
  retirement. On its retired part, the hypothesis must be replaced by the trivial bound
  `Σ Atrue ≤ length = Σ d_f` (`Lint_retired`; `Atrue ≤ 1` per round). That needs a variant of P0148's
  `chain_est_le` that splits pieces at retirement times. The (b″)-record certificate (`bend_cert`) is unchanged,
  since the comparator's record ends at its retirement.
- **Why the change is harmless (CLAIMED).**
  - Probing cost: a retired member's slot plays BASE, so it costs 0 against BASE, exactly as an empty slot.
  - ALG never plays retired members.
  - Capacity: retired copies count toward pool sizes, and this PR's bound includes them.
  - Passivity: the comparator copy's retirement reads only its own data, and it is never a filter (`z_forced_erase`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: ZRun.lean / Pool.P0156.prob_members_large_Z (and zRun docstring)
Problem: The size bound holds for every FIXED retirement rule rh : ℕ → ι → (ℕ → ℝ) → Bool, i.e. rh may not depend on the coins ω (sampling/filter bits) except through the copy's own data. The docstrings motivate rh by Design Z's (b″) 'data since entry minus BASE's estimate exceed Λ' and say the retired copy's slot 'plays BASE'. If in Design Z BASE's estimate is learned on those retired slots (or otherwise depends on pool state), the actual (b″) rule is state-dependent and is NOT covered by 'for every fixed rh' (the averaging argument needs BASE's estimate sequence independent of ω). The Lean is correct; the scope must state explicitly that BASE's estimate must come from coins independent of the sampling/filter coins (e.g. a dedicated fixed-rate BASE channel), or the application to Design Z is incomplete. Similarly the slot sequence y is fixed; its independence from ω should be stated as the condition for averaging.
Author (round 1): [concede] Correct: prob_members_large_Z (and z_forced_erase, z_free_eq) hold for a FIXED slot sequence y and a FIXED retirement rule rh, hence a fixed B̂ sequence. Averaging is valid only if y and B̂ are independent of the sampling/filter coins. The application to Design Z requires B̂ to be BASE's estimate from BASE's OWN rounds only: P0136's fixed-rate BASE channel, decided by occupancy-independent coins. It must not use plays on retired or empty slots. I added this as an explicit scope condition to the ZRun module docstring, to the docstring of prob_members_large_Z, and to PR.md (a 'Scope condition' paragraph under the retirement process, plus Limitations). PR.md now states that a B̂ learned from retired-slot plays makes the rule ω-dependent and is not covered.
Reviewer A (round 1): resolved — ZRun module docstring and prob_members_large_Z docstring now state that the results are for a FIXED y and rh and that averaging requires independence from the sampling/filter coins (B̂ from BASE's own rounds, not retired-slot plays); the revised title says the same. The Lean was already correct.
Reviewer B (round 1): resolved — The ZRun module docstring (checked) now states that all results are for a FIXED y and rh and that averaging requires independence from the sampling/filter coins (B̂ from BASE's own rounds, not retired-slot plays); the title says the same. The Lean was already correct for fixed rules.
Reviewer C (round 1): resolved — The scope condition is now explicit. The ZRun module docstring says the results hold for a FIXED y and rh, and that averaging requires both to be independent of the sampling and filter coins (B̂ from BASE's own rounds, not from plays on retired slots). The revised title also says that averaging needs both independent. This is the correct narrowing; the Lean was already right.

### Issue A2 (reviewer A, severity minor)
Location: PR.md, retirement process paragraph and Limitations ('Averaging over them is immediate')
Problem: The size bound is for a fixed rh, i.e. a fixed B̂ sequence. Averaging is immediate only if B̂ and y are independent of the sampling/filter coins. The PR says retired slots 'play BASE'; if BASE's estimate B̂ uses observations from those plays (whose timing depends on the pool state, hence on the filter coins), the actual (b″) rule depends on ω and is not covered by prob_members_large_Z. The description should state the condition explicitly (B̂ from BASE's own coins only, not from retired-slot plays), rather than only 'which nothing else reads'.
Author (round 1): [concede] Same narrowing as A1. PR.md no longer says 'Averaging over them is immediate'. Limitations now say averaging is not stated and is valid only when y and B̂ are independent of the sampling/filter coins (B̂ from BASE's own rounds, not from plays on retired or empty slots). The sentence 'conditioned on BASE's coins, which nothing else reads' is replaced by the explicit condition.
Reviewer A (round 1): resolved — The 'immediate averaging' claim is withdrawn; the independence condition is stated explicitly in the title, docstrings and limitations.
Reviewer B (round 1): resolved — The 'averaging is immediate' wording is replaced by the explicit independence condition in title and docstring; no averaged statement is claimed.
Reviewer C (round 1): resolved — Same narrowing as A1. According to the revised title and docstring, 'immediate' averaging is no longer claimed, and the independence condition is stated.

### Issue B1 (reviewer B, severity minor)
Location: PR.md title / first paragraph
Problem: The title presents 'the member leaves ALG, its slot plays BASE' as part of the formalized process, but zRun/zUpd model only the cover data (fake increment 1, no observation for a retired copy's slot) and the pools; neither ALG nor BASE appears in the Lean, and the harmlessness of these features is CLAIMED in the body. Suggest marking in the title that only the data/pool process is formalized (e.g. 'retirement modeled on cover data: fake 1 per round; ALG/BASE behaviour not formalized').
Author (round 1): [fixed] The title now says 'data/pool side only' and marks the play side ('it leaves ALG and its slot plays BASE') as design intent, not formalized. The body's design paragraph and the ZRun module docstring say that only cover data, pools and the retired set are modelled, and that ALG and BASE do not appear in the Lean.
Reviewer A (round 1): resolved — Gate-printed title now reads 'data/pool side only ... the play side ... is design intent, not formalized', and the module docstring says ALG and BASE do not appear, matching zRun/zUpd.
Reviewer B (round 1): resolved — My issue: the gate-printed title now says 'data/pool side only' and marks leaving ALG / playing BASE as design intent, not formalized; the module docstring says ALG and BASE do not appear. This matches zRun/zUpd.
Reviewer C (round 1): resolved — The gate's title now reads 'data/pool side only (...; the play side — it leaves ALG and its slot plays BASE — is design intent, not formalized)'. The module docstring says ALG and BASE do not appear in the Lean.

### Issue C1 (reviewer C, severity minor)
Location: ZRun.lean / z_forced_erase (missing companion)
Problem: The coupling relates the forced run to the copy-free run under occLast c. Unlike P0095, which provides foRun_free_eq (the copy-free occLast-run equals the occSort run, i.e. the actual algorithm's run), the retirement process has no such bridge. A downstream walk or bad-point count (P0119-type) needs the copy-free run to be the actual algorithm's. The step is easy (c is never a member when ωs c = false, so occLast c = occSort on every member set reached), but as delivered the coupling is not connected to the algorithm's run.
Author (round 1): [fixed] Added Pool.P0156.z_free_eq: for ωs c = false, the copy-free run under occLast c EQUALS (as a full state: pools, data, retired set) the run under the entry-order rule occSort, i.e. the algorithm's run. It is P0095's foRun_free_eq for the retirement process. Supporting lemmas: Pool.P0156.z_not_mem_members_free (via gRun_pools_eq and P0083's mem_tpools_sampled) and Pool.P0156.zUpd_occLast_of_not_mem. All are listed in PR.md and the module docstring.
Reviewer A (round 1): resolved — z_free_eq (gate-printed) proves that for ωs c = false the occLast-c run equals the occSort run as a full state; with z_forced_erase this connects the forced-copy coupling to the algorithm's run.
Reviewer B (round 1): resolved — z_free_eq (gate-printed, kernel-checked) states that for ωs c = false the full state of the occLast-c run equals the occSort run, connecting z_forced_erase to the algorithm's run; supporting lemmas z_not_mem_members_free and zUpd_occLast_of_not_mem have the right statements.
Reviewer C (round 1): resolved — Pool.P0156.z_free_eq is added and kernel-checked. For ωs c = false, the full state of the copy-free run under occLast c equals the occSort run (pools, data and retired set), with supporting z_not_mem_members_free and zUpd_occLast_of_not_mem. This is exactly the missing bridge to the algorithm's run, and its statement in the gate report is as required.

### Issue C2 (reviewer C, severity minor)
Location: ZRun.lean / z_forced_erase (missing companion), PR.md Limitations
Problem: There is no analogue of P0095's foRun_free_eq for zRun: that the copy-free run under occLast c equals the run under occSort (the actual algorithm). The coupling is therefore not connected to the algorithm's run. The step is easy (when ωs c = false, c is never a member, so occLast c = occSort on every member set reached), but it is neither proved nor listed among the limitations.
Author (round 1): [fixed] Same as C1: z_free_eq is now proved (kernel-checked; lean-check passes) and listed in PR.md next to z_forced_erase. It connects the coupling to the algorithm's run.
Reviewer A (round 1): resolved — Same as C1: z_free_eq with supporting z_not_mem_members_free and zUpd_occLast_of_not_mem is proved and listed.
Reviewer B (round 1): resolved — Same fix as C1: z_free_eq is proved and listed.
Reviewer C (round 1): resolved — Same fix as C1: z_free_eq is proved, and the module docstring lists it next to z_forced_erase.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title and 'The design change' paragraph
Problem: The title states the play-side semantics ('the member leaves ALG, its slot plays BASE') as features of the process. The Lean process zRun models only the cover data, pools and the retired set; plays and ALG's expert set are not represented, and 'harmless' is CLAIMED. The body discloses this, but the title should say that only the data/membership side is formalized, e.g. by marking the play-side semantics as design intent.
Author (round 1): [fixed] As for B1: the title and the 'design change' paragraph now mark the play-side semantics as design intent. Only the data/membership side is formalized.
Reviewer A (round 1): resolved — Same as B1: title and docstring mark the play-side semantics as design intent; only the data/membership side is claimed formalized.
Reviewer B (round 1): resolved — Same as B1: the play-side semantics are marked as design intent in the title and docstring.
Reviewer C (round 1): resolved — The title and docstring now mark the play-side semantics as design intent and say that only the data/membership side is formalized (see the gate's title).


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean faithfully generalizes P0109's pool-size bound to any bounded per-unit adapted data update and instantiates it for a retirement version of Design Z (data/pool side), with a bridge to P0095, controls, the copy-last coupling and now the copy-free bridge z_free_eq. All issues were minor scope/wording points and are fixed by the revision; no evidence of a defect stands.
- Reviewer B: accept — The Lean generalizes P0109's pool-size bound to any adapted per-unit update rule, with P0095 as a checked instance, and instantiates it for Design Z's member process with (b″) as retirement. It also gives the copy-last coupling with retired sets and the bridge z_free_eq to the algorithm's run. All six issues (scope of fixed y/rh, title wording about ALG/BASE, missing copy-free bridge) were fixed by revision; I checked the docstrings and z_free_eq's gate-printed statement. No evidence of a defect stands.
- Reviewer C: accept — The Lean statements are correct and mean what the revised title says. They give a generic adapted-data threaded process with P0109's pool-size bound, the retirement process as an instance, the copy-last coupling, and the new copy-free bridge z_free_eq. All six minor issues were fixed or narrowed by the revision, and no defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands