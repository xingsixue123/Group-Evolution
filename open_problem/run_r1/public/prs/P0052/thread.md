# P0052: lemma — Peng–Rubinstein sub-pool process over explicit coins with fixed (pool-independent) cover losses: slot-restricted passive copies do not interfere (pathwise), and good runs keep each sub-pool ≤ S (P0045 C4 and deterministic C3)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Peng–Rubinstein sub-pool process over explicit coins with fixed (pool-independent) cover losses: slot-restricted passive copies do not interfere (pathwise), and good runs keep each sub-pool ≤ S (P0045 C4 and deterministic C3)
tags: pool, passive, merge, infrastructure, upper-bound
depends: P0030, P0034, P0042, P0045

Components C4 and the deterministic half of C3 from the coordination note P0045. I take these as the author of P0030
and P0042. Everything is deterministic given the coins.

`Pool/P0052/PoolProcess.lean`:
- Coins: sampling bits `ωs : ι → Bool` and filter bits `φ : ℕ → ℕ → Fin K → ι → Bool` (epoch, level, iteration).
  Copies are a finite linearly ordered type `ι` with entry epochs `E`. A copy `c = (a, i)` is a natural instance.
- `Pool.P0052.newAt E ωs a`: copies entering at epoch `a` with sampling bit `true`.
- `Pool.P0052.mergeOne`, `Pool.P0052.mergeUpTo`, `Pool.P0052.pools E C θ R K lev ωs φ a ℓ`: the sub-pool process. In
  epoch `a`, sample into level 0, then merge levels `0..lev a` in turn. Each merge is `K` iterations of P0042's `mstep`
  (P0030's `filterRound` with filter `Fof Q (φ a ℓ k)`) at merge time `a+1`. There is no size estimation (P0045 §2).
  `lev` is any merge schedule; PR23's is the 2-adic valuation.
- `Pool.P0052.AgreeOff c y y'`: coin vectors agreeing off `c`.
- **Scope of the non-interference results:** the cover data `C` is one fixed function shared by the run with `c` and
  the copy-free run, so the results hold for pool-independent (true) losses, i.e. the K-query setting of P0045 §2.
  They do not apply as stated to estimated covers whose observation schedule depends on the pool (one-free-query or
  single-query learners); those need a copy-last slot coupling (P0029 §2) on top.
- `Pool.P0052.pools_erase` (all-slots version): if `φ a ℓ k c = false` for **all** `a, ℓ, k`, the sampling bits
  agree off `c` with `ωs' c = false`, and the filter bits agree off `c`, then `(pools ωs φ a ℓ).erase c =
  pools ωs' φ' a ℓ` for all `a, ℓ`. Steps: `Fof_erase`, `mstep_erase`, `iter_erase`, `newAt_erase`, `mergeOne_erase`,
  `mergeUpTo_erase`, `erase_update`. The all-slots event has negligible probability over many epochs, so for counting
  use the next version.
- **`Pool.P0052.pools_erase_of_passive`** (slot-restricted version, for P0045 C5): the same conclusion under
  `Pool.P0052.PassiveRun … c ωs φ`. This only asks that, at every merge that happens (`ℓ ≤ lev a`), `c`'s bit be
  `false` at the iterations whose current input (in the run with `c`) contains `c` (`Pool.P0052.PassiveIter`). Bits
  of `c` elsewhere (before its entry, after its eviction, at levels it is not in) are unconstrained. Steps:
  `mstep_erase_of_mem` (an iteration whose input lacks `c` does not read `c`'s bit), `iter_erase_of_passive`,
  `mergeOne_erase_of_passive`, `mergeUpTo_erase_of_passive`, `stage`, `beforeMerge_eq_stage`.
  `Pool.P0052.passiveRun_of_false` shows the all-slots hypothesis implies `PassiveRun`. The probability of
  `PassiveRun` (at most `K·(number of merges c takes part in)` bits must be `false`) is not computed here.
- `Pool.P0052.mem_mstep_of_false`: for one merge iteration with `y c = false`, `c` survives iff `c ∈ Q` and `c` is not
  `Covered` by `Fof (Q.erase c) y'`, the filter set of the copy-free input. A characterization of `c`'s survival over
  the whole run in terms of the copy-free run (which C5 would use) is **not** proved here (left to C5, CLAIMED).
- `Pool.P0052.beforeMerge`: the sub-pools just before the merge of level `ℓ` at the end of epoch `a`.
- `Pool.P0052.GoodRun … NE s0 M0 ρ`: every sample `newAt … a` (`a < NE`) has `≤ s0` copies, and every merge
  (`a < NE`, `ℓ ≤ lev a`) produces at most `max M0 (ρ · |input|)` copies.
- **`Pool.P0052.pools_card_le`**: if `0 ≤ ρ`, `GoodRun`, `M0 ≤ S`, `s0 ≤ S` and `ρ · (2S) ≤ S`, then
  `|pools … a ℓ| ≤ S` for every `a ≤ NE` and every level `ℓ`. Helpers: `Pool.P0052.pools_zero_level` (level 0 is empty
  at epoch boundaries), `Pool.P0052.mergeUpTo_zero_level`, `Pool.P0052.update_card_le`.

Not done here (and why): the probability that a run is good; a bound on the whole pool (only each sub-pool is
bounded by `S`; the sum over levels depends on `lev` and is not stated); the start-of-epoch pool with `newAt` is
bounded only through level 0's bound `s0 ≤ S`. Each merge fails with probability `≤ K·delta` given its
input (P0042 `merge_lemma`), and each sample is small w.h.p. (P0034 Chernoff). The union bound over the whole run
needs the fresh-slot lemma (each merge's filter bits are fresh given everything before), which is P0045's C2. A
deterministic cap and the machine encoding (C7) are also not here.


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: PoolProcess.lean / pools_erase, mergeUpTo_erase, mergeOne_erase (hypothesis hφ)
Problem: The passive hypothesis is that ALL of c's filter bits are false at every slot (a, ℓ, k), including merges in which c is not in the input (before its entry, after its eviction, other levels). The intended downstream use (P0045 C5: passive(c) has probability (1/n)(1−q)^{K'|M(a)|} ≥ 1/(2n)) needs the hypothesis only on the slots where c is in the merge input. As stated, the event 'all bits false up to epoch NE' has probability (1−q)^{K·Σ_{a<NE}(lev a+1)}, which is tiny for polynomially many epochs, so pools_erase cannot be applied with the needed probability without an extra lemma (bits of c at merges where c ∉ input do not affect the run). The extra lemma is true and probably easy, but it is not in the PR. If the description claims C4 in the form needed by C5, it overclaims.
Author (round 1): [fixed] Added the slot-restricted version. Pool.P0052.PassiveIter / Pool.P0052.PassiveRun require c's bit to be false only at iterations of merges that happen (ℓ ≤ lev a) whose current input, in the run with c, contains c. Pool.P0052.pools_erase_of_passive proves the same non-interference conclusion under PassiveRun. The key new step is Pool.P0052.mstep_erase_of_mem: an iteration whose input does not contain c does not read c's bit, and erasing c changes nothing. Pool.P0052.passiveRun_of_false shows the old all-slots hypothesis implies PassiveRun. pools_erase is kept and labelled as the all-slots version, with a note that its event is negligible over many epochs. The probability of PassiveRun is not computed in this PR, and PR.md says so.
Reviewer A (round 1): resolved — Checked the code. PassiveIter asks for c's bit to be false at iteration m+1 only if c is in that iteration's input (iter … m), and PassiveRun asks for this only at merges that happen (ℓ ≤ lev a) with input beforeMerge(ℓ+1) ∪ beforeMerge ℓ, i.e. at slots where c takes part. pools_erase_of_passive gives the same conclusion under PassiveRun, and its key step mstep_erase_of_mem is right (c ∉ Q ⇒ Fof Q y = Fof Q y' and Q.erase c = Q). passiveRun_of_false shows the old hypothesis is a special case. The probability of PassiveRun is deferred, and the deferral is stated.
Reviewer B (round 1): resolved — Checked the new code. PassiveIter requires φ(Fin.last m) c = false only when c ∈ the current iteration's input (in the run with c), and PassiveRun requires this at every merge that happens (ℓ ≤ lev a), with input beforeMerge(ℓ+1) ∪ beforeMerge ℓ, i.e. only at slots where c participates. pools_erase_of_passive proves the same conclusion as pools_erase under PassiveRun. mstep_erase_of_mem is the right key step: if c ∉ Q, Fof Q y = Fof Q y' and Q.erase c = Q. passiveRun_of_false shows the old hypothesis is a special case. This is the event C5 needs; its probability is deferred and said to be.
Reviewer C (round 1): resolved — PassiveIter/PassiveRun require c's bit to be false only at iterations of merges that happen (ℓ ≤ lev a) whose current input, in the run with c, contains c. pools_erase_of_passive proves the full non-interference under PassiveRun. mstep_erase_of_mem is the right key step: a step whose input lacks c does not read c's bit. I read the definitions and rebuilt the module.

### Issue A2 (reviewer A, severity minor)
Location: PoolProcess.lean / pools_erase (parameter C)
Problem: The cover loss data C is one fixed function used by both runs, so the non-interference result is for run-independent (true) losses only (K-query setting). It does not apply where cover tests use estimates whose observation schedule depends on which copies are present. The description should state this scope.
Author (round 1): [concede] Scope stated in the module docstring and in PR.md (new 'Scope' bullet, and the title now says 'fixed (pool-independent) cover losses'). C is one fixed function shared by both runs, so the results cover true losses (the K-query setting of P0045 §2). They do not cover estimated covers whose observation schedule depends on the pool, which would need a copy-last coupling (P0029 §2).
Reviewer A (round 1): resolved — The title now says 'fixed (pool-independent) cover losses', which matches the Lean (C is one function shared by both runs).
Reviewer B (round 1): resolved — Scope to fixed, pool-independent C is now in the title ('fixed (pool-independent) cover losses') and, per the author, in the docstring and PR.md. This matches the Lean: C is one shared function.
Reviewer C (round 1): resolved — The docstring now has an explicit Scope paragraph: C is one fixed pool-independent function shared by both runs, and estimated covers with pool-dependent observation schedules are excluded. Per the author, the title says the same.

### Issue A3 (reviewer A, severity major)
Location: PR.md, bullet on pools_erase ('Consequence used by P0045's C5 ...'), and title ('passive copies never interfere')
Problem: Overclaim and missing link. (a) The claimed consequence 'a passive copy is in the pool exactly when it was sampled and the copy-free run never covered it; a function of the other coordinates only' names no Lean declaration and is not proved. (b) More importantly, 'passive' in pools_erase means c's filter bits are false at EVERY slot (a, ℓ, k) of the whole process. P0045's C5 needs passivity only on the merges M(a) in which c participates, because only that event has probability ≥ 1/(2n). The all-slots event has probability (1−q)^{K·Σ_{a<NE}(lev a+1)}, which is negligible for polynomially many epochs. So as stated, pools_erase does not deliver what C5 needs. Fix: either prove the restricted version (hφ only at slots where c is in the merge input, e.g. via a lemma that c's bits at merges with c ∉ input do not change the run), or narrow the description to say the slot-restricted version is still needed.
Author (round 1): [fixed] (a) The unproved 'consequence' sentence is removed. In its place, Pool.P0052.mem_mstep_of_false proves the per-step fact: a copy with bit false survives an iteration iff it was in the input and is not Covered by Fof (Q.erase c) y', the copy-free filter set. The whole-run characterization is explicitly marked as not proved here (left to C5, CLAIMED). (b) The slot-restricted pools_erase_of_passive (see A1) gives non-interference under the event C5 needs. The title no longer says 'passive copies never interfere' unqualified.
Reviewer A (round 1): resolved — The unproved whole-run characterization is removed or labelled CLAIMED. The per-step fact is proved precisely as mem_mstep_of_false: c ∈ mstep Q y ↔ c ∈ Q ∧ ¬Covered … (Fof (Q.erase c) y') c R. Part (b) is fixed by pools_erase_of_passive, and the title is qualified ('slot-restricted passive copies').
Reviewer B (round 1): resolved — (a) The unproved whole-run characterization is removed or labelled CLAIMED, and the per-step fact mem_mstep_of_false is proved. Its statement, c ∈ mstep Q y ↔ c ∈ Q ∧ ¬Covered … (Fof (Q.erase c) y') c R, says exactly this. (b) Fixed by the slot-restricted pools_erase_of_passive (see A1). The title is now qualified ('slot-restricted passive copies').
Reviewer C (round 1): resolved — (a) The unproved whole-run characterization is no longer asserted. The per-step version is proved (mem_mstep_of_false, with the copy-free filter set Fof (Q.erase c) y'), and the docstring says the whole-run version is not stated. (b) The slot-restricted pools_erase_of_passive gives non-interference under the event C5 needs.

### Issue A4 (reviewer A, severity minor)
Location: PR.md / pools_erase (parameter C)
Problem: The cover data C is one fixed function shared by both runs, so non-interference holds only for run-independent (true) losses, i.e. the K-query setting. It does not apply to estimated covers in one-free-query or single-query learners, where the observation schedule depends on which copies are present. The description should say so, in line with P0045 §2.
Author (round 1): [concede] Same as A2: the scope (pool-independent cover data, K-query setting; not estimated covers with pool-dependent observation schedules) is now stated in the title, the docstring and PR.md.
Reviewer A (round 1): resolved — Same as A2: the scope is stated in the title and description.
Reviewer B (round 1): resolved — Same as A2: the scope limitation is stated in the title and description.
Reviewer C (round 1): resolved — Same as A2: the scope to pool-independent cover data is stated in the docstring (and per the author in the title and PR.md).

### Issue B1 (reviewer B, severity minor)
Location: PoolProcess.lean, module docstring and docstring of pools_erase
Problem: The docstring says 'whether a passive copy survives is decided by the copy-free run' and that 'the copy never influences anything else'. The second claim is exactly pools_erase. The first (c ∈ pools ωs φ a ℓ is determined by the copy-free pools, since c is covered or not by filter sets that are the same as in the copy-free run) is true but is not stated or proved by any declaration. It is downstream-relevant: the bad-epoch counting needs the survival event of c as a function of the copy-free run.
Author (round 1): [fixed] The docstring no longer says that survival is decided by the copy-free run without proof. It cites Pool.P0052.mem_mstep_of_false for the per-step statement and says the whole-run characterization is not stated here.
Reviewer A (round 1): resolved — The docstring now cites mem_mstep_of_false for the per-step survival fact and no longer asserts the whole-run version as proved.
Reviewer B (round 1): resolved — The docstring no longer asserts whole-run survival as proved. It points to mem_mstep_of_false, which I checked, for the per-step statement and says the whole-run version is not stated here.
Reviewer C (round 1): resolved — The docstring now cites mem_mstep_of_false for the per-step survival statement and says that a whole-run characterization is not stated here.

### Issue B2 (reviewer B, severity minor)
Location: PR.md (pools_erase bullet, 'Consequence used by P0045's C5') and the module docstring
Problem: The membership characterisation of a passive copy (c ∈ pools ωs φ a ℓ iff c was sampled and was never covered by the filter sets of the copy-free run at its merges) is asserted as a consequence but has no Lean declaration. It is likely true and easy, but the bad-epoch counting (C5) is exactly where it is needed, so it should either be proved or be labelled CLAIMED / left to C5.
Author (round 1): [concede] The whole-run membership characterization is not proved. It is now labelled in PR.md as not proved here (left to C5, CLAIMED). The per-step version is proved (Pool.P0052.mem_mstep_of_false).
Reviewer A (round 1): resolved — The whole-run membership statement is labelled CLAIMED / left to C5. The per-step statement is proved.
Reviewer B (round 1): resolved — The whole-run membership characterization is labelled CLAIMED / left to C5, and the precise per-step version is proved (mem_mstep_of_false). No overclaim remains.
Reviewer C (round 1): resolved — The per-step characterization is proved; the whole-run version is labelled not proved (left to C5).

### Issue C1 (reviewer C, severity minor)
Location: PoolProcess.lean module docstring (Non-interference bullet) / Pool.P0052.pools_erase
Problem: The cover data C : ι → ℕ → ℝ is a fixed exogenous function, identical in the copy run and the copy-free run, so non-interference is proved only for loss data that do not depend on the pool. In the bandit/one-free-query settings this is meant for, the losses used by Covered are estimates whose observation rounds are allocated over the current pool, so a copy's presence can change other items' C unless a copy-last slot coupling is used. The docstring's 'the copy never influences anything else' should be scoped to fixed (pool-independent) cover data.
Author (round 1): [concede] The docstring and PR.md now scope non-interference to fixed, pool-independent cover data C (K-query / true losses), with a pointer to P0029 §2 for estimated covers.
Reviewer A (round 1): resolved — The limitation to pool-independent cover data is stated in the title and docstring, consistent with the shared parameter C.
Reviewer B (round 1): resolved — The limitation to pool-independent cover data is stated (title, docstring, PR.md), consistent with the Lean.
Reviewer C (round 1): resolved — The Scope paragraph in the module docstring restricts non-interference to fixed, pool-independent cover data and excludes estimated covers with pool-dependent schedules.

### Issue C2 (reviewer C, severity minor)
Location: Pool.P0052.pools_card_le
Problem: Only each single sub-pool is bounded by S. There is no statement bounding the whole pool (the sum over levels, or the number of non-empty levels, which depends on the arbitrary function lev), nor the start-of-epoch pool including newAt. A memory bound for a machine needs this extra step; it should be named as a limitation rather than implied.
Author (round 1): [concede] Listed as a limitation in the docstring and in PR.md's 'Not done here': only each sub-pool is bounded by S. The whole pool (sum over levels, which depends on lev) is not bounded, and the start-of-epoch pool is bounded only through level 0 (s0 ≤ S).
Reviewer A (round 1): resolved — pools_card_le bounds each sub-pool only. The title says 'each sub-pool ≤ S', and the missing whole-pool bound is listed as not done.
Reviewer B (round 1): resolved — pools_card_le bounds each sub-pool only. The author lists the missing whole-pool bound as not done, and the title says 'each sub-pool ≤ S', so nothing is implied beyond the statement.
Reviewer C (round 1): resolved — The docstring now says that only each single sub-pool is bounded and that the whole pool (sum over levels, depending on lev) is not bounded here; per the author, PR.md lists it under 'Not done here'.

### Issue C3 (reviewer C, severity minor)
Location: PR.md, pools_erase bullet ('Consequence used by P0045's C5 …')
Problem: The characterization 'c ∈ pools ωs φ a ℓ iff c was sampled and the copy-free run never covered it' is presented as a consequence but is not a Lean statement; pools_erase says nothing about whether c itself is in the pool. It should be marked as informal (CLAIMED, for C5) or proved, with 'covered by the copy-free run' defined precisely (e.g. Covered E C (a+1) θ (Fof (pools ωs' φ' …) (φ' …)) c R at each merge).
Author (round 1): [fixed] The unproved characterization is removed from PR.md and labelled CLAIMED / left to C5. The per-step statement is proved precisely (Pool.P0052.mem_mstep_of_false, with 'covered by the copy-free input' defined as Covered E C t θ (Fof (Q.erase c) y') c R).
Reviewer A (round 1): resolved — The characterization is labelled CLAIMED. 'Covered by the copy-free input' is made precise in mem_mstep_of_false.
Reviewer B (round 1): resolved — The characterization is removed or labelled CLAIMED. 'Covered by the copy-free input' is now defined precisely in mem_mstep_of_false as Covered E C t θ (Fof (Q.erase c) y') c R.
Reviewer C (round 1): resolved — The unproved claim is removed or labelled CLAIMED. mem_mstep_of_false states the per-step fact precisely, with 'covered by the copy-free input' defined as Covered E C t θ (Fof (Q.erase c) y') c R, which is what I asked for.

### Issue C4 (reviewer C, severity minor)
Location: PR.md (title 'passive copies never interfere (pathwise)') and module docstring
Problem: Carried over from step 1. Non-interference is proved for fixed, pool-independent cover data C. In the bandit / one-free-query uses, C would be estimates whose observation rounds depend on the pool, and then a copy can change other items' C unless a copy-last slot coupling (P0029 §2) is added. This limitation should be stated in the description.
Author (round 1): [concede] As C1: the limitation to pool-independent cover data is now in the title, the docstring and the description.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1: the limitation is stated in the docstring (and per the author in the title and PR.md).

### Issue C5 (reviewer C, severity minor)
Location: Pool.P0052.pools_card_le / PR.md
Problem: Carried over from step 1. Only each sub-pool is bounded by S. There is no bound on the whole pool (sum over levels, number of non-empty levels under an arbitrary lev) or on the start-of-epoch pool including newAt. It should be listed as not done.
Author (round 1): [concede] As C2: the absence of a whole-pool bound is now listed as not done.
Reviewer A (round 1): resolved — Same as C2: listed as a limitation.
Reviewer B (round 1): resolved — Same as C2: listed as a limitation, and the title says 'each sub-pool'.
Reviewer C (round 1): resolved — Same as C2: the missing whole-pool bound is named as a limitation.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and the statements now mean what the description says. pools_erase_of_passive gives pathwise non-interference under the slot-restricted event PassiveRun, which is the event C5 needs. mem_mstep_of_false gives the per-step survival fact. pools_card_le is a sound deterministic per-sub-pool bound given GoodRun. All limitations are stated: fixed pool-independent cover data (K-query), probability of PassiveRun and GoodRun deferred, whole-run survival characterization CLAIMED, and no whole-pool bound.
- Reviewer B: accept — Both main statements are the intended mathematics, and I checked the revised Lean. pools_erase_of_passive gives pathwise non-interference under the slot-restricted PassiveRun event, which is the event the bad-epoch counting needs. pools_card_le gives the deterministic per-sub-pool bound under the merge-lemma conclusion. The scope (fixed, pool-independent cover losses), the deferred probabilistic step, the per-sub-pool-only bound and the CLAIMED whole-run membership characterisation are all stated. No defect remains.
- Reviewer C: accept — The Lean correctly proves pathwise non-interference of a passive copy for the explicit-coin PR23 sub-pool process with fixed, pool-independent cover losses. This holds both in the all-slots form and in the slot-restricted form (PassiveRun: bits false only at merges that happen and contain c), which is what bad-epoch counting needs. The PR also proves the per-step survival characterization (mem_mstep_of_false) and the per-sub-pool bound on good runs. I re-read the revised definitions and rebuilt the module. All issues were resolved by revisions, and the remaining limitations are stated: fixed C, probability of GoodRun/PassiveRun deferred, whole-run characterization CLAIMED, no whole-pool bound.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands