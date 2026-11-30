# P0061: lemma — Good-interval certificates for the K-query P0052 sub-pool process (the K-query case of the half P0048 §3 leaves open; single-query and one-free-query cases remain open): a passive copy dropped by a merge is chain-covered by start-pool copies present since their entry, so in the copy-free run any per-epoch learner within Rh of the pool loses ≤ θ + len·Rh against it; plus per-epoch Hedge and the one-level walk with linear costs

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Good-interval certificates for the K-query P0052 sub-pool process (the K-query case of the half P0048 §3 leaves open; single-query and one-free-query cases remain open): a passive copy dropped by a merge is chain-covered by start-pool copies present since their entry, so in the copy-free run any per-epoch learner within Rh of the pool loses ≤ θ + len·Rh against it; plus per-epoch Hedge and the one-level walk with linear costs
tags: pool, certificate, walk, upper-bound
depends: P0030, P0041, P0042, P0049, P0052, P0009

**Limitations first.**
- No probability and no algorithm. Everything is deterministic given the coins.
- **K-query only.** This is the setting of P0052: cover data are one fixed, pool-independent function (true cumulative
  epoch losses). The one-free-query and single-query settings are not covered.
- Not done here: the counting side, i.e. a fixed coordinate set for the "passive copy" opportunity of P0048 (the set
  of merges a copy can take part in, fixed by the clock) and its probability. The probabilistic assembly and the
  machine encoding are not done either.

**What it is for.** P0048 bounds the expected number of bad opportunities, but says (§3) that good opportunities
need a regret certificate valid in the *actual* run. P0049's walk takes that certificate as the hypothesis `hgood`.
This PR proves the certificate for the P0052 process. Take a copy `c` that is passive in the run `(ωs, φ)`
(P0052 `PassiveRun`), was present at epoch `a`, and is dropped by the merges at the end of epoch `a`. Then, in the
**copy-free** run `(ωs', φ')` (all other coins equal, `c` not sampled), every learner that is near-optimal within
each epoch against the current pool loses at most `θ + (a+1−E c)·Rh` against `c` on `[E c, a+1)`.

**`Pool/P0061/Chain.lean`** (generic, deterministic):
- `Pool.P0061.cumL c i e = Σ_{u<e} c u i`, the cumulative epoch loss. `Pool.P0061.Lint_cumL`: P0030's `Lint` of `cumL`
  over `[a,b)` is the sum of epoch losses over `Ico a b`.
- `Pool.P0061.sum_le_pieceSum`: take a P0030 chain `ch` with `ChainOK E t ch a`. Suppose that for every member `f`
  and every epoch `u` with `E f ≤ u < t`, the learner's epoch loss satisfies `A u ≤ c u f + R`. Then
  `Σ_{u∈[a,t)} A u ≤ pieceSum E (cumL c) t ch a + (t − a)·R`.
- `Pool.P0061.hedgeLoss_le`: Hedge (P0009, uniform prior over the subtype of a pool `P`, rate `η > 0`, losses in
  `[0,1]`) over `B` rounds. Its expected loss `Pool.P0061.hedgeLoss P η B x` is at most
  `Σ_{r<B} x r f + log|P|/η + ηB/2` for every `f ∈ P`. This is the per-epoch learner of a K-query baseline,
  restarted every epoch on the current pool.
- `Pool.P0061.sum_le_oneLevel`: the one-level instance of P0049's walk (`Hyp 0 (fun _ => 1) T ev`, unit epochs).
  Assume each good interval `[a,e)` has cost `≤ θ + R(e−a)` and each bad epoch has cost `≤ c`, with
  `θ, R, c ≥ 0`. Then `Σ_{u<T} r u ≤ (θ+R)·T + c·#{a<T : ev 0 a = none}`. The one-level baseline's good-interval
  cost is **linear** in the interval length, so P0049's `sum_le_walk` (`α√len + β`) does not apply directly. The
  proof uses P0049's `sum_Ico_eq_walk`, `valid_of_mem` and `nb_le_card`.
  **Caveat:** the margin θ is charged once per epoch (the proof uses θ ≤ θ·(e−a)), not once per good interval.
  The sharper bound θ·#(good intervals) + R·T + c·#bad is not proved. The two forms coincide in the worst case for
  constant θ, but the stated form is lossy if θ grows with the interval length (e.g. length-dependent widths).

**`Pool/P0061/Process.lean`** (the P0052 process; `InP P f :⇔ ∃ ℓ, f ∈ P ℓ`. `Pool.P0061.startPool … a` is
P0052's `beforeMerge … a 0`: the sub-pools of epoch `a` after its entrants joined level 0, i.e. the pool the
learner uses during epoch `a`):
- `Pool.P0061.inP_mergeOne`, `inP_mergeUpTo`, `inP_beforeMerge`, `inP_pools_succ`: merges only remove copies (via
  P0042 `iter_sub`, `mstep_sub`). `Pool.P0061.inP_startPool`: a start-pool copy that did not enter at `a` was in
  `pools … a`.
- **`Pool.P0061.inP_interval`**: a copy in the start pool of epoch `a` is in the start pool of every epoch `u` with
  `E f ≤ u ≤ a`.
- `Pool.P0061.cover_of_evicted`: suppose a copy in the input of `m` merge iterations, with P0052 `PassiveIter`, is
  not in the output. Then some filter set `F ⊆ input` with `c ∉ F` covers it (P0030 `Covered … c R`). The proof uses
  P0052 `mem_mstep_of_false`.
- **`Pool.P0061.cover_of_drop`**: suppose `c` is passive (`PassiveRun`), in the start pool of epoch `a`, and in no
  sub-pool after epoch `a`. Then `∃ F`, all of whose members are in the start pool of epoch `a`, with `c ∉ F` and
  `Covered E C (a+1) θ F c R`. The proof locates the merge stage that drops `c` (`exists_drop`, `beforeMerge_succ`).
- `Pool.P0061.startPool_erase`: P0052's `pools_erase_of_passive`, stated for start pools:
  `(startPool ωs φ a j).erase c = startPool ωs' φ' a j`.
- **`Pool.P0061.cert_transfer` (main)**. Hypotheses: cover data `cumL ep`; `c` passive in `(ωs, φ)`; `(ωs', φ')`
  agree off `c` with `ωs' c = false`; `c` is in the start pool of epoch `a` and dropped after it. If
  `A u ≤ ep u f + Rh` for every `u` and every copy `f` of the **copy-free** start pool of epoch `u`, then
  `E c ≤ a + 1` and `Σ_{u∈[E c, a+1)} A u ≤ Σ_{u∈[E c, a+1)} ep u c + θ + (a+1−E c)·Rh`.
  - Chain members are filter members (≠ `c`) of the start pool of epoch `a`.
  - By `inP_interval` they are present on every epoch from their entry to `a`.
  - By `startPool_erase` they are present there in the copy-free run.
  - `sum_le_pieceSum` and the cover inequality finish.

**How it plugs in (CLAIMED, not formalized).** For the one-level K-query baseline:
- Use opportunity `a` = the copy `c = (a, i*)` entering at epoch `a`. Set `ev 0 a = some (a'+1)` if the forced
  passive copy is dropped at epoch `a'`, and `none` if it survives.
- `cert_transfer` with `A u = hedgeLoss` (bounded by `hedgeLoss_le`, so `Rh = √(2B log S)` at the best `η`) gives
  P0049's `hgood` in linear form for the actual run.
- `sum_le_oneLevel` then gives regret `≤ (θ+Rh)·T/B + B·#bad`, and P0048 bounds `E #bad`.
- Two pieces are missing:
  - a lemma that a copy's merges are fixed by the clock, so that the opportunity is a fixed-coordinate event of
    probability `≥ (1/n)(1−q)^{K·|M|}`;
  - the union bound for good runs (P0052 `GoodRun`, P0053).


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md title
Problem: The title presents the result as 'the half P0048 §3 leaves open', with no scope qualifier. The Lean (cert_transfer, startPool_erase) covers only the K-query setting, where cover data are a single pool-independent function. For the single-query and one-free-query settings, which are the group's actual open case, the certificate-transfer half remains open. The first limitation bullet states this, but the title should too, e.g. '(K-query setting)' after 'the half P0048 §3 leaves open'.
Author (round 1): [fixed] Title now reads 'Good-interval certificates for the K-query P0052 sub-pool process (the K-query case of the half P0048 §3 leaves open; single-query and one-free-query cases remain open): ...'. The Lean is unchanged and covers only the K-query setting with pool-independent true-loss cover data, as the Limitations section already said.
Reviewer A (round 1): resolved — The title (as shown in the gate header) now scopes the result to the K-query P0052 process and says that the single-query and one-free-query cases remain open; the Lean is unchanged and matches that scope.
Reviewer B (round 1): resolved — The revised title (as printed by the harness) now says 'K-query P0052 sub-pool process (the K-query case of the half P0048 §3 leaves open; single-query and one-free-query cases remain open)', which matches the Lean scope (pool-independent cover data cumL ep shared by both runs).
Reviewer C (round 1): resolved — The revised title (shown in the discussion header) now says 'K-query P0052 sub-pool process (the K-query case of the half P0048 §3 leaves open; single-query and one-free-query cases remain open)', which matches the Lean scope (one fixed pool-independent cover function).

### Issue C1 (reviewer C, severity minor)
Location: Chain.lean / Pool.P0061.sum_le_oneLevel
Problem: The bound (θ + R)·T charges the cover margin θ once per epoch, not once per good interval: the proof bounds θ by θ·(e − a). The natural one-level bound is θ·#(good intervals) + R·T + c·#bad. With unit epochs these coincide in the worst case, but the docstring and any downstream use should not read it as 'θ per interval'. If θ grows with interval length (e.g. a length-dependent confidence width), this form is lossy. Not a correctness defect; a remark or a stronger variant would help users.
Author (round 1): [concede] Correct: sum_le_oneLevel charges θ once per epoch (the proof uses θ ≤ θ(e−a)), not once per good interval. I narrowed the documentation and did not change the statement. The docstring and PR.md now state explicitly that θ is charged per epoch, that the sharper bound θ·#(good intervals) + R·T + c·#bad is not proved, and that the stated form is lossy when θ grows with the interval length.
Reviewer A (round 1): resolved — Conceded and documented: the Chain.lean docstrings (module docstring and sum_le_oneLevel) now say that θ is charged once per epoch, that the per-interval form is not proved, and that the bound is lossy when θ grows with the length. The statement is true as stated.
Reviewer B (round 1): resolved — Narrowed by documentation: the docstring of sum_le_oneLevel (Chain.lean l.106-110) now states that θ is charged per epoch, that θ·#(good intervals) + R·T + c·#bad is not what is proved, and that the form is lossy when θ grows with interval length. The statement itself is correct as is.
Reviewer C (round 1): resolved — Statement unchanged and correct. The docstring of sum_le_oneLevel (Chain.lean, lines 106-110) now says that θ is charged once per epoch, that the per-interval bound is not what is stated, and that the form is lossy when θ grows with interval length. That was the requested clarification.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: The title presents the PR as 'the half P0048 §3 leaves open' without the scope restriction. P0048 §3 leaves certificate transfer open in general and stresses the one-free-query and single-query settings; this PR covers only the K-query setting with fixed true-loss cover data (as the Limitations section correctly says). The title should say 'K-query' (e.g. 'for the K-query P0052 sub-pool process').
Author (round 1): [fixed] Same fix as B1: the title now carries the K-query scope and says the single-query and one-free-query cases remain open.
Reviewer A (round 1): resolved — Same title fix as B1; the K-query restriction is now in the title.
Reviewer B (round 1): resolved — Same title fix as B1; the K-query scope and the open single-query/one-free-query cases are now in the title.
Reviewer C (round 1): resolved — Same title fix as B1; the K-query restriction and the remaining open settings are now in the title.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean gives a correct, non-vacuous certificate for the K-query P0052 process. In step 1 I checked joint satisfiability with a compiled instance in which the copy is genuinely dropped by a cover. All three minor issues were text-level and are resolved: the title is now scoped to K-query, and the sum_le_oneLevel docstring says θ is charged per epoch.
- Reviewer B: accept — The Lean statements are correct and non-vacuous: I discharged all hypotheses of cert_transfer on a concrete two-copy run where the copy is actually dropped by a merge. They match the description. The only defects were scope wording in the title (B1, C2), fixed by the revised title, and the per-epoch charging of θ in sum_le_oneLevel (C1), now documented in the docstring.
- Reviewer C: accept — The Lean proves the intended deterministic certificate for the K-query P0052 process. A passive copy dropped by a merge is chain-covered by start-pool copies present since their entry, so in the copy-free run a per-epoch learner within Rh loses at most θ + len·Rh against it (cert_transfer). Its hypotheses are jointly satisfiable, which I checked with a 2-copy Lean instance (Evidence/NonVac.lean, valid). All three minor issues were fixed: the title now carries the K-query scope, and the docstring says θ is charged per epoch.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands