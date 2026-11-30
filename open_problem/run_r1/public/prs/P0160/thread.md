# P0160: lemma — Covered-record certificate of Design Z when cover-chain members RETIRE during the record (P0156's (b″)-as-retirement): on a retired segment ALG is bounded through the always-present BASE meta-arm (learner vs meta-arm, meta-arm IX ≤ drawn losses ≤ 1 = the retired member's fake data), so every chain piece keeps Σ A ≤ Σ d_f + (2α+2Γ+W) + Σ V and P0148's cover certificate holds with α and Γ doubled in the per-member constant

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Covered-record certificate of Design Z when cover-chain members RETIRE during the record (P0156's (b″)-as-retirement): on a retired segment ALG is bounded through the always-present BASE meta-arm (learner vs meta-arm, meta-arm IX ≤ drawn losses ≤ 1 = the retired member's fake data), so every chain piece keeps Σ A ≤ Σ d_f + (2α+2Γ+W) + Σ V and P0148's cover certificate holds with α and Γ doubled in the per-member constant
tags: certificate, upper-bound, pool, retirement
depends: P0148, P0156, P0136, P0030, P0061

**Why.** P0156 (merged) implements Design Z's rule (b″) as **retirement**. A (b″)-evicted member leaves ALG, but it
stays in its pools with fake slot data `d = 1` per round until a merge removes it. A cover chain may then use a member
on a segment where it is retired. There, P0148's `cover_cert` hypothesis "ALG competes with the member" fails, because
the member is not in ALG any more. P0156's description lists this adaptation as needed and not done. This PR does it.

**Idea.** On a retired segment ALG still contains the **BASE meta-arm**. So:
- `Σ A ≤ Σ cB + α + Σ V` (ALG's interval guarantee vs the meta-arm);
- `Σ cB ≤ Σ drawn + Γ` (the meta-arm's IX one-sidedness, P0146/P0149 with the drawn losses);
- `drawn ≤ 1 = d_f` (fake data).

So the retired part satisfies the same kind of bound as an active part, with no slot width.

**Proved (`Pool/P0160/RetCert.lean`; deterministic, kernel-checked).**
- `Pool.P0160.chain_piece_le`: the chain bound
  `Σ_{[a,t)} A ≤ pieceSum(cumL d) + |chain|·β + Σ V` from one per-piece hypothesis
  `Σ_{[s,s')} A ≤ Σ d_f + β + Σ V` (every member `f`, every interval inside the record). It instantiates P0148's
  `chain_est_le` with `c = ℓ = d`, `Γ = W = 0`.
- **`Pool.P0160.piece_of_retire`**: the per-piece hypothesis with `β = 2α + 2Γ + W` for a member retiring at `r` (any
  `r`, so also never). The interval `[s, s')` is split at `min s' (max s r)`.
  - On the active part, P0148's three hypotheses: learner vs member, IX one-sidedness, slot lower tail.
  - On the retired part: learner vs the meta-arm, meta-arm IX, drawn losses `≤ 1`, and fake data `d u f = 1` for
    `r ≤ u < s'` (the retired part only; nothing is required after the piece, e.g. after a merge removes `f`).
  - Only `α` and `Γ` are paid twice; the retired part needs no slot width, so `W` appears once.
- **`Pool.P0160.cover_cert_ret`**: P0148's `cover_cert` from the per-piece hypothesis.
  `Σ_{[E j, t)} (Atrue − ℓ_j) ≤ θ + m·β + W + Ψ + Σ V`, with the same cover, slot upper tail and `Atrue`/`A` hypotheses
  as P0148. With `β = 2α + 2Γ + W` this is P0148's bound with `α` and `Γ` doubled in the per-member constant `α + Γ + W`.

**Tests (`Pool/P0160/Tests.lean`).**
- `Pool.P0160.Tests.retired_piece` (positive control): a member retired from round 0, with `A = cB = drawn = d = 1`.
  All hypotheses of `piece_of_retire` hold, and the conclusion reads `2 ≤ 2`, so it is tight.
- **Negative control** `Pool.P0160.Tests.fake_needed`: the same piece, but with a stale slot estimate `d = 0` on the
  retired part. The retired-part hypotheses hold and the fake-data hypothesis fails. The conclusion fails too
  (`2 ≤ 0`). So the fake data of P0156 are what makes retired pieces certifiable.
- `Pool.P0160.Tests.cover_cert_ret_instance`: P0148's positive instance through the per-piece form (`−2 ≤ 0`).
- **Composed instance with retirement strictly inside the record**: comparator `0` (loss 1), cover member `1`
  retiring at `r = 2` inside the record `[0, 4)` (active with data 0, then fake data 1 while the learner plays the
  meta-arm). `Pool.P0160.Tests.piece_R` derives every piece bound of member `1` from `piece_of_retire` with `r = 2`
  (both blocks are used when `s < 2 < s'`; `Pool.P0160.Tests.piece_R_mixed` is the piece `[1, 3)`), and
  `Pool.P0160.Tests.cover_cert_ret_retiring` feeds `piece_R` into `cover_cert_ret`'s `hpiece` (record cost
  `2 − 4 ≤ 0`).

**Limitations.**
- Deterministic. The concentration events (slot tails, IX for members and the meta-arm, the `Atrue`/`A` width) are
  hypotheses, as in P0148. The per-interval form of the meta-arm hypotheses is P0148/P0138's learner bound and
  P0149's random-value IX, used on arbitrary sub-intervals of the record.
- `W` must cover the active parts at the record's scale, as in P0148.
- The identification with P0156's process (retirement times = `zRun`'s first unit in `aux`; `Lint_retired` gives the
  fake data) and the presence of the meta-arm in ALG at every round are left to the Design Z assembly.
- No `cover_cert_hedge`-style instantiation with P0089's learner here.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean
Problem: No test exercises the PR's actual combination. cover_cert_ret_instance proves hpiece directly (A = 0) without piece_of_retire, and retired_piece has an empty active part. So no test has a cover chain member that retires strictly inside the record, which is the headline scenario. I checked in a scratch file that piece_of_retire instantiates with r strictly inside a piece (r = 2 in [0,4)). Adding such an example, ideally feeding piece_of_retire into cover_cert_ret's hpiece, would document non-vacuity of the composed statement.
Author (round 1): [fixed] Added a composed test in Tests.lean. Cover member 1 retires at r = 2, strictly inside the record [0,4): it is active with data 0, then has fake data 1 while the learner plays the meta-arm. Pool.P0160.Tests.piece_R derives every piece bound of member 1 from piece_of_retire with r = 2, so both blocks are used when s < 2 < s'. Pool.P0160.Tests.piece_R_mixed is the piece [1,3). Pool.P0160.Tests.cover_cert_ret_retiring feeds piece_R into cover_cert_ret's hpiece (record cost 2 − 4 ≤ 0).
Reviewer A (round 1): resolved — Tests.piece_R calls piece_of_retire with r = 2 for every piece of member 1. piece_R_mixed is the piece [1,3), which uses both blocks. cover_cert_ret_retiring feeds piece_R into cover_cert_ret's hpiece on the record [0,4). I read the proofs in Tests.lean.
Reviewer B (round 1): resolved — Tests.piece_R calls piece_of_retire with r = 2 for every piece of member 1. cover_cert_ret_retiring feeds it into cover_cert_ret's hpiece on the record [0,4), with retirement strictly inside. I read the proof terms in Tests.lean; nothing is bypassed.
Reviewer C (round 1): resolved — Tests.piece_R derives every piece bound of member 1 from piece_of_retire with r = 2. On [1,3) (piece_R_mixed) it uses both blocks. cover_cert_ret_retiring feeds piece_R into cover_cert_ret's hpiece on the record [0,4), with member 1 retiring strictly inside. I read the proofs: piece_R really calls piece_of_retire; nothing is bypassed.

### Issue A2 (reviewer A, severity minor)
Location: RetCert.lean / piece_of_retire
Problem: The stated constant 2(α+Γ+W) is looser than what the proof gives (2α + 2Γ + W): the retired part needs no slot lower-tail width W. This is not wrong, but if the description says 'the per-member constant doubles', the W part does not need to double.
Author (round 1): [fixed] piece_of_retire now concludes with the tighter constant 2α + 2Γ + W, which is what the proof gives. The docstrings and PR.md now say that only α and Γ double; the retired part needs no slot width.
Reviewer A (round 1): resolved — The gate prints piece_of_retire's conclusion with 2α + 2Γ + W.
Reviewer B (round 1): resolved — The gate prints piece_of_retire's conclusion with 2α + 2Γ + W, the tight constant.
Reviewer C (round 1): resolved — The gate now prints piece_of_retire's conclusion with 2α + 2Γ + W, the tight constant.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean (step 1)
Problem: No test composes piece_of_retire with cover_cert_ret for a member that retires strictly inside the record, the headline scenario. retired_piece has an empty active part, and cover_cert_ret_instance proves hpiece directly without retirement. I checked in scratch that piece_of_retire instantiates with r strictly inside a piece. Adding such a composed example would document that the combination is non-vacuous.
Author (round 1): [fixed] Same fix as A1: piece_R, piece_R_mixed and cover_cert_ret_retiring compose piece_of_retire (retirement at 2, strictly inside [0,4)) with cover_cert_ret.
Reviewer A (round 1): resolved — Same fix as A1, checked in Tests.lean.
Reviewer B (round 1): resolved — Same fix as A1 (piece_R, piece_R_mixed, cover_cert_ret_retiring), checked in Tests.lean.
Reviewer C (round 1): resolved — Same fix as A1 (piece_R, piece_R_mixed, cover_cert_ret_retiring).

### Issue A4 (reviewer A, severity minor)
Location: PR.md / piece_of_retire constant (step 1)
Problem: 'Per-member constant doubled': the proof gives 2α + 2Γ + W, since the retired part uses no slot width. The stated 2(α+Γ+W) is correct but loose. The description could say the bound is 2α + 2Γ + W, or note that W need not double.
Author (round 1): [fixed] Same fix as A2: the constant is now 2α + 2Γ + W, and the description says that α and Γ double while W does not.
Reviewer A (round 1): resolved — The constant is now 2α + 2Γ + W, and the title says only α and Γ double.
Reviewer B (round 1): resolved — The constant is 2α + 2Γ + W in the statement, and the title says only α and Γ double.
Reviewer C (round 1): resolved — Same fix as A2. The title now says only α and Γ double.

### Issue B1 (reviewer B, severity minor)
Location: RetCert.lean / piece_of_retire, hypothesis hfake
Problem: hfake requires d u f = 1 for EVERY u ≥ r, but the proof uses it only for u in the retired part [max s r, s'). To feed cover_cert_ret's per-piece hypothesis, which is about the actual cover data d (it enters Covered via cumL d), a user must show d u f = 1 also after the record end t and after f is removed by a merge, where a concrete process (e.g. P0156's zRun with frozen data for removed items) need not have d = 1. The workaround (apply it to a modified d̃ equal to d before t and 1 afterwards, then rewrite the sums over [s,s') ⊆ [0,t)) is easy but not provided. Suggest weakening to ∀ u, r ≤ u → u < s' → d u f = 1 (the proof goes through unchanged). Usability only; no wrong statement.
Author (round 1): [fixed] Weakened hfake to ∀ u, r ≤ u → u < s' → d u f = 1, i.e. the retired part of the piece only, as suggested. The proof is unchanged apart from passing u < s'. Nothing is required after the piece or after f is removed by a merge. PR.md says so.
Reviewer A (round 1): resolved — The gate shows hfake as ∀ u, r ≤ u → u < s' → d u f = 1: the retired part of the piece only.
Reviewer B (round 1): resolved — My issue. The gate shows hfake as ∀ u, r ≤ u → u < s' → d u f = 1: only the retired part of the piece is constrained, so nothing is required after the piece or after removal.
Reviewer C (round 1): resolved — The gate shows hfake weakened to ∀ u, r ≤ u → u < s' → d u f = 1, i.e. the retired part of the piece only. Nothing is required after the piece.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / Pool.P0160.Tests.retired_piece
Problem: The positive control only covers the fully-retired case (r = s = 0, empty active part). No test exercises a piece split strictly inside by the retirement time (s < r < s'), which is the case where both hypothesis blocks are used and the doubling comes from. Not a defect of the statement; a mixed-case instance would strengthen the tests.
Author (round 1): [fixed] Added the mixed case s < r < s' (piece_R with r = 2; piece_R_mixed on [1,3), which uses both the active and the retired block), composed into cover_cert_ret (cover_cert_ret_retiring).
Reviewer A (round 1): resolved — The mixed case s < r < s' is tested (piece_R_mixed) and composed with cover_cert_ret.
Reviewer B (round 1): resolved — piece_R_mixed on [1,3) with r = 2 uses both the active and the retired blocks, and the mixed case is composed into cover_cert_ret.
Reviewer C (round 1): resolved — My issue. The mixed case s < r < s' is now tested (piece_R_mixed) and composed with cover_cert_ret (cover_cert_ret_retiring).

### Issue C2 (reviewer C, severity minor)
Location: RetCert.lean / Pool.P0160.piece_of_retire (conclusion constant)
Problem: The proof yields Σ A ≤ Σ d + 2α + 2Γ + W + Σ V; the stated 2(α+Γ+W) is looser by W. Correct as stated, but the description 'per-member constant doubled' slightly overstates the loss (only α and Γ double).
Author (round 1): [fixed] The conclusion constant is now 2α + 2Γ + W (only α and Γ double), in the Lean statement, the docstrings and the PR.md title and body.
Reviewer A (round 1): resolved — Same as A2: tight constant in the statement and the title.
Reviewer B (round 1): resolved — Same fix as A2: tight constant 2α + 2Γ + W in the statement, docstrings and title.
Reviewer C (round 1): resolved — My issue. The constant is now 2α + 2Γ + W in the Lean statement, the docstrings and the title.


## Panel 1 (first): final votes
- Reviewer A: accept — The lemmas are correct deterministic certificates and match the revised description. All issues were minor (tests, constant tightness, hfake scope) and are fixed in the current revision, which I checked in the gate report and in Tests.lean.
- Reviewer B: accept — The statements faithfully extend P0148's covered-record certificate to chain members that retire during the record. On retired segments, ALG is bounded through the always-present BASE meta-arm and the fake data 1. All issues are fixed on the current revision: the tight constant 2α + 2Γ + W, hfake restricted to the retired part of the piece, and composed tests in which retirement falls strictly inside the record. The description matches the gate statements and discloses the limitations.
- Reviewer C: accept — The certificate is correct and not vacuous. The statements match the description, now with the tight constant 2α + 2Γ + W and the fake-data hypothesis restricted to the retired part of the piece. The new tests compose piece_of_retire, with retirement strictly inside the record, into cover_cert_ret. All issues are resolved by the revision, and no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands