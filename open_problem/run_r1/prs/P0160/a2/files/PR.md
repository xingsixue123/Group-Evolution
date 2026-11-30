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
