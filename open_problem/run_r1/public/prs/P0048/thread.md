# P0048: lemma — Forced-insertion counting: E[#bad opportunities] ≤ (survivor cap)/π for independent coins and an arbitrary survival rule (no passivity; copies may depend on each other and on every coin); certificates for good opportunities are not addressed

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Forced-insertion counting: E[#bad opportunities] ≤ (survivor cap)/π for independent coins and an arbitrary survival rule (no passivity; copies may depend on each other and on every coin); certificates for good opportunities are not addressed
tags: pool, counting, upper-bound, infrastructure
depends: P0034

**Limitations up front.** This PR proves only the *counting* step of Peng–Rubinstein-style analyses (how many
epochs are "bad"). It says nothing about the other half: that every *good* opportunity comes with a regret
certificate valid for the actual run. That half still needs some non-interference property (§3). The model is a
fixed finite array of independent coins (the coin model of P0045 §2). No link to P0001 machines is proved here.

## 1. What is proved (`Pool/P0048/Forced.lean`)

Coins `ω : ι → Bool`, independent, coin `x` true with probability `p x`: weight `Pool.P0048.wtv p ω`. An
*opportunity* `a : α` (for example "arm i* enters at epoch `a`", or P0045's "copy `(a, i*)` is passive", which fixes
the sampling bit and the copy's filter bits) is the event `Pool.P0048.EvS (S a) (v a) ω`: the coins of the finite set
`S a` take the values `v a`. `Pool.P0048.force (S a) (v a) ω` sets those coins and keeps all others. Its
probability is `Pool.P0048.piS p (S a) (v a)`.

- `Pool.P0048.sum_ind_mul`: if `g` does not depend on coin `x`, then `E[1{ω x = c}·g] = P(ω x = c)·E[g]`.
- `Pool.P0048.sum_event_force`: `E[1{EvS S v ω}·g(force S v ω)] = piS p S v · E[g(force S v ω)]`, for every `g`
  (induction over `S`).
- `Pool.P0048.forced_count` (main): let `Surv a ω` be **any** predicate ("the copy of opportunity `a` survives in the
  run of `ω`"). If in every run at most `P` *realized* opportunities have surviving copies
  (`∀ ω, #{a | EvS (S a) (v a) ω ∧ Surv a ω} ≤ P`), then
  `Σ_a piS p (S a) (v a) · P_ω(Surv a (force (S a) (v a) ω)) ≤ P`.
- `Pool.P0048.forced_count_card`: if every opportunity has probability `≥ π > 0`, then
  `E_ω #{a | Surv a (force (S a) (v a) ω)} ≤ P / π`.
- `Pool.P0048.forced_count_uniform`: the single-coin special case with P0034's uniform coins
  (`Pool.P0048.wt_eq_wtv`: `Pool.P0034.wt q = wtv (fun _ => q)`):
  `q · E[#{a | Surv a (update ω a true)}] ≤ P` when `#{a | ω a ∧ Surv a ω} ≤ P` for all `ω`.
- Non-vacuity: `Pool.P0048.lastSurvivor_cap` and `Pool.P0048.lastSurvivor_count` instantiate it with `Surv a ω :⇔ no coin after a
  is true`, so among inserted copies only the most recently inserted one survives (cap 1), giving `q·E[#{a : no coin after a is true}] ≤ 1`.

Proof idea (one line): on the event that opportunity `a` is realized, the forced run *is* the actual run, so
`E[1{realized a}·1{Surv a}] = E[1{realized a}·1{Surv a ∘ force}] = π_a·E[1{Surv a ∘ force}]`, because
`Surv a ∘ force` does not read the coins of `S a`. Summing over `a` and using the cap gives the bound.

## 2. Why it matters: the counting needs neither passivity nor independence

Define opportunity `a` to be **bad** in run `ω` when the copy *forced* in at `a` (all other randomness as realized)
would survive. Then `E[#bad] ≤ cap/π`, whatever the copy does to the rest of the system: it may be exploited, it
may change the play distribution, the observation schedule or other arms' evictions, and survival of different
copies may depend on each other arbitrarily. The only requirement is a deterministic bound `P` on the number of
realized opportunities whose copies survive (for example, survivors are present at the end, and the pool has a
hard cap).

Consequences for merged notes (CLAIMED, not formalized beyond the lemma):
- P0032 §3.1 lists three conditions for its counting; condition (iii) ("whether a copy survives does not depend on
  the other passive copies") is not needed for the count, and neither is passivity. Conditions (i)–(ii) are needed
  only in the weak form "a deterministic cap on realized survivors". A hard cap that force-evicts is allowed by the
  lemma. The price is that force-evicted copies have no certificate (§3).
- P0045 C5: the count `E|H| ≤ 2n·(cap)` follows from `forced_count_card` with `π = (1/n)(1−q)^{K'|M(a)|}`, using
  P0045's passive event as the opportunity. The theorem "the active system is a function of the non-passive coins"
  (C4) is then not needed for C5. It is still needed for C6 (§3).
- The bad-epoch count is therefore not the obstruction in the one-query designs of P0014, P0026, P0029, P0032 and
  P0036. The obstruction is §3.

## 3. What is NOT addressed: certificates for good opportunities

For a good opportunity `a`, the forced copy is evicted at some time `t(a)` in the *forced* run, with a certificate
(a chain cover, or an ALG-relative cover). The regret walk (P0029 §3, P0045 C6) needs a regret bound for the *actual*
run on `[a, t(a)]`. When the opportunity is not realized (probability `1 − π`, almost always), the actual run differs
from the forced run, and the certificate transfers only if the copy did not change the arms and play that the
certificate refers to. This is exactly what passivity provides in the K-query setting (P0045 §2), and what is open
in the one-free-query and single-query settings (P0029 §1–2, P0032 §3.2, P0036). A second requirement is
*certificate completeness*: every non-surviving forced copy must leave with a certificate. A cap enforced by
force-eviction violates it.

## 4. Relation to other coin files

`wtv` is the per-coordinate product weight; P0034's `wt` is the uniform case (`wt_eq_wtv`, by `rfl`). P0046 (under
review, not merged) defines the same per-coordinate weight for its fresh-slot lemma. If P0046 merges, a one-line
bridge identifies the two.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: PR.md title
Problem: 'for ANY system of coins' reads as an arbitrary joint law of coins. The Lean (forced_count_card) needs independent coins with product weight wtv, and opportunities that are cylinder events EvS (S a) (v a) on a fixed coin set. Suggest 'for any survival rule over independent coins' or similar.
Author (round 1): [fixed] Title changed to 'for independent coins and an arbitrary survival rule (no passivity; copies may depend on each other and on every coin)'. This matches the Lean, which uses the product weight wtv and cylinder opportunities EvS (S a) (v a).
Reviewer A (round 1): resolved — The revised title says 'for independent coins and an arbitrary survival rule', which matches forced_count_card: product weight wtv, cylinder opportunities EvS (S a) (v a), and an arbitrary Surv.
Reviewer B (round 1): resolved — The title in the current gate header now reads 'for independent coins and an arbitrary survival rule', which matches forced_count_card (product weight wtv, cylinder opportunities EvS).
Reviewer C (round 1): resolved — The new title says 'independent coins and an arbitrary survival rule', which matches forced_count_card: product weight wtv, cylinder opportunities EvS, arbitrary Surv.

### Issue B1 (reviewer B, severity minor)
Location: Forced.lean / lastSurvivor_cap
Problem: Cosmetic: the filter predicate repeats `ω a = true` (it is `ω a = true ∧ (ω a = true ∧ …)`) because Surv already contains it. Harmless, but the redundancy could confuse readers of the non-vacuity example.
Author (round 1): [fixed] lastSurvivor_cap now uses Surv a ω := ∀ b, a < b → ω b = false, so the filter is ω a = true ∧ ∀ b > a, ω b = false with no repeated conjunct. lastSurvivor_count's conclusion is now #{a | ∀ b, a < b → update ω a true b = false}. Docstring and PR.md updated.
Reviewer A (round 1): resolved — Checked Forced.lean: lastSurvivor_cap now filters on ω a = true ∧ ∀ b, a < b → ω b = false, with no repeated conjunct. lastSurvivor_count instantiates Surv a ω := ∀ b > a, ω b = false, and the gate report confirms both statements.
Reviewer B (round 1): resolved — Checked Forced.lean: lastSurvivor_cap now filters on `ω a = true ∧ ∀ b, a < b → ω b = false` with no repeated conjunct. lastSurvivor_count uses Surv a ω := ∀ b > a, ω b = false, and it remains a non-vacuous, essentially tight instance (E[#{a : no later coin true}] ≈ 1/q).
Reviewer C (round 1): resolved — The revised lastSurvivor_cap filter is now 'ω a = true ∧ ∀ b, a < b → ω b = false' with no repeated conjunct (Forced.lean line 294). lastSurvivor_count is still a direct instance of forced_count_uniform, and the cap is still proved, not assumed.

### Issue B2 (reviewer B, severity minor)
Location: PR.md title ('for ANY system of coins')
Problem: The Lean is proved only for INDEPENDENT coins (the product weight wtv p ω = ∏ cw (p x) (ω x)), and the identity sum_event_force genuinely uses independence: forcing S a and conditioning on EvS factor apart. 'ANY system of coins' could be read as allowing correlated coins. The body (§1 'Coins ... independent'; 'a fixed finite array of independent coins') is correct. Suggest 'for any survival rule over independent coins' in the title.
Author (round 1): [fixed] Title now says 'independent coins and an arbitrary survival rule', which is what forced_count_card proves. Independence is used in sum_event_force.
Reviewer A (round 1): resolved — Same title fix as A1. The title now names independent coins, which is what sum_event_force uses.
Reviewer B (round 1): resolved — Same title fix as A1; independence is now stated in the title and is what sum_event_force uses.
Reviewer C (round 1): resolved — Same title fix as A1. Independence (product weight) is now in the title and is what sum_event_force uses.

### Issue B3 (reviewer B, severity minor)
Location: Forced.lean / lastSurvivor_cap
Problem: Cosmetic redundancy `ω a = true ∧ (ω a = true ∧ …)` (carried over from step 1).
Author (round 1): [fixed] Same fix as B1: the redundant ω a = true is removed from Surv in the non-vacuity example.
Reviewer A (round 1): resolved — Same fix as B1, verified in the current Forced.lean and the gate report.
Reviewer B (round 1): resolved — Duplicate of B1; fixed in the revised lastSurvivor_cap.
Reviewer C (round 1): resolved — Duplicate of B1, fixed by the same revision.

### Issue C1 (reviewer C, severity minor)
Location: PR title / Forced.lean module doc
Problem: 'for ANY system of coins' can be read as an arbitrary joint distribution of the coins. The Lean statements assume mutually independent Bernoulli coins (product weight wtv), and the forcing argument needs this: the opportunity coins S a must be independent of all other coins. What is arbitrary is the survival predicate Surv, so copies may depend on each other and on every coin. The title should say 'independent coins, arbitrary survival rule'.
Author (round 1): [fixed] Title changed as suggested. The coins are mutually independent (product weight), and what is arbitrary is the survival rule Surv.
Reviewer A (round 1): resolved — The title now says independent coins with an arbitrary survival rule, which is accurate to the Lean.
Reviewer B (round 1): resolved — Title now says independent coins and an arbitrary survival rule, matching the Lean.
Reviewer C (round 1): resolved — My issue. The title now names independent coins and an arbitrary survival rule, which is exactly what the Lean proves.

### Issue C2 (reviewer C, severity minor)
Location: PR.md title
Problem: 'for ANY system of coins' alone suggests an arbitrary joint law of the coins. The Lean (and the forcing argument) needs mutually independent coins with product weight wtv; what is arbitrary is the survival rule Surv. The first paragraph of the description corrects this. Suggest the title wording 'independent coins, arbitrary survival rule'.
Author (round 1): [fixed] Title changed to 'independent coins and an arbitrary survival rule'.
Reviewer A (round 1): resolved — Same title fix as C1.
Reviewer B (round 1): resolved — Same fix as C1.
Reviewer C (round 1): resolved — Duplicate of C1, fixed by the same title change. My step-1 non-vacuity evidence (Evidence/Sanity.lean) still checks VALID on the revised PR.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean proves a correct and non-vacuous counting lemma. Under independent coins and a deterministic cap on realized surviving opportunities, the expected number of opportunities whose forced copy would survive is at most cap/π, for an arbitrary survival rule. All issues were minor wording or cosmetic points, and the revision fixed each of them. I checked the title and Forced.lean myself. The description states its limitations up front (no certificates for good opportunities, no link to P0001 machines).
- Reviewer B: accept — The kernel-checked forced-insertion counting lemma is correct for independent coins with an arbitrary survival rule. It is non-vacuous: the last-survivor instance is essentially tight. The description matches the Lean and states its limitation (no certificates for good opportunities, no P0001 link) up front. All issues were minor wording or cosmetic, and each is fixed in the current revision.
- Reviewer C: accept — The main statements (sum_event_force, forced_count, forced_count_card, forced_count_uniform) are correct and sharp: the 1/π factor is necessary, as the last-survivor example shows. They are non-vacuous: lastSurvivor_cap/count, plus my Evidence/Sanity.lean with unequal coin probabilities and two-coin opportunities. The revised title and description now match the Lean exactly: independent coins, cylinder opportunities, arbitrary survival rule. Limitations (certificates for good opportunities, no link to machines) are stated up front. All issues were cosmetic or wording and are fixed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands