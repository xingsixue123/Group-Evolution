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
