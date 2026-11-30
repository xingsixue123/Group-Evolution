# P0060: lemma — Hedge (P0009) never beats the best fixed arm, for arbitrary real losses; restarted Hedge never beats the piecewise minimum, so eviction "behind restarted Hedge" certifies a chain cover (design use CLAIMED; the copy-interference obstruction remains)

Status: withdrawn; review panels: 1; revisions: 1

## Description (PR.md)
type: lemma
title: Hedge (P0009) never beats the best fixed arm, for arbitrary real losses; restarted Hedge never beats the piecewise minimum, so eviction "behind restarted Hedge" certifies a chain cover (design use CLAIMED; the copy-interference obstruction remains)
tags: hedge, exploration, upper-bound, infrastructure
depends: P0009

**Limitations up front.** The Lean part is a standard, elementary fact (the mix-loss lower bound of exponential
weights). It is not new mathematics. §2 explains a design use for the one-query pool designs (P0014, P0024, P0029,
P0036). That use is CLAIMED (pen-and-paper), proves no regret bound, and does **not** remove the main remaining
obstruction (§3).

## 1. What is proved (`Pool/P0060/HedgeLower.lean`, on P0009's `prob`, `weight`, `cum`)

For a positive prior `q`, `η > 0` and **arbitrary real** losses `c` (no sign or range assumption), with
`Pool.P0060.hedgeLoss q η c t = Σ_j prob q η c t j · c t j`:
- `Pool.P0060.log_weight_succ_ge`: one round, `log W_t − η⟨p_t, c_t⟩ ≤ log W_{t+1}` (Jensen for `exp`).
- `Pool.P0060.mix_le_hedge`: `−(log W_T − log Σ_j q_j)/η ≤ Σ_{t<T} hedgeLoss`.
- `Pool.P0060.cum_le_hedge_of_le`: if `m ≤ cum c T i` for every arm `i`, then `m ≤ Σ_{t<T} hedgeLoss`.
- `Pool.P0060.min_cum_le_hedge`: some arm `i` has `cum c T i ≤ Σ_{t<T} hedgeLoss` (Hedge never beats the best fixed
  arm on any horizon, for any prior and learning rate).
- `Pool.P0060.restart_sum_ge`: for Hedge restarted on segments `k < K` (an arbitrary nonempty arm type `κ k`, prior
  `qk k` and shifted losses `ck k` per segment), there is a choice of one arm per segment whose summed segment
  losses are at most the restarted algorithm's total loss.
- `Pool.P0060.behind_hedge_imp_behind_min`: if `cum c T x > Σ hedgeLoss + θ`, then some arm `i` has
  `cum c T i + θ < cum c T x`.

Contrast (not formalized): fixed-share Hedge and other interval-regret algorithms *can* beat the best fixed arm by a
linear amount. P0036 §1 and P0014 §2 are exactly such failures.

## 2. Design use (CLAIMED): a non-switching played reference

P0036's root cause: evicting an exploited arm because it is behind ALG is unsafe when ALG beats the best fixed arm by
switching (fixed-share ALG on P0014's quarter-switching sequence). Its repair moves members to merge-time chain covers
and needs adaptive probe rates, with open gaps (b)–(d).

Alternative suggested here: let the exploitation algorithm ALG be **Hedge over the current members, restarted at
every member entry time**, with no fixed share. Evicted members are dropped without a restart. Dropping arms weakens
the lower bound by (1/η)·Σ log(1/(1 − dropped mass)). The dropped mass is small when the dropped arm is behind ALG by
≫ 1/η, but this is not formalized here; `restart_sum_ge` covers only segments with a fixed arm set. By `restart_sum_ge`, ALG's loss over any union of restart
segments is at least the piecewise minimum over members, with breakpoints at entry times. That is the shape of
PR23's benchmark chains (P0041). So:
- **Safety (fixed arm set per segment):** "x is behind ALG by θ over its lifespan" implies "x is covered by a member chain with breakpoints at entry
  times, with margin θ", in true losses (`behind_hedge_imp_behind_min` per segment, summed). On P0014's sequence
  (epochs of length ≥ the restart spacing, aligned), i* is the minimum on every full epoch, so it is not evicted.
- **Cheap probing without weighting issues:** if every probe slot that is empty plays ALG itself, the per-round
  identity is E loss_t = ALG_t + (q/S)·Σ_{x probed-eligible}(ℓ_t(x) − ALG_t). So regret = Σ_t (ALG_t − ℓ_t(i*))
  + (q/S)·Σ_x Σ_{t∈D_x}(ℓ_t(x) − ALG_t). With continuous ALG-relative eviction, the second sum is ≤ (q/S)(θ+1) per
  item. This is P0014 §3.1's identity, with no time-varying weights. It sidesteps P0024 gap 6, because the reference
  is the played algorithm.
- **Regret of ALG** against the walk's comparator chains: chain pieces are unions of restart segments, so Hedge's
  per-segment regret (P0009) sums to Õ(√(#segments·T)), the usual slack.

## 3. What this does not fix: the copy-interference trilemma

The bad-epoch counting itself is free (P0048: no passivity or independence needed). What remains is to transfer a
counterfactual copy's certificate to the actual run. As far as I can see, every one-query pool design in the pool needs
three properties of its eviction reference R, and they cannot all hold at once (CLAIMED, informal):
1. R must be **copy-independent**, so that the forced and actual runs agree off the copy and certificates transfer.
2. R must **compete with every member from its entry**, including members that become filters only later: PR23's
   chain covers use filter arms' losses from their entry, so the walk needs ALG ≲ chain on those pieces.
3. **Capacity:** the merge lemma bounds the pool only if filters are drawn from a population in which copy-type arms
   are dense (P0032 §3.2, P0036's (L2)).

(1)+(2) force R to include future filters but exclude the copy, so copies must be distinguishable at entry. That
breaks (3) (designated probes, (L2)), or it needs filter coins drawn at entry (the merge-coin dependence gap of P0029 §1).
The restarted-Hedge reference of §2 satisfies (2) and (3) but not (1): it plays the copy. Escape routes worth a proof
attempt: a merge lemma with entry-time coins; a monotone-interference argument (the copy can only make R better,
except through cascades); or a counting argument that does not use counterfactual copies.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: HedgeLower.lean module docstring and restart_sum_ge / behind_hedge_imp_behind_min docstrings
Problem: The docstrings claim that eviction against restarted Hedge 'certifies a chain cover in true losses' and talk about breakpoints u_k, but no declaration states this: restart_sum_ge quantifies over K unrelated Hedge instances with arbitrary losses ck and lengths len (no breakpoints, no single loss sequence, no requirement that the arm sets be pool members that entered by the segment start), and behind_hedge_imp_behind_min is one segment only and yields a bare arm, not a P0030 Covered chain (filter membership, entry-order, multi-segment sum). The chain-cover consequence is a design claim, not a Lean result; it should be labelled as such or proved (e.g. a theorem producing Pool.P0030.Covered from the per-segment witnesses).

### Issue A2 (reviewer A, severity minor)
Location: HedgeLower.lean module docstring ('Use (see PR.md): ... certifies a chain cover in true losses') and PR.md §2 'Safety' bullet
Problem: The chain-cover consequence is stated without the CLAIMED label in the Lean docstring. In PR.md §2 it cites behind_hedge_imp_behind_min 'per segment, summed', but no declaration performs the summation, ties ck k to one loss sequence and breakpoints, or produces a Pool.P0030 Covered chain. PR.md does label §2 CLAIMED, so this is wording, not a defect in the Lean.

### Issue B1 (reviewer B, severity minor)
Location: HedgeLower.lean, module docstring ('Use' paragraph) and docstring of behind_hedge_imp_behind_min
Problem: The docstring says eviction 'behind restarted Hedge' certifies a chain cover 'in true losses'. The Lean statements concern whatever loss array c is fed to Hedge, and hedgeLoss is Hedge's own expected loss ⟨p_t, c_t⟩ on that array. In the single-query designs this PR presumably targets, Hedge is fed importance-weighted estimates. The algorithm's realized loss and the true cumulative losses then differ from these quantities by estimation terms that no declaration here controls. Also, restart_sum_ge does not link the segment families ck k to one global sequence or to breakpoints. So the 'true losses' / chain-cover certificate reading is not established by the Lean and should be marked as an application claim with its missing steps.

### Issue B2 (reviewer B, severity minor)
Location: PR.md §2 'Safety' bullet (and HedgeLower.lean module docstring 'Use' paragraph)
Problem: The claimed design use says eviction behind restarted Hedge certifies a member-chain cover 'in true losses'. The Lean results hold for the loss array fed to Hedge. In one-query designs that array is importance-weighted estimates. The step from 'behind ALG' (measured by realized or estimated losses) to a true-loss cover needs a concentration bound relating ⟨p_t, ĉ_t⟩, the realized played loss and the true cumulative losses of x and of the chain arms. This step is not mentioned among the open gaps. It should be listed explicitly as an unproved step of the CLAIMED use, or the phrase 'in true losses' should be qualified (full information / exact losses only).

### Issue C1 (reviewer C, severity minor)
Location: HedgeLower.lean / Pool.P0060.behind_hedge_imp_behind_min (docstring 'certifies a cover')
Problem: The docstring calls this 'Eviction against restarted Hedge certifies a cover', but the statement only says some arm of the SAME fixed arm set beats x by θ over the whole horizon. It is not a cover in the pool sense (P0031 CoveredBy: a chain of filter experts entered by segment starts, with breakpoints at filter entry times). It involves no restarts and, for θ < 0, the witness may be x itself. Suggest wording such as 'certifies that some arm of the segment beats x by θ', or adding i ≠ x under 0 ≤ θ.

### Issue C2 (reviewer C, severity minor)
Location: HedgeLower.lean / Pool.P0060.restart_sum_ge
Problem: The per-segment tables ck k are arbitrary and unrelated to each other or to a breakpoint sequence. The theorem is simply a sum of K independent instances of min_cum_le_hedge. The phrases 'restarted at the breakpoints u_0 < … < u_K' and 'piecewise minimum' (module doc) are not reflected in the statement. Acceptable as an abstraction, but any description must not claim the theorem is about one loss sequence with breakpoints, or that the chosen arms form an admissible chain (alive / entered by segment start).

### Issue C3 (reviewer C, severity major)
Location: PR.md title and §2 'Safety' bullet
Problem: The title asserts 'so eviction behind restarted Hedge certifies a chain cover', and §2 adds 'in true losses'. The Lean proves neither in that form. (a) In the one-query designs the PR targets, ALG must run on estimated losses, so the lemmas certify only a bound in estimated losses. 'In true losses' needs concentration that is neither proved nor listed as an assumption. (b) The chain obtained from restart_sum_ge uses arbitrary members with breakpoints at every member entry, not PR23/P0031 filter chains. Calling it a 'chain cover' conflates the two. (c) It holds only for segments with a fixed arm set, while the design drops evicted members mid-segment (acknowledged only deep in §2). The parenthetical '(design use CLAIMED)' does not remove the overclaim in the title's implication. Fix: retitle, e.g. 'Hedge never beats the best fixed arm (arbitrary real losses); restarted Hedge never beats the per-segment minimum', move the eviction use to the body labelled CLAIMED, and state in that bullet that it is in the losses Hedge was run on (estimates) and that the chain consists of members per restart segment, not PR23 filter chains.

### Issue C4 (reviewer C, severity minor)
Location: HedgeLower.lean / behind_hedge_imp_behind_min docstring
Problem: (From step 1.) The docstring 'certifies a cover' overstates a statement that only says some arm of the same fixed arm set beats x by θ. For θ < 0 the witness may be x itself.


## Decision: withdrawn — withdrawn by the author