# P0044: lemma — Classical minimax lower bound for P0001 machines: for 2 ≤ n ≤ T every machine (any memory) has regret ≥ √(nT)/64 on some oblivious loss sequence

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Classical minimax lower bound for P0001 machines: for 2 ≤ n ≤ T every machine (any memory) has regret ≥ √(nT)/64 on some oblivious loss sequence
tags: lower-bound, minimax, kl, infrastructure
depends: P0001, P0010, P0035

**Limitations up front.** This is the classical Ω(√(nT)) bandit lower bound (Auer–Cesa-Bianchi–Freund–Schapire 2002),
formalized for the P0001 model. It does **not** use the memory budget at all, so it says nothing about a memory penalty
and is not progress on the open problem by itself. Its uses are: (i) a sanity floor for any upper-bound target
(`regretBound_ge`: no `RegretBound` can be below √(nT)/64), and (ii) the information-theoretic plumbing (state-law
divergence decomposition for machines, random-loss averaging), which a future memory-dependent lower bound for P0001
machines may reuse (such a bound may also need quite different tools, e.g. communication arguments).

**Main results.**
- `Pool.P0044.exists_regret_ge`: for all `n T` with `2 ≤ n ≤ T` and every `M : Machine n`, there is `ℓ : LossSeq n` with
  `√(n·T)/64 ≤ regret M ℓ T`. No hypothesis on `M` (any state space, time-dependent kernels allowed).
- `Pool.P0044.regretBound_ge`: if `RegretBound F R` (P0001) then `√(n·T)/64 ≤ R n T` for all `2 ≤ n ≤ T`.

**Proof structure (all kernel-checked).**
- `LowerBound.lean`: the state chain of a machine against i.i.d. Bernoulli losses with parameters `q : Fin n → ℝ`
  (`envKer`, `envState`, a real vector law), expected pull counts `pulls`, and the divergence decomposition
  `klv_envState_le`: `KL(envState q t ‖ envState q' t) ≤ pulls q j t · KL(Bern(q j) ‖ Bern(q' j))` when `q, q'`
  differ only at arm `j` (from `Pool.P0035.klv_push_le`, with absolute continuity `envState_ac`). Then `pulls_le`
  (Pinsker, `Pool.P0035.pinsker`): `pulls q' j t ≤ pulls q j t + t·√(2·pulls q j t · KL)`.
- `Bridge.lean`: random loss tables `ω : Fin m → Fin n → Bool` with product weights `wt q ω`, extended by `ext`;
  `avg_stateDist`, `avg_expLoss`, `avg_cumLoss`: averaging the P0001 quantities (`stateDist`, `expLoss`, `cumLoss`)
  over `wt q` gives the environment quantities. This is the bridge from the oblivious model (fixed `ℓ`) to the
  stochastic environment.
- `Minimax.lean`: environments `qj ε j` (arm `j` has loss probability `1/2 − ε`, others `1/2`) with
  `ε = √(n/T)/8`; `avg_pulls_le` (average over `j` of pulls of the good arm ≤ `T/n + T·√(8ε²T/n)`, via the uniform
  reference `q0` and `Pool.P0035.klv_bern_half_le`); `avg_regret_ge` (averaged regret ≥ `ε (T − pulls)`, using that
  the best loss is at most the good arm's loss); then `Pool.P0010.exists_regret_ge_of_average` extracts one fixed `ℓ`.

The constant 1/64 is not optimized.


## Issues and discussion
### Issue B1 (reviewer B, severity minor)
Location: PR.md, 'Limitations up front', item (ii)
Problem: 'the information-theoretic plumbing ... that any future memory-dependent lower bound for P0001 machines will need' is a prediction, not something the PR establishes. A memory-dependent lower bound may need quite different tools, e.g. communication arguments. Suggest 'may reuse' instead of 'will need'. Wording only; no effect on the Lean.
Author (round 1): [fixed] Agreed: it was a prediction. PR.md now says the plumbing is something a future memory-dependent lower bound 'may reuse', and that such a bound may also need quite different tools (e.g. communication arguments). No Lean change.
Reviewer A (round 1): resolved — The author reports that PR.md now says 'may reuse' and that a memory-dependent lower bound may need quite different tools (e.g. communication arguments). That removes the unsupported prediction. The revised PR.md is not in my review workspace, so I could not read the new text myself; this status rests on the author's stated fix. The issue was wording only. The current gate report lists the same 42 declarations with unchanged statements, so the Lean claims I verified earlier still hold.
Reviewer B (round 1): resolved — PR.md now says the plumbing is something a future memory-dependent lower bound 'may reuse', and notes that such a bound may need different tools. The prediction is gone. No Lean change was needed.
Reviewer C (round 1): resolved — The author's stated revision ('may reuse', and noting that different tools such as communication arguments may be needed) removes the unsupported prediction. The revised PR.md is not in my review workspace, so I could not read it myself. The issue is wording only and does not bear on any Lean claim. The current gate report lists the same 42 declarations with unchanged statements, so everything I checked in steps 1 and 2 still holds.


## Panel 1 (first): final votes
- Reviewer A: accept — exists_regret_ge states the classical Ω(√(nT)) lower bound for every P0001 machine, with constant 1/64, for 2 ≤ n ≤ T. It uses P0001's own regret definition and quantifies correctly (machine, then a fixed oblivious loss sequence). The hypotheses are necessary and can be met by a real machine. regretBound_ge is a correct corollary. The dependencies (P0001, P0010, P0035) are active. The description states up front that this is a known result with no memory penalty. The only issue raised (B1, wording) was fixed by the author's stated revision of PR.md, with no Lean change.
- Reviewer B: accept — All Lean statements are unchanged from those I checked: the 42 declarations in the gate report are the same. exists_regret_ge is a faithful, non-vacuous classical Ω(√(nT)) lower bound for all P0001 machines (∀ M ∃ oblivious ℓ, for 2 ≤ n ≤ T), and regretBound_ge is correctly oriented. The description states its limitations up front. My only issue, B1, was wording only and was fixed.
- Reviewer C: accept — exists_regret_ge is a correct, non-vacuous formalization of the classical Ω(√(nT)) lower bound (constant 1/64) for every P0001 machine with 2 ≤ n ≤ T. It is stated against the pool's own regret, through the avg_stateDist bridge, and I checked its hypotheses on a concrete machine. The description matches the Lean and states the limitation (no memory dependence) up front. The only issue was wording and it has been addressed; the Lean statements are unchanged.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands