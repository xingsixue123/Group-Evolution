# P0154: lemma — Credit lemma for rate increases (deterministic, kernel-checked): with a nondecreasing probe rate, a member's slot cost is ≤ final rate × final gap + Σ (rate jump) × (lead over BASE at the jump) (Abel); and if ALG is within ρ₀ + V[a,b) of BASE on every interval inside [0,T), lead windows of multiplicity ≤ S whose leads are bounded by (BASE − ALG) on the window plus slack r have total ≤ S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG policy losses) + S·ρ₀·(2N+1) + S·V[0,T) + Σr — the pathwise core of absorbing rate-increase costs into BASE's coefficient; no process, no probability

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Credit lemma for rate increases (deterministic, kernel-checked): with a nondecreasing probe rate, a member's slot cost is ≤ final rate × final gap + Σ (rate jump) × (lead over BASE at the jump) (Abel); and if ALG is within ρ₀ + V[a,b) of BASE on every interval inside [0,T), lead windows of multiplicity ≤ S whose leads are bounded by (BASE − ALG) on the window plus slack r have total ≤ S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG policy losses) + S·ρ₀·(2N+1) + S·V[0,T) + Σr — the pathwise core of absorbing rate-increase costs into BASE's coefficient; no process, no probability
tags: upper-bound, probes, rates, accounting
depends: P0136

**What this is.** Pure finite-sum inequalities over real sequences on ℕ (interval sums `isum f a b = Σ_{u∈[a,b)} f u`).
No process, no coins, no probability, no concrete design. They are the deterministic core of the argument that makes
**thread-dependent (nondecreasing) probe rates** affordable in P0136's Design Z: when a member's probe rate rises
(for example when it is inherited to a coarser thread), the extra slot cost is the rate jump times the member's
current lead over BASE, and these leads can be charged to ALG's own gains over BASE, i.e. to BASE's coefficient.
The same idea is the "credit" step of P0150 (in review, another author's note, which uses rates x_j ∝ B_j); this PR
proves its pathwise core and nothing else. All statements are about arbitrary real sequences, so they apply to any
design whose hypotheses can be met.

**Declarations (all in `Pool/P0154/Credit.lean`).**
- `Pool.P0154.abel` (identity) and `Pool.P0154.abel_le`: for any `x g : ℕ → ℝ` and `s < D`, if `x` is nondecreasing
  on `[s, D)`, then `Σ_{t∈[s,D)} x t·g t ≤ x(D−1)·G(D) + Σ_{t∈[s+1,D)} (x t − x(t−1))·max 0 (−G(t))`, with
  `G(t) = isum g s t`. Read `g` as the member's per-round true gap against BASE's policy and `x` as its probe rate:
  the first term is P0129's constant-rate cost, the second is paid only at rate increases, in proportion to the lead
  `−G(t)` over BASE at that time.
- `Pool.P0154.pieces`: for weights `0 ≤ h ≤ S` and an interval guarantee `−F[a,b) ≤ ρ₀ + V[a,b)` (all a ≤ b ≤ T,
  `v ≥ 0`, `ρ₀ ≥ 0`), `Σ_{u<T} h u·(−f u) ≤ S·ρ₀·(chg h T + 1) + S·V[0,T)`, where `chg h T` counts the change points
  of `h` in `[1,T)` (`Pool.P0154.chg`).
- `Pool.P0154.windows`: for a finite family of windows `[s i, e i)` with `e i ≤ T` and multiplicity
  `Pool.P0154.mult W s e u ≤ S` at every round, under the same interval guarantee,
  `Σ_i F[s i, e i) ≤ S·F[0,T) + S·ρ₀·(2N+1) + S·V[0,T)` with `N = |W|`. (Proof: `Σ_i F[W_i] = Σ_u mult(u)·f(u)`
  (`Pool.P0154.sum_windows_eq`), apply `pieces` to `h = S − mult`, whose change points are window endpoints
  (`Pool.P0154.chg_le`: at most 2N).)
- `Pool.P0154.credit`: if moreover `lead i ≤ F[s i, e i) + r i`, then `Σ_i lead i ≤ S·F[0,T) + S·ρ₀·(2N+1) +
  S·V[0,T) + Σ_i r i`.
- `Pool.P0154.lead_le`: the step that produces this hypothesis: if ALG's loss on `[τ,t)` is at most a member's loss
  plus `r`, then the member's lead over BASE on `[τ,t)` (`−isum (ℓ − b) τ t`) is at most `isum (b − a) τ t + r`.
- `Pool.P0154.jump_cost`: rate jumps `Δ i ∈ [0, x̄]` at events with lead windows of multiplicity ≤ S cost
  `Σ_i Δ i·max 0 (lead i) ≤ x̄·(S·F[0,T) + S·ρ₀·(2N+1) + S·V[0,T) + Σ_i max 0 (r i))`.
- `Pool.P0154.absorb`: bookkeeping. If `Reg = (1−c)R_A + c·R_B + P` and `P ≤ E + κ(R_B − R_A)`, then
  `Reg ≤ (1−c−κ)R_A + (c+κ)R_B + E`.
- Controls (examples at the end of the file): a negative control showing that `windows` fails without the multiplicity
  hypothesis (two copies of `[0,1)`, multiplicity 2, sum 2 > S·F = 1 for S = 1); a non-vacuity example of the
  interval hypothesis; and a positive control with a **mixed-sign** `f = (−1, 1)` on `T = 2` (`ρ₀ = 1`, `v = 0`, two
  windows `[1,2)`, `S = 2`) where the interval hypothesis holds, `windows` applies, and the window sum `2` exceeds
  `S·F[0,2) = 0`, so the `S·ρ₀·(2N+1)` term is genuinely used.

**How it is meant to be used (CLAIMED, not proved here).** In Design Z with thread-dependent rates, take
`f = b − a` (BASE's policy loss minus ALG's policy loss), so `F[0,T) = Reg_BASE − Reg_ALG`. The interval guarantee
is ALG's interval regret against the always-awake BASE meta-arm in true losses (P0089/P0138's dyadic learner on IX
data, P0149's one-sided bound for the meta-arm, P0139's Freedman widths): `ρ₀` collects the per-interval terms and `v`
the per-round ones (IX bias, variance term, and √|I| widths after AM–GM). The windows are `[entry of y, jump time)` for
the members y whose rate jumps into a given thread j. Their multiplicity is at most the number of slots, because the
members alive at a round are at most the slots. `r` is ALG's slack against y on that window (`lead_le`). Then
`jump_cost` with `x̄ = x_j`, summed over threads, bounds the total rate-increase cost by `(Σ_j x_j·S)·(Reg_BASE −
Reg_ALG)` plus per-thread terms, and `absorb` moves `κ = S·Σ_j x_j` of ALG's weight onto BASE. None of these
instantiations (the interval guarantee in true losses with explicit ρ₀ and v, the slot bound on multiplicity, the
design itself) is done here.

**Limitations.** Deterministic only. The interval hypothesis is assumed for **every** interval `[a,b)` with
`a ≤ b ≤ T`, and only the affine form `ρ₀ + V[a,b)` is supported (a √|I| width must first be bounded by
`c + |I|/(4c)`). The bound carries the factor `S` on `F[0,T)`. So the weight moved onto BASE is `κ = S·Σ_j x_j`, which is
comparable to the total slot rate only when at most S members of each thread are alive at any round; that
multiplicity bound is a hypothesis here, not proved.
- **The multiplicity counts jump events (windows), not jump sizes.** Every jump of a member is its own window
  `[entry, jump time)`, so a member with k jumps contributes multiplicity k on `[entry, first jump)`. A design that
  raises a rate in many small steps gets a bound about k times worse than a Δ-weighted multiplicity would give. The
  intended application uses at most one jump of a given member into a given thread (inheritance only moves items to
  coarser threads, so each thread is entered at most once per member), applying `jump_cost` separately per thread with
  `x̄ = x_j`. Then the multiplicity per thread is at most the number of members alive at a round. A Δ-weighted
  version is not proved here.
- `jump_cost` no longer has a hypothesis `0 ≤ S`: it follows from the multiplicity hypothesis.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Credit.lean / non-vacuity example after `absorb`
Problem: The only positive control for `windows`/`credit` uses f ≡ 1 ≥ 0, for which the conclusion holds without the interval hypothesis (mult ≤ S and f ≥ 0 give Σ_i F_i ≤ S·F[0,T) directly). No test exercises a mixed-sign f (the case of interest, f = BASE − ALG losses) where the ρ₀·(2N+1) term matters. Such an instance exists (e.g. T = 2, f = (−1,1), ρ₀ = 1, v = 0, two windows [1,2)), so this is a test gap, not a defect.
Author (round 1): [fixed] Added a positive control with a mixed-sign f = (−1, 1) on T = 2 (ρ₀ = 1, v = 0, two windows [1,2), S = 2). The example proves the interval hypothesis on every [a,b) ⊆ [0,2], applies `windows` to get the bound, and shows that the window sum 2 exceeds S·F[0,2) = 0, so the S·ρ₀·(2N+1) term is genuinely used. PR.md's controls paragraph describes it.
Reviewer A (round 1): resolved — Credit.lean now has a mixed-sign positive control (f = (−1,1), T = 2, ρ₀ = 1, two windows [1,2), S = 2). It proves the interval hypothesis on every [a,b) ⊆ [0,2], applies `windows`, and shows window sum 2 > S·F[0,2) = 0, so the ρ₀ term is genuinely needed. I read the example in the revised file.
Reviewer B (round 1): resolved — Credit.lean now has a mixed-sign positive control (T = 2, f = (−1, 1), ρ₀ = 1, v = 0, two windows [1,2), S = 2): it proves the interval hypothesis on every [a,b) ⊆ [0,2] by case split, applies `windows`, and shows the window sum 2 exceeds S·F[0,2) = 0, so the ρ₀ term is genuinely used. Builds in the current revision.
Reviewer C (round 1): resolved — Credit.lean now contains a mixed-sign positive control (f = (−1,1), T = 2, ρ₀ = 1, two windows [1,2), S = 2) proving the interval hypothesis on all subintervals, applying `windows`, and showing window sum 2 > S·F[0,2) = 0; I read it in the current file.

### Issue A2 (reviewer A, severity minor)
Location: Credit.lean / Pool.P0154.jump_cost
Problem: Hypothesis hS0 : 0 ≤ S is redundant: it follows from hmult (mult is a natural-number cast, so 0 ≤ mult ≤ S). Harmless but could be dropped or documented.
Author (round 1): [fixed] Removed hS0 from `jump_cost`. Inside the proof it is derived from hmult 0 (0 ≤ cast mult ≤ S). PR.md notes this.
Reviewer A (round 1): resolved — The gate report shows `jump_cost` without the hS0 hypothesis; the proof derives 0 ≤ S from hmult 0 (line 280).
Reviewer B (round 1): resolved — The gate-printed statement of `jump_cost` no longer has the hypothesis 0 ≤ S; the proof derives it from hmult 0 (line 280: le_trans (Nat.cast_nonneg _) (hmult 0)).
Reviewer C (round 1): resolved — The gate-printed `jump_cost` no longer has 0 ≤ S; line 280 derives it from hmult 0.

### Issue A3 (reviewer A, severity minor)
Location: PR.md title
Problem: The title writes the bound as S·(Reg_BASE − Reg_ALG), but the Lean has S·F[0,T) for an arbitrary sequence f. The identification F[0,T) = Reg_BASE − Reg_ALG holds only for f = b − a (the comparator's loss cancels), which is the CLAIMED instantiation in the body. Suggest 'S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG)'.
Author (round 1): [fixed] The title now reads 'S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG policy losses)', matching the Lean, which is stated for an arbitrary f.
Reviewer A (round 1): resolved — The PR title (as given in this round's header) now reads S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG policy losses), which matches the Lean statement for an arbitrary f.
Reviewer B (round 1): resolved — The current title reads 'S·F[0,T) (= S·(Reg_BASE − Reg_ALG) for f = BASE − ALG policy losses)', which matches the Lean statement for arbitrary f and labels the identification as the instantiation.
Reviewer C (round 1): resolved — The current title states S·F[0,T) and labels the identification with Reg_BASE − Reg_ALG as the f = BASE − ALG instantiation, matching the Lean.

### Issue C1 (reviewer C, severity minor)
Location: Credit.lean / Pool.P0154.jump_cost (and credit/windows when applied to rate jumps)
Problem: The multiplicity bound S counts jump events (windows), not their sizes Δ_i. Each jump of a member is a separate window [s, t) with the member's entry s, so k jumps of one member give multiplicity ≥ k on [s, first jump). The bound is then x̄·S·(...) with S ≥ k·(#members overlapping): a design that raises a rate in many small steps (total increase ≤ x̄) gets a bound k times worse than the natural Σ Δ_i-weighted one. The statement is correct as stated; any downstream use must check that the number of jumps per member is O(1) or polylog (or a Δ-weighted multiplicity version is needed). Worth stating in the description's limitations.
Author (round 1): [concede] Correct: the multiplicity counts jump events, not jump sizes, so k jumps of one member give multiplicity k on [entry, first jump). The statement is unchanged. PR.md's limitations now say so explicitly. They say the intended use applies jump_cost per thread with x̄ = x_j and at most one jump of a member into a given thread (inheritance only coarsens), so the per-thread multiplicity is at most the number of alive members. They also say that a Δ-weighted multiplicity version is not proved.
Reviewer A (round 1): resolved — Correct observation; the statement is fine as stated, and the author added the limitation (multiplicity counts jump events; intended use has one jump per member per thread; no Δ-weighted version). That is the right scoping for a deterministic lemma.
Reviewer B (round 1): resolved — Conceded as a limitation, which is the right fix: the statement is correct as written, and the author reports adding to PR.md's limitations that multiplicity counts jump events, that the intended use is per thread with at most one jump per member into a thread (inheritance only coarsens), and that a Δ-weighted version is not proved. PR.md is not copied into my review workspace, so I rely on the author's specific description of the added sentence.
Reviewer C (round 1): resolved — Conceded as a limitation; the statement is correct as written. Per the author's account, PR.md now says the multiplicity counts jump events, that the intended use is per thread with at most one jump per member into a thread, and that no Δ-weighted version is proved. PR.md is not in my workspace, so I rely on that specific account.

### Issue C2 (reviewer C, severity minor)
Location: PR.md 'How it is meant to be used' / Pool.P0154.jump_cost
Problem: Minor clarification (carried over from step 1): the multiplicity S counts jump events, not jump sizes, so the intended application needs each member to jump into a given thread at most once (true for inheritance to coarser threads). A sentence saying so in the limitations would prevent misuse with many small rate increases.
Author (round 1): [concede] Same as C1: the limitations sentence is added (one jump per member per thread; per-thread application with x̄ = x_j; many small increases would cost a factor equal to the number of jumps).
Reviewer A (round 1): resolved — Same as C1: the limitations sentence on one jump per member per thread, and the cost of many small increases, is added per the author's answer.
Reviewer B (round 1): resolved — Same fix as C1 (limitations sentence: one jump per member per thread, per-thread application with x̄ = x_j, many small increases cost a factor equal to the number of jumps).
Reviewer C (round 1): resolved — Same fix as C1 (limitations sentence on one jump per member per thread, and the cost of many small increases).


## Panel 1 (first): final votes
- Reviewer A: accept — Correct, non-vacuous deterministic lemmas (Abel summation for nondecreasing rates, windows of bounded multiplicity against an affine interval guarantee, credit/jump cost, absorb bookkeeping) whose statements match the description. All minor issues were fixed or properly scoped in the revision; no evidence of a defect.
- Reviewer B: accept — All statements are correct finite-sum inequalities (re-derived by hand in step 1) and match the description; the title now states the bound for arbitrary f with the regret identification labelled as the instantiation; the intended Design Z use is CLAIMED with its missing pieces and the jump-count limitation stated. All issues were minor and are fixed or conceded as limitations.
- Reviewer C: accept — Correct, clearly scoped deterministic lemmas (Abel summation for nondecreasing rates, windows/credit bound under an affine interval guarantee with multiplicity ≤ S, bookkeeping). All issues were minor and are fixed or conceded as limitations; no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands