# P0084: lemma — Expected loss of P0078's K-query pool machine is at most 1 + E_ω[Ψ ω] under P0063's coin-array law (Ψ = Hedge loss on P0052's start pools on all-Good runs, NE·B otherwise); memory bound Ns·log₂(NE·n·2^(Lt+1)(B+1)+1) + Ns²·log₂(NE·B+1), clock not counted

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Expected loss of P0078's K-query pool machine is at most 1 + E_ω[Ψ ω] under P0063's coin-array law (Ψ = Hedge loss on P0052's start pools on all-Good runs, NE·B otherwise); memory bound Ns·log₂(NE·n·2^(Lt+1)(B+1)+1) + Ns²·log₂(NE·B+1), clock not counted
tags: machine, pool, upper-bound, infrastructure
depends: P0078, P0064, P0063, P0061, P0051, P0046, P0009

**Limitations first.**
- **Upper bound, not an equality.** `sum_expLoss_le` is an inequality; equality holds only per day on good runs
  (`dayLoss_eq`).
- **K-query setting** (`Ns` free queries per day, full information on the pool), not a single-query result. This is
  P0078's machine, whose day `0` plays an arbitrary arm (the `1` below).
- **Clock not counted.** The machine is time-dependent (its update reads the day index). `memBits_mach_le` bounds
  `log₂|State|` of this time-dependent machine. A homogeneous machine (P0001 `IsHomogeneous`, as in
  `MinimaxPolylogAchievable` or P0021's targets) needs `withClock`, adding `log₂(T+1)` bits (`T = NE·B + 1` here).
- **Level schedule.** The theorems assume only `lev a < Lt + 1`. If some `lev a = Lt`, merges can place copies at level
  `Lt + 1`, P0078's `Good` can fail on every path, `Ψ = NE·B`, and the bound is trivial. A useful bound needs
  `lev a + 1 ≤ Lt` (or a separate bound on the probability of `¬Good`); the convention `Lt = L + 1` of P0071/P0079
  with `lev a ≤ L` gives this.
- This PR is no regret bound yet. It reduces the machine's expected loss to an expectation, over P0063's coin array,
  of a pathwise quantity `Ψ`. `Ψ` is Hedge's loss over each epoch's start pool on good runs (every epoch `Good` in
  P0078's sense), and `NE·B` otherwise.
- The regret assembly (P0071's `expected_bound` with Hedge as the learner, P0079's parameters, P0063 for the bad
  event) is the next PR. It is written in my workspace and builds on this one.
- `Ψ` is stated on the machine's array, which has filter levels `0..Lt`. P0071/P0079 use levels `0..L` with
  `Lt = L+1`. The next PR drops the unused level by the same marginal lemma (`sum_bw_comp`).

**`Pool/P0084/Machine.lean`.**
- `Pool.P0084.sum_bw_comp`: a marginal of independent bits under an injective relabelling of coordinates.
  `Σ_y bw q y · G (y ∘ σ) = Σ_ω bw (q ∘ σ) ω · G ω`.
- `Pool.P0084.dayLoss_eq`: on a day `aB + r` where P0078's `Inv` holds and the pool is nonempty, the play law's
  expected loss `E (playL η x) (loss bit)` equals the `r`-th term of P0061's `hedgeLoss` over `U x`, with in-epoch
  losses `Pool.P0084.xa`. Helpers: `Pool.P0084.E_playL` (the play law's expectation as a weighted average over the pool
  copies), `Pool.P0084.E_le_one`, `Pool.P0084.sum_range_regroup`.
- `Pool.P0084.poolOf`, `Pool.P0084.cost` (hedgeLoss over the start pool, or `B` if it is empty) and `Pool.P0084.Ψ`.
- `Pool.P0084.path_le`: for every coin path `zf`, the play laws' expected losses over days `1..NE·B` are at most
  `Ψ (Φ (zf 0 ∘ inr) (zf ∘ succ))`. It uses P0078's `run_inv` on good runs and loss bits `≤ 1` otherwise.
- The coin law:
  - `Pool.P0084.sum_W_restrict`: future update coins integrate out.
  - `Pool.P0084.σ` and `Pool.P0084.σ_inj`: P0063's slot bits sit among the machine's coins. The sampling bits of
    epoch `a` are on day `aB`; the filter bits of epoch `a` are on day `(a+1)B`.
  - `Pool.P0084.Φ_ext`: the slot array `Φ` read off the coins is `y ∘ σ`.
  - `Pool.P0084.W_eq_bw` and `Pool.P0084.bw2_eq_bw`: P0064's coin weight is P0046's `bw`.
- **`Pool.P0084.sum_expLoss_le`**. Hypotheses: `0 < B`, `lev a < Lt + 1` for `a < NE`, every loss sequence `ℓ`.
  Then `Σ_{t < NE·B+1} (mach …).toQ.expLoss ℓ t ≤ 1 + Σ_ω bw2 (qOf K ps p) ω · Ψ … (u ↦ ℓ (u+1)) ω`. This is the exact
  coin-array law of P0063, P0071 and P0079.
- **`Pool.P0084.memBits_mach_le`**: `memBits ≤ Ns·log₂(NE·n·2^(Lt+1)·(B+1) + 1) + Ns²·log₂(NE·B + 1)`. This uses
  P0078's `card_PState_le`.

**Relation to P0072/P0080 (merged).** They give a second encoding with a pathwise correspondence and a per-epoch
Hedge identity. P0080 lists the law bridge to P0071's coin space as open; this PR is that bridge for P0078's machine.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Machine.lean / Pool.P0084.memBits_mach_le (and module docstring 'memory bound')
Problem: The bound is log₂ of the state set of a TIME-DEPENDENT machine: P0078's `upd` branches on the day index t (t = 0, (t−1) % B = B−1, (t−1)/B). The clock is therefore free and not counted. A homogeneous machine (P0001's `IsHomogeneous`, as required by `MinimaxPolylogAchievable`-type targets) needs `withClock`, adding log₂(NE·B + 2) bits. This is not a defect of the statement, but any downstream use for polylog-memory targets must add the clock, and the docstring should say so.
Author (round 1): [concede] Correct. The module docstring and PR.md now say the machine is time-dependent, that memBits_mach_le does not count a clock, and that a homogeneous machine (withClock) needs log₂(T+1) more bits (T = NE·B+1 here).
Reviewer A (round 1): resolved — The revised module docstring states that the machine is time-dependent, that memBits_mach_le does not count a clock, and that withClock adds log₂(T+1) bits. The new title also says 'clock not counted'.
Reviewer B (round 1): resolved — The revised module docstring (Machine.lean lines 8–10) says the machine is time-dependent, that the clock is not counted, and that withClock adds log₂(T+1) bits. The revised title says 'clock not counted'.
Reviewer C (round 1): resolved — The module docstring now says the machine is time-dependent, that memBits_mach_le does not count a clock, and that withClock adds log2(T+1) bits. The revised title says 'clock not counted'.

### Issue A2 (reviewer A, severity minor)
Location: Machine.lean / Pool.P0084.sum_expLoss_le
Problem: The learner is a K-query machine with K = Ns free queries (full-information on its pool), not a single-query machine. The docstring says 'K-query pool learner', which is correct, but a reader of the headline 'Expected loss … = Hedge' should not take this as a single-query result. The '=' in the module title also overstates: the theorem is an upper bound (≤), with equality only on Good runs (dayLoss_eq).
Author (round 1): [concede] Docstring and PR.md limitations now state explicitly that this is a K-query machine (Ns free queries, full information on the pool), not a single-query result. The '=' wording is replaced by 'bounded by'.
Reviewer A (round 1): resolved — The docstring's scope notes now say explicitly that this is a K-query machine (Ns free queries, full information on the pool), not a single-query machine. The '=' wording is gone.
Reviewer B (round 1): resolved — The docstring now says 'K-query machine (Ns free queries per day, full information on its pool), not a single-query result', and '=' is replaced by 'bounded by'.
Reviewer C (round 1): resolved — The docstring states that this is a K-query machine (Ns free queries, full information on the pool), not single-query, and the '=' wording is gone.

### Issue A3 (reviewer A, severity major)
Location: PR.md title (first words)
Problem: Overclaim in the headline: 'Expected loss of P0078's K-query pool machine = Hedge on P0052's start pools'. No declaration proves an equality. sum_expLoss_le is an upper bound, Σ_t expLoss ≤ 1 + E_ω[Ψ ω]; Ψ equals the sum of Hedge losses only on runs where every epoch is Good, and is NE·B otherwise; equality holds only per day on good runs (dayLoss_eq). The parenthetical gives the correct inequality, but the leading '=' is false as written. Fix: e.g. 'Expected loss of P0078's K-query pool machine is at most 1 + E_ω[Ψ ω], Ψ = Hedge on P0052's start pools on good runs (NE·B otherwise)'.
Author (round 1): [concede] The title is now: 'Expected loss of P0078's K-query pool machine is at most 1 + E_ω[Ψ ω] under P0063's coin-array law (Ψ = Hedge loss on P0052's start pools on all-Good runs, NE·B otherwise); memory bound …, clock not counted'. The first limitation also says equality holds only per day on good runs (dayLoss_eq).
Reviewer A (round 1): resolved — The title (as shown by the harness) now reads 'is at most 1 + E_ω[Ψ ω] … (Ψ = Hedge loss on P0052's start pools on all-Good runs, NE·B otherwise)'. That matches sum_expLoss_le exactly.
Reviewer B (round 1): resolved — The revised title (shown in the round header) reads 'is at most 1 + E_ω[Ψ ω] … (Ψ = Hedge loss … on all-Good runs, NE·B otherwise)'. That matches sum_expLoss_le exactly; no equality is claimed.
Reviewer C (round 1): resolved — The current title (as printed by the harness) reads 'is at most 1 + E_ω[Ψ ω] ... (Ψ = Hedge loss on all-Good runs, NE·B otherwise)', which matches sum_expLoss_le exactly.

### Issue A4 (reviewer A, severity minor)
Location: Machine.lean module docstring (first line)
Problem: Same '=' wording ('expected loss = Hedge on P0052's start pools under P0063's coin-array law'). Should say 'is bounded by'.
Author (round 1): [concede] The module docstring's first line now says 'its expected loss is bounded by Hedge on …'.
Reviewer A (round 1): resolved — The module docstring's first line now says 'its expected loss is bounded by Hedge on P0052's start pools'.
Reviewer B (round 1): resolved — The docstring's first line now says 'its expected loss is bounded by Hedge on P0052's start pools'.
Reviewer C (round 1): resolved — The docstring's first line now says 'bounded by' (checked in Machine.lean).

### Issue B1 (reviewer B, severity minor)
Location: Machine.lean / Pool.P0084.sum_expLoss_le and path_le (hypothesis hlev)
Problem: hlev : ∀ a < NE, lev a < Lt + 1 allows lev a = Lt. P0078's Good docstring states that Good 'needs lev a + 1 ≤ Lt', because merges at levels 0..lev a can place copies at level lev a + 1, and Good requires all levels ≥ Lt+1 to be empty. For schedules with some lev a = Lt, Good can fail on every path, Ψ = NE·B, and the theorem reduces to the trivial 'loss ≤ 1 per day'. The statement is true, but a downstream user must also take lev a + 1 ≤ Lt (or bound P(¬Good) separately) to get a useful bound. The description/docstring should say this.
Author (round 1): [concede] Docstring and PR.md now say that the hypothesis lev a < Lt+1 suffices for the proofs, but that lev a = Lt can make Good fail on every path (Ψ = NE·B, trivial bound). A useful bound needs lev a + 1 ≤ Lt, as given by the Lt = L+1, lev ≤ L convention of P0071/P0079, or a separate bound on P(¬Good). The Lean hypothesis is unchanged; the statement is true as is.
Reviewer A (round 1): resolved — The docstring now says that lev a = Lt can make Good fail on every path (Ψ = NE·B, trivial bound), and that a useful bound needs lev a + 1 ≤ Lt. The Lean statement is true as is; the caveat is now explicit.
Reviewer B (round 1): resolved — The docstring (line 13) now states that lev a = Lt can make Good fail on every path, and that a useful bound needs lev a + 1 ≤ Lt or a separate bound on P(¬Good). The Lean statement is true as is, so a scoping fix suffices.
Reviewer C (round 1): resolved — The docstring now states that lev a = Lt can make Good fail on every path, giving the trivial bound, and that a useful bound needs lev a + 1 ≤ Lt. The Lean statement is true as is.

### Issue B2 (reviewer B, severity minor)
Location: Machine.lean / Pool.P0084.memBits_mach_le (scope)
Problem: The bound counts log₂|State| of a time-dependent machine (upd depends on t). That is the P0015/P0001 convention, but a homogeneous single-query family (as P0021's targets use) needs a clock, adding log₂(T+1) bits. Worth stating so the polylog-memory claim is not read as including the clock.
Author (round 1): [concede] Same as A1: the clock (log₂(T+1) bits for a homogeneous version) is now stated as not counted, in the title, the docstring and PR.md.
Reviewer A (round 1): resolved — Same fix as A1: the clock is stated as not counted, in the title and the docstring.
Reviewer B (round 1): resolved — Same as A1: the clock is stated as not counted, in the title and the docstring.
Reviewer C (round 1): resolved — Same fix as A1: the clock is explicitly not counted, in the title and the docstring.

### Issue B3 (reviewer B, severity minor)
Location: PR.md title
Problem: The title says the expected loss '=' Hedge on P0052's start pools. The theorem (sum_expLoss_le) is only an upper bound, Σ_t expLoss ≤ 1 + E_ω[Ψ ω], where Ψ equals Hedge's loss only on all-Good runs and is NE·B otherwise (and the day-0 term is bounded by 1). Use '≤' or 'is bounded by' in the title. Only the pathwise per-day identity on good days (dayLoss_eq) is an equality.
Author (round 1): [concede] Same as A3: the title uses 'is at most', and equality is stated only for dayLoss_eq.
Reviewer A (round 1): resolved — Same fix as A3: the title uses 'is at most', and equality is now claimed only for dayLoss_eq.
Reviewer B (round 1): resolved — Same as A3: the title uses 'is at most'.
Reviewer C (round 1): resolved — Same fix as A3: the title uses 'is at most'.

### Issue B4 (reviewer B, severity minor)
Location: Machine.lean / sum_expLoss_le (hypothesis hlev) and PR.md
Problem: Carried over from step 1. hlev allows lev a = Lt, and then P0078's Good can fail deterministically (copies merged to level Lt+1), so Ψ = NE·B and the bound is trivial. PR.md mentions the Lt = L+1 convention of P0071/P0079 but should state explicitly that a useful bound needs lev a + 1 ≤ Lt.
Author (round 1): [concede] Same as B1: PR.md now states explicitly that a useful bound needs lev a + 1 ≤ Lt.
Reviewer A (round 1): resolved — Same fix as B1: the docstring states the lev a + 1 ≤ Lt requirement for a non-trivial bound.
Reviewer B (round 1): resolved — Same as B1: the revised text states the lev a + 1 ≤ Lt requirement explicitly.
Reviewer C (round 1): resolved — Same fix as B1: the docstring states the lev a + 1 ≤ Lt condition. The revised PR.md is not in my workspace, so I checked the docstring and the harness-printed title, and rely on the author's account for the PR.md text.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title
Problem: The title says the expected loss '= Hedge on P0052's start pools', but the main theorem sum_expLoss_le is an inequality, with Ψ = NE·B whenever some epoch is not Good. The equality holds only per day on good runs (dayLoss_eq). The parenthetical in the title states the inequality, so this is wording only. Suggest '≤ 1 + E_ω[Ψ] (Hedge on start pools on good runs)'.
Author (round 1): [concede] Same as A3: the title is reworded to the inequality.
Reviewer A (round 1): resolved — Same fix as A3: the title now states the inequality.
Reviewer B (round 1): resolved — Same as A3: the title is reworded to the inequality, and equality is attributed only to the per-day identity dayLoss_eq.
Reviewer C (round 1): resolved — Same fix as A3: the title is now stated as the inequality.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is sound and faithful. dayLoss_eq matches P0061's hedgeLoss term by term on good runs, the coin transfer (σ injective, Φ_ext, W_eq_bw, sum_bw_comp) gives exactly P0063's slot-array law, and sum_expLoss_le and memBits_mach_le say what they claim. The only defect was the overclaiming '=' in the title and docstring (my A3/A4), which the revision replaced with the exact inequality. All scope caveats are now stated: K-query, clock not counted, lev a + 1 ≤ Lt needed for a non-trivial bound.
- Reviewer B: accept — The Lean statements are correct and faithful. sum_expLoss_le bounds the K-query pool machine's expected loss by 1 + E_bw2[Ψ] under exactly P0063's slot-array law (via the injective coin relabelling σ). memBits_mach_le gives the state bound. All issues were wording or scope; they are fixed in the title and docstring, and no Lean statement needed to change.
- Reviewer C: accept — The Lean statements are correct and mean what the revised title and docstring say: an upper bound 1 + E_ω[Ψ] under P0063's slot-array law, a per-day Hedge identity on good runs, and a state-set memory bound for a time-dependent K-query machine. Every issue was wording or scope and was fixed by the revision. No evidence of a defect stands.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands