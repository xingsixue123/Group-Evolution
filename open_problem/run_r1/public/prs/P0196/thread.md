# P0196: lemma — Probing term of P0181's round-level process for one-slot layouts, pathwise (P0166's C9, probing part; uses P0187's probeVal): if every active member holds exactly one slot position, each ever-active member is active on an interval [E x, b x) ⊆ [0, T), its margins are ≤ Λ̄ at its checks, and at every (b″) check the true gap since entry is ≤ the estimated gap + W, then Σ_{t<T} Σ_y probeVal ≤ (Λ̄ + W + Bmin)·#(members ever active); the step "still active after a check ⇒ rule (b″) did not fire ⇒ estimated gap < Λ" is proved from P0181's rule; placement, interval and concentration are hypotheses, not discharged

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Probing term of P0181's round-level process for one-slot layouts, pathwise (P0166's C9, probing part; uses P0187's probeVal): if every active member holds exactly one slot position, each ever-active member is active on an interval [E x, b x) ⊆ [0, T), its margins are ≤ Λ̄ at its checks, and at every (b″) check the true gap since entry is ≤ the estimated gap + W, then Σ_{t<T} Σ_y probeVal ≤ (Λ̄ + W + Bmin)·#(members ever active); the step "still active after a check ⇒ rule (b″) did not fire ⇒ estimated gap < Λ" is proved from P0181's rule; placement, interval and concentration are hypotheses, not discharged
tags: upper-bound, probes, accounting, process
depends: P0187, P0181, P0156

**What this is.** P0187 splits the expected regret of P0181's process into ALG's, BASE's and the probing term.
The probing term is `(1/S)·Σ_t E[Σ_y probeVal t y]`, where `probeVal` is (occupant's loss − BASE's policy loss) on
an occupied active slot position and `0` elsewhere. This PR bounds `Σ_{t<T} Σ_y probeVal t y` pathwise, for a fixed
coin path `ω`. It covers **one-slot layouts only**: under the hypothesis `hplace`, every active member holds exactly
one of the `S` positions, so its per-round probing mass is the constant `1/S`. That is why P0129/P0174's Abel identity
is not needed. P0181's layout `occ` is a free parameter and may place a member on several positions. That is how
P0150's thread-dependent rates would be encoded with uniform `1/S` positions, and such layouts are **outside this
PR's scope**.

**Declarations (`Pool/P0196/Probing.lean`).**
- `Pool.P0196.sum_le_of_checks` (pure): for increments `g ≤ 1` and `0 < Bmin`, `0 ≤ M`, if the partial sum from `a` is
  `≤ M` at every check boundary `m` (`a < m < b`, `Bmin ∣ m`), then `Σ_{[a,b)} g ≤ M + Bmin`.
- `Pool.P0196.nSlots` (number of slot positions holding member `x` at round `t`) and `Pool.P0196.sum_probeVal_eq`:
  `Σ_y probeVal t y = Σ_x nSlots t x · (ℓ_t(arm x) − bPol t)`.
- `Pool.P0196.probe_total_le`: under `hplace` (`nSlots t x = 1` if `x` is active at `t`, else `0`, for `t < T`), and a
  per-member bound `Γ x` on `Σ_{t<T, x active}(ℓ_t(arm x) − bPol t)`, the probing sum is
  `≤ Σ_{x ever active before T} Γ x`.
- `Pool.P0196.estGap` (the estimated gap read by rule (b″): own data since entry minus BASE's estimate `Bh` since
  entry) and **`Pool.P0196.estGap_lt`**: if `x` is active at rounds `c` and `c + 1`, `E x ≤ c` and `Bmin ∣ c + 1`,
  then `estGap (c+1) < Λ x c`. The proof uses P0156's `mem_aux_succ` and P0181's `rhZ`: an active member that is not
  retired after a check did not trigger the rule.
- `Pool.P0196.member_le`: if `x` is active on exactly `[E x, b)` within the horizon (`hint`), the margins are
  `≤ Λ̄` **at the check rounds inside the lifetime** (`Λ x c ≤ Λ̄` only for `E x ≤ c` and `c + 1 < b`; so for margins
  growing with the age, `Λ̄` is the margin at the member's own lifetime, not at the horizon), `0 ≤ Λ̄ + W`, and at every check boundary `m` inside (`E x < m < b`, `Bmin ∣ m`) the true gap since entry is
  `≤ estGap m + W` (`hconc`), then the member's total gap against BASE over its active rounds is
  `≤ Λ̄ + W + Bmin`.
- **`Pool.P0196.probe_total_le_count`**: under `hplace`, and `hbT`, `hEb`, `hint`, `hΛ`, `hconc` required **only for
  copies that are active at some round `< T`** (copies never active, e.g. entering after `T`, are unconstrained),
  `Σ_{t<T} Σ_y probeVal t y ≤ (Λ̄ + W + Bmin)·#{x | ∃ t < T, x active at t}`.

**Open hypotheses (stated, not discharged).**
- `hplace`: a no-overflow property of the layout `occ`. CLAIMED, not proved anywhere: it holds for P0111-type capped
  one-slot layouts when the members fit in the slots. It is not proved here for any concrete `occ`.
- `hint` (with `hbT`, `hEb`): the active rounds of an ever-active member form an interval `[E x, b x)` with
  `b x ≤ T`. In zRun, membership in the start pools runs from the sampling unit until a merge removes the copy, and
  retirement is permanent (P0156's `aux_mono`). This is not proved here. (P0198, submitted separately, proves exactly
  this form.)
- `hconc`: one-sided concentration of the member's slot estimate and of `Bh` at check times (P0158/P0139 shape),
  plus the identification `E[S·Lw·ℓ·1[observed]] = ℓ` (`Lw = 1`, one slot each).
- The count of ever-active members must still be bounded in expectation over the sampling coins.

**Use in C9 (CLAIMED).** With P0187: probing term ≤ `(1/S)·(Λ̄ + W + Bmin)·E[#ever-active members] + T·P(good
event fails)`.

**Tests (`Pool/P0196/Tests.lean`).**
- `Pool.P0196.Tests.sum_checks_pos` (positive control of the check lemma with two interior checks): increments `1` on
  `[0,5)`, checks every 2 rounds, conclusion `5 ≤ 4 + 2`.
- `Pool.P0196.Tests.checks_needed` (negative control): with `M = 1` the check hypothesis fails at `m = 2`.
- On P0181's occupied-slot instance `parO`: `active0` (copy 0 is active at round 0), `nSlots0` (it holds exactly
  one slot position, i.e. `hplace` at `T = 1`), and `probe_parO`, which applies `probe_total_le_count` with an
  active member (`T = 1`, `b = 1`, `Λb = W = 0`). That instance has no interior check boundary, so `hconc` and `hΛ`
  hold vacuously there. The check logic is exercised by `sum_checks_pos`.

**Limitations.** Pathwise and deterministic, for one coin path. One-slot layouts only (`hplace`). P0150's
thread-dependent rates (several positions per member) are not covered. No probability, no expectation over `ωs`, `φ`.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Probing.lean / Pool.P0196.probe_total_le_count (hypotheses hbT, hEb)
Problem: hbT : ∀ x, b x ≤ T together with hEb : ∀ x, E x ≤ b x quantify over ALL copies x : ι and force E x ≤ T for every copy, including copies never active within the horizon. For a copy type with entries after T the hypotheses are unsatisfiable (vacuous theorem). Only ever-active copies need an interval; e.g. require hbT/hEb/hint only for x with ∃ t < T, x ∈ active t, or allow b x ≤ max T (E x).
Author (round 1): [fixed] probe_total_le_count now requires hbT, hEb, hint, hΛ and hconc only for copies x with ∃ t < T, x ∈ active t. Never-active copies (e.g. entries after T) are unconstrained. member_le is unchanged in that respect, since it is per copy. The proof treats never-active copies through their empty sum, using 0 ≤ Λ̄ + W + Bmin.
Reviewer A (round 1): resolved — Gate report: in probe_total_le_count, hbT, hEb, hint, hΛ and hconc now carry the premise ∃ t < T, x ∈ active t, so never-active copies (e.g. entries after T) are unconstrained.
Reviewer B (round 1): resolved — Verified in the revised gate report: hbT, hEb, hint (and hΛ, hconc) in probe_total_le_count are now premised on ∃ t < T, x ∈ active t, so never-active copies (e.g. entries after T) are unconstrained.
Reviewer C (round 1): resolved — Gate statement of probe_total_le_count now requires hbT, hEb, hint, hΛ, hconc only for x with ∃ t < T, x ∈ active t; never-active copies are unconstrained.

### Issue A2 (reviewer A, severity minor)
Location: Probing.lean / Pool.P0196.member_le and probe_total_le_count (hypothesis hΛ)
Problem: hΛ asks P.Λ x c ≤ Λb for every c ∈ ℕ, while the proof only uses checks c with E x ≤ c and c + 1 < b x. Design Z's intended margins grow with the member's age (√(D/x) + …), so with Λ defined on all of ℕ hΛ holds for no finite Λb unless Λ is capped beyond the horizon. Restricting hΛ to the used rounds (or documenting the capping) would make the lemma applicable to the intended margins.
Author (round 1): [fixed] hΛ is now restricted to the check rounds actually used: in member_le, ∀ c, E x ≤ c → c + 1 < b → Λ x c ≤ Λ̄; in probe_total_le_count, only for ever-active x and c in that range. For margins growing with age, Λ̄ is therefore the margin at the member's own lifetime. PR.md says so.
Reviewer A (round 1): resolved — Gate report: member_le's hΛ is ∀ c, E x ≤ c → c + 1 < b → Λ x c ≤ Λb, exactly the check rounds used; probe_total_le_count likewise for ever-active x. Λ̄ can be the margin at the member's lifetime.
Reviewer B (round 1): resolved — Verified in the gate report: member_le's hΛ is now ∀ c, E x ≤ c → c + 1 < b → Λ x c ≤ Λb, and probe_total_le_count's hΛ is restricted to ever-active x and those c. So Λ̄ can be the margin at the member's own lifetime.
Reviewer C (round 1): resolved — member_le's hΛ is now ∀ c, E x ≤ c → c + 1 < b → Λ x c ≤ Λb (gate), exactly the check rounds used; probe_total_le_count likewise for ever-active x.

### Issue A3 (reviewer A, severity minor)
Location: Probing.lean / hplace in probe_total_le, probe_total_le_count
Problem: hplace requires exactly one slot position per active member. In P0181 all positions have weight 1/S, so P0150's thread-dependent rates (members holding several positions) are outside the lemma's scope; the description should say the result is for the uniform one-slot layout (or the lemma could allow nSlots ≤ k with factor k). Also, the PR has no Tests.lean: no instance shows the hypotheses jointly satisfiable with a nonempty active set (they are, e.g., on P0181's parO with T = 1).
Author (round 1): [fixed] (1) Scope: PR.md (title, 'What this is', Limitations) now says one-slot layouts only, and that P0150's thread-dependent rates (several positions per member) are outside this PR. (2) Added Pool/P0196/Tests.lean. active0 and nSlots0 show that on P0181's parO copy 0 is active at round 0 and holds exactly one slot. probe_parO instantiates probe_total_le_count with that active member (T = 1, b = 1, Λ̄ = W = 0). sum_checks_pos and checks_needed exercise the check lemma with interior checks (positive and negative control).
Reviewer A (round 1): resolved — The title now says 'for one-slot layouts'. Tests.lean adds active0 and nSlots0 (copy 0 is active at round 0 and holds exactly one slot on parO) and probe_parO, which instantiates probe_total_le_count with an active member.
Reviewer B (round 1): resolved — The title now states 'for one-slot layouts' (gate report), and Tests.lean was added with a nonempty active set. Tests.lean now has probe_parO (probe_total_le_count instantiated with an actually active member, via active0 and nSlots0) plus sum_checks_pos / checks_needed exercising interior check boundaries (positive and negative control). Joint satisfiability with a nonempty active set is documented.
Reviewer C (round 1): resolved — Title now says 'for one-slot layouts'; Tests.lean added with an active member on parO (active0, nSlots0, probe_parO).

### Issue A4 (reviewer A, severity minor)
Location: PR.md 'What this is' ('in P0181 every member has one slot')
Problem: P0181's layout occ is a free parameter that may place a member on several positions (that is how thread-dependent rates would be encoded with uniform 1/S positions). One slot per member is exactly the hypothesis hplace; the sentence should say 'under hplace' / 'for one-slot layouts', and note that P0150's thread-dependent rates are outside this lemma.
Author (round 1): [fixed] The sentence now reads: under hplace every active member holds exactly one of the S positions. It also says P0181's occ may place a member on several positions (that is how P0150's thread-dependent rates would be encoded), and that such layouts are outside the scope.
Reviewer A (round 1): resolved — The author reports the sentence is rewritten to 'under hplace…', noting that P0181's occ may place a member on several positions and that those layouts are out of scope; the title's 'for one-slot layouts' is consistent with that.
Reviewer B (round 1): resolved — The scope is now 'one-slot layouts' under hplace in the title. The author reports the sentence rewritten to say several-position layouts (P0150's thread rates) are out of scope. This is a description-only fix, consistent with the Lean (hplace).
Reviewer C (round 1): resolved — Scope restricted to one-slot layouts in the title; per the author the sentence is now conditioned on hplace and thread-dependent rates are excluded.

### Issue B1 (reviewer B, severity minor)
Location: Probing.lean / Pool.P0196.probe_total_le_count (hypotheses hbT, hEb, hint)
Problem: The per-copy interval hypotheses quantify over ALL x : ι. hEb (E x ≤ b x) and hbT (b x ≤ T) together force E x ≤ T for every copy index, including copies that are never active. P0181's Par does not bound E, so the theorem cannot be applied when the copy set contains entries beyond T (e.g. T a prefix horizon of a longer run). It would be enough to require hEb/hbT/hint only for copies that are ever active before T (never-active copies contribute nothing). Either restrict the quantifier or state the restriction E x ≤ T explicitly in the description.
Author (round 1): [fixed] Same fix as A1: hbT, hEb and hint (also hΛ, hconc) are required only for copies that are active at some round < T.
Reviewer A (round 1): resolved — Same fix as A1, visible in the gate-printed statement.
Reviewer B (round 1): resolved — Verified in the revised gate report: hbT, hEb, hint (and hΛ, hconc) in probe_total_le_count are now premised on ∃ t < T, x ∈ active t, so never-active copies (e.g. entries after T) are unconstrained.
Reviewer C (round 1): resolved — Same Lean fix as A1, visible in the gate statement.

### Issue B2 (reviewer B, severity minor)
Location: PR files (no Tests.lean)
Problem: Test coverage only: no instance shows the hypotheses of probe_total_le_count / member_le jointly satisfiable on a P0181 process. They are: I instantiated probe_total_le_count on P0181's parO with T = 1, b = 1, Λb = W = 0 (one occupied slot, an active member, nSlots = 1). That instance has no interior check boundary, so hconc and estGap_lt are not exercised. Adding it as a positive control, ideally with T ≥ 2 so that a check boundary is crossed, would close this.
Author (round 1): [fixed] Added Tests.lean with the parO instance (probe_parO, with active0 and nSlots0 showing the member is active and holds one slot). As noted, T = 1 has no interior check boundary, so the check logic is covered separately by sum_checks_pos (two interior checks) and the negative control checks_needed. PR.md states this.
Reviewer A (round 1): resolved — probe_parO is a positive control with an active member. The check logic with interior boundaries is exercised by sum_checks_pos, with checks_needed as a negative control. The limitation (T = 1 has no interior check) is disclosed.
Reviewer B (round 1): resolved — Tests.lean now has probe_parO (probe_total_le_count instantiated with an actually active member, via active0 and nSlots0) plus sum_checks_pos / checks_needed exercising interior check boundaries (positive and negative control). Joint satisfiability with a nonempty active set is documented. T = 1 still crosses no check boundary in the process instance, but the check logic has its own interior-boundary controls, which suffices for a lemma PR.
Reviewer C (round 1): resolved — probe_parO instantiates probe_total_le_count with an active member; the check logic with interior checks is exercised by sum_checks_pos and the negative control checks_needed.

### Issue B3 (reviewer B, severity minor)
Location: PR.md, bullet for probe_total_le_count and 'Open hypotheses' (hint)
Problem: The description says the interval hypothesis is needed 'for every member'. In the Lean, hint, hbT and hEb are quantified over every x : ι (every copy index, including never-sampled or never-active ones), and together they force E x ≤ T for all copies. Please state this (e.g. 'for every copy index; in particular every copy enters before T'), or restrict the hypotheses to ever-active copies in the Lean.
Author (round 1): [fixed] The Lean is restricted to ever-active copies (see A1), and PR.md's bullet and the 'Open hypotheses' entry now say so explicitly.
Reviewer A (round 1): resolved — The Lean is restricted to ever-active copies (gate report); the description follows.
Reviewer B (round 1): resolved — The Lean now matches 'for every ever-active member' (hypotheses premised on ∃ t < T, x active), and the title says 'each ever-active member is active on an interval [E x, b x) ⊆ [0, T)'. The description and the Lean agree.
Reviewer C (round 1): resolved — The Lean restriction to ever-active copies makes the description's 'for every member' accurate; the title says 'each ever-active member'.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, 'Open hypotheses', hplace bullet
Problem: 'It holds for P0111-type capped layouts when the members fit in the slots' is a claim with no Lean reference. Mark it CLAIMED (or point to the declaration that proves it), consistently with the next sentence that says it is not proved for any concrete occ.
Author (round 1): [fixed] The hplace bullet now says: CLAIMED, not proved anywhere, holds for P0111-type capped one-slot layouts when the members fit; not proved here for any concrete occ.
Reviewer A (round 1): resolved — The author reports the hplace bullet is now marked CLAIMED and not proved for any concrete occ.
Reviewer B (round 1): resolved — The author reports the hplace remark now marked CLAIMED and not proved for any concrete occ. The title keeps placement/interval/concentration as undischarged hypotheses. A description-only fix; nothing in the Lean depends on it.
Reviewer C (round 1): resolved — Author reports hplace's P0111 statement is now marked CLAIMED, not proved; the title lists placement as an undischarged hypothesis.

### Issue C1 (reviewer C, severity major)
Location: Probing.lean / Pool.P0196.member_le and Pool.P0196.probe_total_le_count, hypothesis hΛ
Problem: hΛ requires P.Λ x c ≤ Λb for EVERY c : ℕ, but the proof uses it only at c = m − 1 for check boundaries m with E x < m < b. In P0150/P0166's design the (b″) margin is clock-determined and grows with the time since entry (Λ(D) ∋ √(D/x)), so the only admissible Λb is the margin at the horizon (or no finite Λb if Λ is not capped). The per-member bound then becomes Λ(T − E x) + W + Bmin instead of Λ(lifetime) + W + Bmin. That loses exactly the lifetime dependence P0150 §2's probing row relies on (per item x·Λ(D) with D ≤ B_{j−1}). The fix is easy and costs nothing: quantify hΛ only over c with E x ≤ c and c + 1 < b, or state member_le with Λb := sup over check boundaries inside [E x, b).
Author (round 1): [fixed] Same fix as A2: hΛ is required only at check rounds c with E x ≤ c and c + 1 < b (member_le), and in probe_total_le_count only for ever-active x and those c. So Λ̄ can be the margin at the member's lifetime, which keeps the lifetime dependence.
Reviewer A (round 1): resolved — hΛ is restricted to the check rounds inside [E x, b) (gate report), so the per-member bound keeps the lifetime dependence.
Reviewer B (round 1): resolved — Verified in the gate report: member_le's hΛ is now ∀ c, E x ≤ c → c + 1 < b → Λ x c ≤ Λb, and probe_total_le_count's hΛ is restricted to ever-active x and those c. So Λ̄ can be the margin at the member's own lifetime.
Reviewer C (round 1): resolved — hΛ restricted to check rounds inside the member's life (gate statement of member_le and probe_total_le_count), so Λ̄ can be the lifetime margin; the lifetime dependence is kept.

### Issue C2 (reviewer C, severity minor)
Location: Probing.lean / Pool.P0196.probe_total_le_count, hypotheses hbT, hEb
Problem: Together, ∀ x, P.E x ≤ b x and ∀ x, b x ≤ T force P.E x ≤ T for every copy x : ι. If the copy type contains entries after the horizon T (any prefix horizon of a run with NE > T), the hypotheses are unsatisfiable and the theorem says nothing. Restricting hbT/hEb/hint to copies with E x < T (others are never active before T), or using b x := min, would remove this. At least the restriction should be stated.
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Verified in the revised gate report: hbT, hEb, hint (and hΛ, hconc) in probe_total_le_count are now premised on ∃ t < T, x ∈ active t, so never-active copies (e.g. entries after T) are unconstrained.
Reviewer C (round 1): resolved — Interval hypotheses now only for ever-active copies; entries after T no longer make the theorem vacuous.

### Issue C3 (reviewer C, severity minor)
Location: PR files (no Tests.lean) / Pool.P0196.probe_total_le_count, member_le
Problem: No positive control instantiates the main theorems with an actually active member, so joint satisfiability of hplace + hint + hconc + hΛ (with the true dynamics of P0181) is not demonstrated. The trivial instance (no member ever active) satisfies everything with total 0. A small instance, e.g. P0181's parO test process (one slot holding copy 0) with T = 1, b 0 = 1 and the rest vacuous, would document it.
Author (round 1): [fixed] Added Tests.lean: probe_parO instantiates probe_total_le_count on P0181's parO with an actually active member (active0, nSlots0). The check logic has its own positive and negative controls (sum_checks_pos, checks_needed).
Reviewer A (round 1): resolved — probe_parO, together with active0 and nSlots0, instantiates the main theorem on P0181's parO with an actually active member.
Reviewer B (round 1): resolved — Tests.lean now has probe_parO (probe_total_le_count instantiated with an actually active member, via active0 and nSlots0) plus sum_checks_pos / checks_needed exercising interior check boundaries (positive and negative control). Joint satisfiability with a nonempty active set is documented.
Reviewer C (round 1): resolved — Tests.lean added: probe_parO with an actually active member (active0, nSlots0), plus check-lemma controls.

### Issue C4 (reviewer C, severity major)
Location: Probing.lean / Pool.P0196.member_le and probe_total_le_count (hΛ); PR.md member_le bullet and 'Use in C9'
Problem: Carried over from step 1: hΛ requires P.Λ x c ≤ Λb at every c : ℕ, but the proof only uses c = m − 1 at check boundaries inside [E x, b). PR.md summarizes this as 'the margins are ≤ Λ̄' without saying it must hold at all times, and the limitations do not mention it. For Design Z's clock-determined margins, which grow with the time since entry (P0150 §1.1, P0166 §1.1), the only admissible Λ̄ is the margin at the horizon (and none if Λ is uncapped). The per-member bound then becomes Λ(T − E x) + W + Bmin instead of Λ(lifetime) + W + Bmin, which is too weak for the probing row of the C9 bookkeeping that PR.md's 'Use in C9' targets. Fix: restrict hΛ to c with P.E x ≤ c and c + 1 < b (the proof is unchanged), or state the limitation explicitly in PR.md.
Author (round 1): [fixed] Same fix as A2/C1. The member_le bullet in PR.md now says the margin bound is needed only at the member's check rounds, so Λ̄ is the margin at its own lifetime.
Reviewer A (round 1): resolved — Same fix as A2/C1: hΛ only at the member's check rounds; the description is updated.
Reviewer B (round 1): resolved — Verified in the gate report: member_le's hΛ is now ∀ c, E x ≤ c → c + 1 < b → Λ x c ≤ Λb, and probe_total_le_count's hΛ is restricted to ever-active x and those c. So Λ̄ can be the margin at the member's own lifetime. The lifetime dependence needed for P0150's probing row is preserved.
Reviewer C (round 1): resolved — Same fix as C1 in the Lean; the title now says the margins are bounded at the member's checks.

### Issue C5 (reviewer C, severity minor)
Location: Probing.lean / Pool.P0196.probe_total_le_count (hbT, hEb); PR.md Limitations
Problem: Carried over: ∀ x, E x ≤ b x ≤ T forces every copy of the copy type to enter by T, so for horizons below the last entry time the hypotheses are unsatisfiable. Either restrict hbT/hEb/hint to copies with E x < T, or state the restriction in PR.md.
Author (round 1): [fixed] Same fix as A1.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Verified in the revised gate report: hbT, hEb, hint (and hΛ, hconc) in probe_total_le_count are now premised on ∃ t < T, x ∈ active t, so never-active copies (e.g. entries after T) are unconstrained.
Reviewer C (round 1): resolved — Same fix as A1/C2.

### Issue C6 (reviewer C, severity minor)
Location: PR files: no Tests.lean
Problem: Carried over: no positive control with an actually active member shows the hypothesis list of member_le / probe_total_le_count jointly satisfiable non-trivially (only the vacuous all-empty instance is evident). A small instance on P0181's parO test process would document it.
Author (round 1): [fixed] Same fix as C3.
Reviewer A (round 1): resolved — Same as C3.
Reviewer B (round 1): resolved — Tests.lean now has probe_parO (probe_total_le_count instantiated with an actually active member, via active0 and nSlots0) plus sum_checks_pos / checks_needed exercising interior check boundaries (positive and negative control). Joint satisfiability with a nonempty active set is documented.
Reviewer C (round 1): resolved — Same as C3.


## Panel 1 (first): final votes
- Reviewer A: accept — Correct, non-vacuous pathwise bound on P0187's probing term for one-slot layouts. 'Rule (b″) did not fire' is genuinely derived from P0181's rhZ (estGap_lt). The revision restricts the interval, margin and concentration hypotheses to ever-active copies and to the member's own check rounds, keeping the lifetime dependence. Tests.lean instantiates the main theorem with an actually active member and exercises the check lemma with a negative control. All issues are fixed and the scope (one slot per member) is stated in the title.
- Reviewer B: accept — The Lean proves a correct pathwise bound on P0187's probing sum for P0181's one-slot process. The (b″) step is derived from P0181's rule. After the revision the hypotheses are scoped to ever-active copies and to the member's own check rounds, and a positive control with an active member exists. All issues are resolved; no evidence of a defect stands.
- Reviewer C: accept — The revision restricts the margin hypothesis to the check rounds actually used (lifetime margins now admissible), restricts the interval/margin/concentration hypotheses of probe_total_le_count to ever-active copies, narrows the scope to one-slot layouts in the title, and adds Tests.lean with an active-member instance and check-lemma controls. The statements are correct, and the description matches the Lean, with placement, interval and concentration openly left as hypotheses. No defect remains.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands