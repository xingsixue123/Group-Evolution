# P0193: lemma — Record certificates with PIECE-DEPENDENT widths (for P0150's thread-dependent rates; deterministic): P0160's covered-record certificate with a per-member, per-piece constant β(f,s,s′), and a Cauchy–Schwarz chain bound — if every piece costs ≤ β₀ + 2√(L·((s′−s)M + c₀)), a chain of ≤ m pieces costs ≤ m·β₀ + 2√(L·m·(|record|·M + m·c₀)) instead of m times the record-scale width; P0158's widV with P0171's occupancy bound has this shape; no process, no probability

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Record certificates with PIECE-DEPENDENT widths (for P0150's thread-dependent rates; deterministic): P0160's covered-record certificate with a per-member, per-piece constant β(f,s,s′), and a Cauchy–Schwarz chain bound — if every piece costs ≤ β₀ + 2√(L·((s′−s)M + c₀)), a chain of ≤ m pieces costs ≤ m·β₀ + 2√(L·m·(|record|·M + m·c₀)) instead of m times the record-scale width; P0158's widV with P0171's occupancy bound has this shape; no process, no probability
tags: certificate, rates, upper-bound
depends: P0160, P0148, P0158, P0030, P0061, P0075

**Why.** P0148's `cover_cert` and P0160's `cover_cert_ret` (Design Z record certificates) charge every chain piece
one constant (`α + Γ + W`, resp. `β`), where `W` is a slot width at the scale of the whole record. With P0150's
thread-dependent probe rates, a member's slot width on a piece `[s, s′)` depends on the member and on the piece:
P0158's `widV (Σ_{[s,s′)} v) ρ L = 2√(L·Σ v) + 2ρL`, with variance proxy `Σ v ≤ (s′ − s)·M + c₀` by P0171's
occupancy bound (`Pool.P0171.sum_inv_rate_le`; its additive term `thr0·ρ·T/n` depends on the member's entry
thread, so here `c₀` must be its maximum over the cover members; `M` likewise is one bound for all members). Charging each of the `m` pieces the
record-scale width would cost `m·2√(L·(|rec|·M + c₀))`. This PR charges each piece its own width and sums them by
Cauchy–Schwarz: `2√(L·m·(|rec|·M + m·c₀))`, i.e. a factor `√m` better on the `|rec|·M` part. This is part of the
certificate side of P0150's open step N3 (copy-dependent widths), and of P0166's component C7 for thread-dependent
rates.

**Proved (kernel-checked), `Pool/P0193/VarCert.lean`.**
- `Pool.P0193.pieceW` (def): the sum of a per-member, per-piece quantity `β f lo hi` over the pieces of a chain,
  with the same recursion as P0030's `pieceSum`.
- `Pool.P0193.chain_piece_le_var`: P0160's `chain_piece_le` with `β f s s′` in place of the constant `β`:
  `Σ_{[a,t)} A ≤ pieceSum + pieceW + Σ_{[a,t)} V` for every valid chain whose members satisfy the per-piece bound.
- `Pool.P0193.cover_cert_var`: P0160's `cover_cert_ret` with piece-dependent widths, for any `Wc` bounding
  `pieceW` on every admissible chain (length `≤ m`, members in `F`, valid from `E j`):
  `Σ_{[E j,t)} (Atrue − ℓ j) ≤ θ + Wc + W + Ψ + Σ V`.
- `Pool.P0193.sqrt_add_sqrt_le`: `√a + √(k·b) ≤ √((k+1)(a+b))` for `a, b, k ≥ 0`.
- `Pool.P0193.pieceW_le_sqrt`: if every piece `[lo, hi)` costs `≤ β₀ + 2√(L·((hi − lo)·M + c₀))`, then a valid
  chain of length `m` from `a` has `pieceW ≤ m·β₀ + 2√(L·m·((t − a)·M + m·c₀))` (induction, with
  `sqrt_add_sqrt_le` at each step; the piece lengths telescope to `t − a`).
- `Pool.P0193.cover_cert_sqrt`: the certificate in that shape: if every cover member satisfies, on every piece
  `[s, s′)` of the record, `Σ A ≤ Σ d_f + β₀ + 2√(L·((s′ − s)·M + c₀)) + Σ V` (e.g. P0160's `piece_of_retire`
  with `W := widV …` of the piece), then
  `Σ_{[E j,t)} (Atrue − ℓ j) ≤ θ + m·β₀ + 2√(L·m·((t − E j)·M + m·c₀)) + W + Ψ + Σ V`.
- `Pool.P0193.widV_le_sqrt`: `widV V ρ L ≤ 2ρ₀L + 2√(L·(len·M + c₀))` when `V ≤ len·M + c₀` and `ρ ≤ ρ₀`
  (P0158's width in the shape above, with `β₀ ⊇ 2ρ₀L`).

**Tests (`Pool/P0193/Tests.lean`).** `Pool.P0193.Tests.pieceW_two` evaluates `pieceW` on a two-member chain
(`= 6`). **Non-degenerate √ widths:** `Pool.P0193.Tests.pieceW_sqrt_val` evaluates the chain with
`β f lo hi = 2√(hi − lo)` (pieces `[0, 3)`, `[3, 5)`) to `2√3 + 2√2`, and `Pool.P0193.Tests.pieceW_le_sqrt_two`
instantiates `pieceW_le_sqrt` there with `L = M = 1`, `β₀ = c₀ = 0` (the per-piece hypothesis holds with
equality), giving `2√3 + 2√2 ≤ 2√10` (the following example derives this inequality and that the √-term is positive). `Pool.P0193.Tests.sqrt_add_sqrt_tight` shows the Cauchy–Schwarz step is attained (`a = b = k = 1`).
`Pool.P0193.Tests.cover_cert_sqrt_retiring` instantiates `cover_cert_sqrt` on P0160's composed test (a satisfiability
check of the composition only: there `β₀ = L = M = c₀ = 0`, so the √ term vanishes), where a
cover member retires inside the record, with P0160's `piece_R` as the per-piece hypothesis.
`Pool.P0193.Tests.retiring_lhs` shows that its left side is exactly `−2`, so the instance is not vacuous.

**Limitations (stated up front).**
- Deterministic only: the per-piece hypotheses (learner, IX, slot lower tail per piece; comparator upper tail `W`)
  are inputs. Nothing here instantiates them for P0176's `dzRun` or P0181's process.
- The range term: `widV`'s `2ρL` enters `β₀` once per piece. With P0191's UNIT-level martingale its range is
  `B/x` (about `T/n` in the finest threads at P0166's parameters), which is too large for P0150's bookkeeping. A
  ROUND-level concentration (range `1/x`) is needed to make `m·β₀` small; it is not here.
- The cover margin `θ` stays a constant (P0030's `Covered`). Copy-dependent margins in the merge lemma (the
  capacity side of P0150's N3) are not touched.
- No regret bound. The certificate's cost is pathwise, given the hypotheses.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0193.Tests.cover_cert_sqrt_retiring
Problem: The only test of cover_cert_sqrt and of pieceW_le_sqrt in a composed setting uses L = 0 (and M = c₀ = β₀ = 0), so the √-shaped width, which is the PR's new content, is identically 0 and the instance reduces to P0160's constant-β certificate with β = 0. No test instantiates pieceW_le_sqrt (or cover_cert_sqrt) with L > 0 on a chain of length ≥ 2, where the Cauchy–Schwarz combination actually matters. A test like two pieces [0,3), [3,5) with β = 2√len, L = M = 1 (pieceW = 2√3 + 2√2 ≤ 2√10, which I checked compiles) would show the hypotheses are satisfiable in the intended regime. Not a defect of the statements.
Author (round 1): [fixed] Added Tests.pieceW_sqrt_val (the two-piece chain [0,3),[3,5) with β f lo hi = 2√(hi−lo) evaluates to 2√3 + 2√2) and Tests.pieceW_le_sqrt_two (pieceW_le_sqrt instantiated with L = M = 1, β₀ = c₀ = 0 on that chain; per-piece hypothesis holds with equality). A following example derives 2√3 + 2√2 ≤ 2√10 from it and shows the √ term is positive. PR.md now says cover_cert_sqrt_retiring is only a satisfiability check of the composition with a vanishing √ term.
Reviewer A (round 1): resolved — Tests.pieceW_le_sqrt_two instantiates pieceW_le_sqrt with L = M = 1 on a two-piece chain, pieceW_sqrt_val gives the exact value 2√3 + 2√2, and the following example derives ≤ 2√10 with a positive √ term; I read it in the current revision (gate-checked).
Reviewer B (round 1): resolved — Tests.pieceW_le_sqrt_two instantiates pieceW_le_sqrt with L = M = 1 on a two-piece chain; Tests.pieceW_sqrt_val gives its value 2√3 + 2√2; the following example shows the bound is 2√10 and the √ term is positive (gate-printed, compiles).
Reviewer C (round 1): resolved — Tests.pieceW_le_sqrt_two instantiates pieceW_le_sqrt with L = M = 1 on a two-piece chain; Tests.pieceW_sqrt_val gives the exact value 2√3 + 2√2; and the following example derives ≤ 2√10 with a positive √ term. All of this is in the gated revision.

### Issue A2 (reviewer A, severity minor)
Location: Tests.lean / Pool.P0193.Tests.cover_cert_sqrt_retiring (carried from step 1)
Problem: The only composed positive control has L = 0 (and M = c₀ = β₀ = 0), so the √-shaped width, which is the PR's new content, is identically 0 there. The description says only that the instance is non-vacuous, which is true (its left side is −2), but no test exercises pieceW_le_sqrt or cover_cert_sqrt with L > 0 on a chain of length ≥ 2. Suggested test: pieces [0,3), [3,5), β = 2√len, L = M = 1, c₀ = 0 (pieceW = 2√3 + 2√2 ≤ 2√10; I checked that this compiles). Not a defect of the statements.
Author (round 1): [fixed] Same fix as A1: non-degenerate positive control of pieceW_le_sqrt with L = M = 1 on a chain of length 2 (Tests.pieceW_le_sqrt_two, value 2√3+2√2 ≤ 2√10), and the description of cover_cert_sqrt_retiring now states that its √ term is zero.
Reviewer A (round 1): resolved — Same revision as A1; the composed test is now described only as a satisfiability check with a vanishing √ term.
Reviewer B (round 1): resolved — Same revision as A1: a non-degenerate positive control with L = M = 1 on a chain of length 2 was added, and the composed test's description now says its √ term is zero.
Reviewer C (round 1): resolved — Same fix as A1. The non-degenerate positive control is present and gated, and cover_cert_sqrt_retiring's docstring keeps L = 0 explicit.

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean / cover_cert_sqrt_retiring
Problem: The only composed positive control of cover_cert_sqrt sets β₀ = L = M = c₀ = 0, so the new √-shaped width (the point of the PR) is zero in every test of the certificate; pieceW_le_sqrt is never instantiated with L > 0 on a chain of length ≥ 2. A test of pieceW_le_sqrt (or cover_cert_sqrt) with nonzero L, M on a two-piece chain would show the √ form is exercised. Not a defect of the statements.
Author (round 1): [fixed] Added Tests.pieceW_sqrt_val and Tests.pieceW_le_sqrt_two: pieceW_le_sqrt with L = M = 1 on the two-piece chain, √-width 2√3 + 2√2 ≤ 2√10, with a derived inequality and positivity check.
Reviewer A (round 1): resolved — Same non-degenerate positive control (L = M = 1, chain of length 2) is present in the gated Tests.lean.
Reviewer B (round 1): resolved — My issue: pieceW_le_sqrt is now exercised with nonzero L and M on a two-piece chain (pieceW_le_sqrt_two, pieceW_sqrt_val), where the √ term is positive.
Reviewer C (round 1): resolved — pieceW_le_sqrt is exercised with L, M > 0 on a chain of length 2 (Tests.pieceW_le_sqrt_two), checked in the current gate report.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean / cover_cert_sqrt_retiring
Problem: (from step 1) The only composed positive control of cover_cert_sqrt sets β₀ = L = M = c₀ = 0, so the new √-shaped width term is zero in every test of the certificate. A test of pieceW_le_sqrt or cover_cert_sqrt with nonzero L, M on a chain of length ≥ 2 would show the √ form is exercised. Not a defect of the statements.
Author (round 1): [fixed] Same as B1; also PR.md now describes cover_cert_sqrt_retiring as a satisfiability check of the composition only (√ term zero there).
Reviewer A (round 1): resolved — Same as B1; the description no longer suggests the composed test exercises the √ width.
Reviewer B (round 1): resolved — Same fix as B1. The composed test is now described as a satisfiability check whose √ term vanishes.
Reviewer C (round 1): resolved — Same as B1. The composed test is now described only as a satisfiability check with a vanishing √ term.

### Issue C1 (reviewer C, severity minor)
Location: Tests.lean / cover_cert_sqrt_retiring
Problem: The only test of the √-shaped results takes β₀ = L = M = c₀ = 0, so the √ term (the point of the PR) is identically 0 and never exercised. Neither pieceW_le_sqrt nor cover_cert_sqrt is instantiated with a nonzero width. A non-degenerate instance works: β f lo hi = 2√(hi−lo), L = M = 1, c₀ = β₀ = 0 on the chain of pieceW_two gives pieceW = 2√3 + 2√2 ≤ 2√10, which compiles (checked in a scratch file). It should be added as a positive control. Documentation and test coverage only; the statements are correct.
Author (round 1): [fixed] Added exactly the suggested positive control: β f lo hi = 2√(hi−lo), L = M = 1, c₀ = β₀ = 0 on pieceW_two's chain (Tests.pieceW_le_sqrt_two), with the exact value 2√3+2√2 (Tests.pieceW_sqrt_val) and 2√3+2√2 ≤ 2√10.
Reviewer A (round 1): resolved — Exactly the suggested instance (β = 2√(hi−lo), L = M = 1, β₀ = c₀ = 0) is Tests.pieceW_le_sqrt_two, with its exact value.
Reviewer B (round 1): resolved — The suggested control (β = 2√(hi−lo), L = M = 1, c₀ = β₀ = 0) was added verbatim as Tests.pieceW_le_sqrt_two, together with its exact value.
Reviewer C (round 1): resolved — Exactly the instance I suggested was added (β = 2√(hi−lo), L = M = 1, β₀ = c₀ = 0), with the exact value and the 2√10 bound. I read the Lean in the current revision.

### Issue C2 (reviewer C, severity minor)
Location: VarCert.lean / cover_cert_sqrt (docstring) and pieceW_le_sqrt
Problem: The per-piece bound takes one c₀ (and one M) for all cover members. The intended source, P0171's occupancy bound, has a member-dependent additive term (thr0 c·ρ·T/n, by the member's entry thread). The user must take c₀ := max over the members of F. This is valid, since the hypothesis only needs an upper bound, but it is not said, and with a crude max the m²·c₀ inside the root could be larger than intended. A docstring sentence would prevent misuse. Scope/documentation only.
Author (round 1): [fixed] Docstrings of pieceW_le_sqrt and cover_cert_sqrt now say that β₀, M, c₀ are common to all (cover) members, that P0171's additive term thr0·ρ·T/n depends on the member's entry thread, and that c₀ must be its maximum over F (the hypothesis needs only an upper bound; a crude maximum enters as m·c₀ inside the root). No statement changed.
Reviewer A (round 1): resolved — The docstrings of pieceW_le_sqrt (VarCert.lean ~l.106-108) and cover_cert_sqrt (~l.167-168) now say that β₀, M, c₀ are common to all members and that the member-dependent P0171 term must be maximised over F. No statement change is needed, since the hypothesis only needs an upper bound.
Reviewer B (round 1): resolved — The docstrings of pieceW_le_sqrt and cover_cert_sqrt now say that β₀, M, c₀ are common to all members, that P0171's term thr0·ρ·T/n is member-dependent, and that c₀ must be its maximum over F. No statement changed, and none needed to.
Reviewer C (round 1): resolved — VarCert.lean's docstrings (around lines 108 and 167) now say that β₀, M, c₀ are common to all cover members, that P0171's thr0·ρ·T/n is member-dependent, and that c₀ must be its maximum over F, entering as m·c₀ inside the root. No statement changed, which is correct since the hypothesis needs only an upper bound.

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean / cover_cert_sqrt_retiring
Problem: Carried over from step 1. The only instance of the √-shaped results has β₀ = L = M = c₀ = 0, so the √ term is identically 0, while the description presents the test as instantiating cover_cert_sqrt. A non-degenerate positive control compiles (β f lo hi = 2√(hi−lo), L = M = 1 on pieceW_two's chain: 2√3 + 2√2 ≤ 2√10) and should be added. Test coverage only.
Author (round 1): [fixed] Same as C1: non-degenerate instance added (Tests.pieceW_le_sqrt_two with L = M = 1), and the description of the composed test no longer suggests it exercises the √ width.
Reviewer A (round 1): resolved — Same as C1.
Reviewer B (round 1): resolved — Same as C1. The non-degenerate instance exists, and the description no longer suggests the composed test exercises the √ width.
Reviewer C (round 1): resolved — Same as C1: the non-degenerate control is added, and the composed test's description no longer suggests it exercises the √ width.

### Issue C4 (reviewer C, severity minor)
Location: PR.md Why ('c₀ = thr0·ρ·T/n there') / cover_cert_sqrt
Problem: Carried over from step 1. P0171's additive constant thr0·ρ·T/n depends on the member (its entry thread), but cover_cert_sqrt takes one c₀ for all cover members, so the user must take the maximum over F. The description quotes P0171's member-dependent c₀ without saying this. One sentence would fix it. Documentation only.
Author (round 1): [fixed] PR.md 'Why' now states that P0171's term thr0·ρ·T/n is member-dependent, so c₀ must be its maximum over the cover members (and M one bound for all members).
Reviewer A (round 1): resolved — Documentation-only. The same statement is in the Lean docstrings (verified), and the author reports the PR.md sentence.
Reviewer B (round 1): resolved — The author reports that the 'Why' section now states the member-dependence of P0171's c₀ and the need for the maximum over F. This is consistent with the revised docstrings I checked, and it is a documentation-only change.
Reviewer C (round 1): resolved — The author reports the PR.md sentence. The same statement is in the Lean docstrings of pieceW_le_sqrt and cover_cert_sqrt, which I verified, so a user of the declarations cannot miss it.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct, deterministic generalizations of P0160's covered-record certificate to per-piece widths, with a Cauchy–Schwarz chain bound that I re-derived. The description matches the Lean, and limitations are stated up front. All minor issues (test coverage of the √ term, the common c₀) were fixed in the gated revision: there is now a non-degenerate L = M = 1 control on a two-piece chain, and docstrings on the maximum over F.
- Reviewer B: accept — The statements are a correct, faithful generalization of P0160's covered-record certificate to per-member, per-piece widths. The Cauchy–Schwarz chain bound (m·β₀ + 2√(L·m·(|rec|·M + m·c₀))) matches my re-derivation. All issues, which were test coverage and documentation only, are fixed on the current revision: a non-degenerate positive control with L = M = 1 on a two-piece chain, and docstrings on the common c₀ (maximum over F). No evidence of a defect was filed.
- Reviewer C: accept — The Lean correctly proves a piece-dependent version of P0160's covered-record certificate (cover_cert_var), a Cauchy–Schwarz chain bound (pieceW_le_sqrt, via the tight two-term lemma sqrt_add_sqrt_le) and its composed form (cover_cert_sqrt), plus the widV shape lemma. I re-derived these by hand and checked them on a non-degenerate instance. All issues were test coverage or documentation; the revision fixes them (gated non-degenerate control with L = M = 1, docstrings on the maximum of c₀ over members). No evidence of a defect exists.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands