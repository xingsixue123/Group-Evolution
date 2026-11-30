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
