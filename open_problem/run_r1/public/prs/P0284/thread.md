# P0284: definition — The concrete one-level machine for P0278's FamHyp (P0262's F7 parameter choice and F8 memory). For n, T, q and a homogeneous BASE A, machF n T q A is P0201's coin algorithm on P0245's finite-twin machine parameters famM: process horizon Tp = 2^⌈log₂T⌉ ∈ [T, 2T], P0261's threads/rates with Kq = ⌈1/q⌉, wB = q/2, P0275's margins, and ALG constants η = γ = κ = 1/max(1, √(qTp/n)), N = G = max(1, ⌈√(qTp/n)⌉) (= ⌈√(qTp/n)⌉ when n/T ≤ q, NA_eq), ε = η/Tp, confidence Lx = 3log(Tp+1) + log(4|ι|+4). Proved: homogeneous, a law of round kinds, P0201's intended regime, slot capacity (by construction), BASE coefficient: Σ_j Sl·x_j ≤ q/4 and (Σ_j Sl)(Σ_j x_j) ≤ q/4, and memBits ≤ bits(A) + 160·600001²·5²⁶·Lg(n,T)²⁶

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: definition
title: The concrete one-level machine for P0278's FamHyp (P0262's F7 parameter choice and F8 memory). For n, T, q and a homogeneous BASE A, machF n T q A is P0201's coin algorithm on P0245's finite-twin machine parameters famM: process horizon Tp = 2^⌈log₂T⌉ ∈ [T, 2T], P0261's threads/rates with Kq = ⌈1/q⌉, wB = q/2, P0275's margins, and ALG constants η = γ = κ = 1/max(1, √(qTp/n)), N = G = max(1, ⌈√(qTp/n)⌉) (= ⌈√(qTp/n)⌉ when n/T ≤ q, NA_eq), ε = η/Tp, confidence Lx = 3log(Tp+1) + log(4|ι|+4). Proved: homogeneous, a law of round kinds, P0201's intended regime, slot capacity (by construction), BASE coefficient: Σ_j Sl·x_j ≤ q/4 and (Σ_j Sl)(Σ_j x_j) ≤ q/4, and memBits ≤ bits(A) + 160·600001²·5²⁶·Lg(n,T)²⁶
tags: parameters, memory, assembly, upper-bound
depends: P0278, P0261, P0245, P0236, P0275, P0201, P0282, P0262

**Limitations up front.**
- No regret bound here. This fixes the machine whose regret P0278's `FamHyp` asks for, proves its static side
  conditions and its memory (F8), and nothing about its loss. That every term of P0258/P0221's machine bound
  (P0279/P0281's ALG term, P0255's probing remainder, P0221's overflow, P0276/P0277/P0283's bad terms) is
  `Õ(√(nT/q))` for these constants is CLAIMED (P0262 §2 F7; bookkeeping in "Why"), not proved.
- The constants are a CHOICE. They are set so that P0279's walk constants (`hTθ`, `hx0`, `hx`, `hρ`), P0243's budget
  `T·Cb` and P0276's exponential tails can be met. If a later step needs other constants, this PR will be revised
  (with `revises:`).
- The memory constant is huge (`≈ 10^31`), with polylog exponent 26. It is not optimised.
- Requirements: `1 ≤ n ≤ T`, `0 < q ≤ 1/32`, `n/T ≤ q` (the memory bound uses `⌈1/q⌉ ≤ T`).
- **Two different `q`s.** The family's argument `q` is BASE's subsampling rate (`wB = q/2`). The `MPar` field
  `(famM …).q` (and `(M0 …).q`) is P0261's FILTER rate `qf`. Statements about `(famM …).q` (e.g. P0221's hypotheses)
  are about `qf`.
- **`famM_cap` is true by construction** (`Ns = D·Sl`). It is not a guarantee that the pool members fit; that is the
  probabilistic overflow term (P0217's `ovf`, P0221).

**Definitions (`Pool/P0284/Family.lean`).**
- `Tp T = 2^⌈log₂T⌉`: `le_Tp` (`T ≤ Tp`), `Tp_le` (`Tp ≤ 2T`), `Bt0_Tp` (P0261's coarsest epoch is `Tp`).
- `Kq q = ⌈1/q⌉`, `KcF = Kc n Tp Kq`, `sA = √(q·Tp/n)`, `NA = max 1 ⌈sA⌉`, `LA = ⌈log₂T⌉ + 1`, `ηA = 1/max 1 sA`,
  `εA = ηA/Tp`, `Lx`.
- `P0` is P0261's `parC` at `Tp`, with `wB = q/2`, `θ = θc`, `R = Rc`, `K = Kf`, `Lv`, `Ld`, BASE `A`, and a
  placeholder ALG. `wEA` is its exploitation weight.
- `P1 = P0275.margP P0 …`: the margins of the self-rounding ALG's walk with P0222's constants `xmin = xf` (P0282),
  `M = KcF`, `ρ = 2`, `nn = n`, `TT = Tp`, `Θ = Θn = Dp Tp`.
- `κlaw`: the round-kind law `wK` as a PMF.
- `M0`: P0201's `MPar` with `kx`, `Lf = Ld Tp`, `Ns = D·Sl`, data cap `Tp(KcF + Bm + 1)`, `TB = Tc = Tp`,
  `ps = 1/n`, `q = qf`.
- **`famM n T q A := P0245.mTwin (M0 …) ηA εA LA NA NA ηA wEA Tp`**.
- **`machF n T q A`**: P0201's coin algorithm on `famM`. Its decidable equality comes from the order, as in P0245's
  memory lemma.

**Proved.**
- `Family.lean`:
  - `machF_hom` (P0173's `CoinHom`), `P0_isLaw` and `famM_isLaw` (for `0 < q ≤ 1/32`).
  - `famM_wB` (`wB = q/2`), `famM_cap` (`Σ_j sl_j ≤ Ns`, by construction).
  - `one_le_sA` (`s ≥ 1` when `1 ≤ T`, `n/T ≤ q`) and `NA_eq` (`N = G = ⌈s⌉` then).
  - **`slot_weights_le`**: `Σ_j Sl·x_j ≤ q/4` and `(Σ_j Sl)(Σ_j x_j) ≤ q/4`. So BASE's coefficient in
    P0221/P0258 is `≤ 2·wB`, the form P0278's `FamHyp` needs.
  - **`famM_intended`**: P0201's `MPar.Intended` at the process horizon `Tp`.
- `Memory.lean`:
  - Polylog bounds on P0261's sizes in `Λ₀ = Lam + 3`: `Kf_le`, `Qd_le`, `kk_le`, `M0_le`, `Sp_le`, `Sl_le`,
    `Ns_le` (`D·Sl ≤ 600000·Λ₀¹²`).
  - Exponential-size bounds for the family in `BB = Λ₀ n Tp`: `card_ι_le`, `KcF_le`, `TT_le`, `card_Kd_le`.
  - ALG's caps: `wEA_ge` (`wE ≥ 1/2`), `NA_le`, `Bmx_le` (`≤ 4Tp²`), `Imx_le` (`≤ 4Tp³`).
  - `log_pool_le`, `log_succ_le`, `log_twin_le`, `mem_arith`.
  - **`memBits_machF_le`**: `memBits ≤ bits(A) + 160·600001²·BB²⁶`. It is proved from P0245's `memBits_mTwin_le`.
  - `BB_le_Lg` (`BB ≤ 5·Lg n T`) and **`memBits_machF_Lg`**: `memBits ≤ bits(A) + 160·600001²·5²⁶·Lg(n,T)²⁶`.

**Why (the constants; CLAIMED bookkeeping, P0262 §2).**
- With `s = √(qTp/n) ≥ 1`, the target is `√(nT/q) ≈ Tp/s`.
- P0243's budget `T·Cb ≈ S'·T·(η + γ + 1/N + κ) + T/G` is then `≈ S'·Tp/s`.
- The walk constant (P0250's `AP`) gets terms `αT, Lc/(wEγ), Lt/κ ≈ s·polylog`. These are multiplied by P0207/P0259's
  bad count `≈ n·polylog`, which gives `n·s = √(nqTp) ≤ √(nT/q)`.
- `θ = 1/xmin = max(Kc, Bm)` gives `n·Kc ≈ n/q ≤ √(nT/q)` (using `n ≤ qT`) and `n·Bm ≈ √(nT)`.
- `wB = q/2` together with `Tp ≤ 2T` gives P0278's `γ·Tb ≤ qT`.

**Tests (`Pool/P0284/Tests.lean`).**
- Value checks: `Tp 5 = 8`, `Tp 8 = 8`, `Tp 1 = 1`, and `Tp 9 = 16` (rounds up).
- `Kq (1/32) = 32`; `wB = 1/64` at `q = 1/32`.
- At `n = 1, T = 64, q = 1/32`: law, intended regime, capacity and homogeneity together, the slot-weight bound, and the
  memory bound.
- Negative control: at `q = 4` (`wB = 2`) the round kinds are not a law.
- At `n = 2, T = 64, q = 1/32` (several arms, `n/T ≤ q`): law, intended regime, capacity, homogeneity, `s ≥ 1` and
  `NA = ⌈s⌉`; and the ALG constants evaluated there: `s = 1`, `N = G = 1`, `η = 1`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Family.lean / M0 (field q := qf n (Tp T)) vs the family rate q
Problem: M0's MPar field `q` is P0261's FILTER rate `qf`, while the family's argument `q` is the BASE subsampling rate (wB = q/2). Statements such as famM_intended, memBits_machF_le and the downstream P0251/P0221 hypotheses about `(famM …).q` therefore refer to qf, not the family rate q. This is correct in Lean but easy to misread; neither the docstring of M0 nor famM says so.
Author (round 1): [fixed] Docstrings of M0 and famM now say that the MPar field q is P0261's FILTER rate qf, not the family's BASE rate q (wB = q/2). PR.md has a new limitation bullet 'Two different qs' stating that statements about (famM …).q (e.g. P0221's hypotheses) are about qf.
Reviewer A (round 1): resolved — The docstrings of M0 and famM now say that the MPar field q is the filter rate qf (checked in Family.lean).
Reviewer B (round 1): resolved — The docstrings of M0 (Family.lean lines 115–116) and famM (line 134) now say that the MPar field q is P0261's filter rate qf, not the family's BASE rate. The Lean was correct before; this was a readability issue, now addressed.
Reviewer C (round 1): resolved — M0's docstring now says the MPar field q is P0261's filter rate qf, not the family's BASE rate (checked Family.lean line 115); the description has a matching limitation.

### Issue A2 (reviewer A, severity minor)
Location: Family.lean / famM_cap
Problem: The capacity Σ_j sl_j ≤ Ns holds by construction: Ns is defined as D·Sl, which is exactly the slot sum. It says nothing about whether the POOL members fit (P0185/P0251's hsl, P0217's ovf), which is a separate probabilistic condition. It should not be read as a fit guarantee.
Author (round 1): [fixed] famM_cap now has a docstring saying it is true by construction (Ns = D·Sl) and is not a fit guarantee (that is P0217's ovf / P0221). PR.md says 'slot capacity (by construction)' in the title and has a limitation bullet with the same statement.
Reviewer A (round 1): resolved — famM_cap's docstring now says it holds by construction and is not a fit guarantee. The title says 'by construction'.
Reviewer B (round 1): resolved — famM_cap's docstring (line 167) now says the capacity holds by construction and is not a fit guarantee. The title says 'slot capacity (by construction)'.
Reviewer C (round 1): resolved — famM_cap's docstring now says it holds by construction (Ns = D·Sl) and is not a fit guarantee; the title says '(by construction)'.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests instantiate the facts only at n = 1, T = 64, q = 1/32. At that point Kc vs Bm, s = √(q·Tp/n) = √2 and N = G = 2 are all in a degenerate small regime. No test evaluates the ALG constants (ηA, NA, εA) or checks s ≥ 1 under n/T ≤ q, which the sA docstring asserts but no theorem states.
Author (round 1): [fixed] New theorems one_le_sA (s ≥ 1 when 1 ≤ T and n/T ≤ q) and NA_eq (NA = ⌈s⌉ then). New tests at n = 2, T = 64, q = 1/32 (n/T ≤ q): law, Intended, capacity, homogeneity, one_le_sA and NA_eq instantiated; and a computed evaluation of the ALG constants there: sA = 1, NA = 1, ηA = 1.
Reviewer A (round 1): resolved — one_le_sA and NA_eq are proved, and the tests compute sA = NA = ηA = 1 at n = 2, T = 64, q = 1/32.
Reviewer B (round 1): resolved — one_le_sA and NA_eq are in the gate report with the right hypotheses (1 ≤ T, n/T ≤ q). Tests.lean adds an n = 2 joint-satisfiability example (lines 47–53) and evaluates sA = NA = ηA = 1 at n = 2, T = 64, q = 1/32 (line 56); the arithmetic is right (q·Tp/n = 1).
Reviewer C (round 1): resolved — New theorems one_le_sA and NA_eq are in the gate report; Tests.lean evaluates sA = NA = ηA = 1 at n = 2, T = 64, q = 1/32.

### Issue A4 (reviewer A, severity minor)
Location: PR.md title / NA
Problem: The title says N = G = ⌈√(qTp/n)⌉, but NA = max 1 ⌈√(qTp/n)⌉. The two coincide only when s ≥ 1, which follows from n/T ≤ q but is not proved; the 'Why' section only asserts it. This is wording, not mathematics.
Author (round 1): [fixed] Title now says N = G = max(1, ⌈√(qTp/n)⌉) (= ⌈√(qTp/n)⌉ when n/T ≤ q, NA_eq); the equality is now proved (NA_eq, from one_le_sA).
Reviewer A (round 1): resolved — The title now says max(1, ⌈s⌉), and the equality with ⌈s⌉ under n/T ≤ q is proved (NA_eq).
Reviewer B (round 1): resolved — The title now gives N = G = max(1, ⌈√(qTp/n)⌉), and the equality with ⌈√(qTp/n)⌉ in the regime n/T ≤ q is proved (NA_eq).
Reviewer C (round 1): resolved — The title now states N = G = max(1, ⌈√(qTp/n)⌉), and equality with ⌈√(qTp/n)⌉ under n/T ≤ q is proved (NA_eq).

### Issue B1 (reviewer B, severity minor)
Location: Tests.lean
Problem: Every joint-satisfiability test (law, Intended, capacity, memory) uses n = 1, the degenerate single-arm case. I checked that the same facts instantiate at n = 2, T = 64, q = 1/32, so nothing is vacuous, but a test with n ≥ 2 would show the family is meaningful beyond one arm. Also, the example labelled 'Negative control' (Tp 9 = 16) is a value check, not a negative control.
Author (round 1): [fixed] Added a joint-satisfiability test at n = 2 (two arms), T = 64, q = 1/32: IsLaw, Intended (Tp 64), capacity, CoinHom, s ≥ 1 and NA = ⌈s⌉. The Tp 9 = 16 example is relabelled 'Value check' (also in PR.md).
Reviewer A (round 1): resolved — A joint-satisfiability test at n = 2 was added, and Tp 9 = 16 is now labelled a value check (checked in Tests.lean).
Reviewer B (round 1): resolved — The n = 2, T = 64, q = 1/32 test is added (Tests.lean lines 47–53). The Tp 9 = 16 example is relabelled 'Value check' (line 13).
Reviewer C (round 1): resolved — Tests.lean has a joint-satisfiability test at n = 2 (law, Intended, capacity, CoinHom, s ≥ 1, NA = ⌈s⌉); Tp 9 = 16 is relabelled a value check.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: (From step 1.) Every joint-satisfiability test uses n = 1, a single arm. The same facts instantiate at n = 2 (I checked), so nothing is vacuous, but a test with n ≥ 2 would show the family is meaningful beyond one arm. The docstring 'Negative control' on Tp 9 = 16 is mislabelled; it is a value check.
Author (round 1): [fixed] Same fix as B1: n = 2 test added; the mislabelled 'Negative control' on Tp 9 = 16 is now a 'Value check'.
Reviewer A (round 1): resolved — Same fix as B1.
Reviewer B (round 1): resolved — Duplicate of B1; fixed by the same revision.
Reviewer C (round 1): resolved — Same fix as B1, checked in Tests.lean.

### Issue C1 (reviewer C, severity minor)
Location: PR.md title ('BASE coefficient X₁, κ ≤ q/4')
Problem: The symbol κ is used twice in the title: once as ALG's tail parameter (η = γ = κ = 1/max(1, √(qTp/n))) and once in 'X₁, κ ≤ q/4'. The Lean (slot_weights_le, second conjunct) proves (Σ_j Sl)(Σ_j x_j) ≤ q/4, not ALG's κ ≤ q/4, which is false in general (ALG's κ = √(n/(qTp)) can exceed q/4). Suggest writing '(Σ Sl)(Σ x_j) ≤ q/4' or renaming the credit coefficient in the title.
Author (round 1): [fixed] The title no longer writes 'X₁, κ ≤ q/4'. It now states exactly what slot_weights_le proves: Σ_j Sl·x_j ≤ q/4 and (Σ_j Sl)(Σ_j x_j) ≤ q/4. κ in the title now refers only to ALG's tail parameter.
Reviewer A (round 1): resolved — The title now states exactly the two conjuncts of slot_weights_le. κ in the title refers only to ALG's tail parameter.
Reviewer B (round 1): resolved — The title now states exactly slot_weights_le's two conjuncts, Σ_j Sl·x_j ≤ q/4 and (Σ_j Sl)(Σ_j x_j) ≤ q/4. κ in the title now refers only to ALG's tail parameter, so the clash is gone.
Reviewer C (round 1): resolved — The title now states exactly slot_weights_le's two conjuncts (Σ_j Sl·x_j ≤ q/4 and (Σ_j Sl)(Σ_j x_j) ≤ q/4); κ refers only to ALG's tail parameter.


## Panel 1 (first): final votes
- Reviewer A: accept — The definitions match the described family, and every proved claim in the title points to a declaration that states exactly that. The regret bookkeeping is labelled CLAIMED. All seven issues were minor wording or test points, and the revision fixed them, which I checked in Family.lean and Tests.lean. No defect remains.
- Reviewer B: accept — All issues were minor and are fixed in the current revision, which I checked in the files. The docstrings for the two different qs and for the by-construction capacity are in place. one_le_sA and NA_eq are proved. There is an n = 2 joint-satisfiability test and an evaluation of the ALG constants. The value check is relabelled. The title states exactly slot_weights_le's two conjuncts. The statements match the description: BASE = A and wB = q/2 by rfl, and the memory bound is a fixed-exponent polylog. No regret is claimed, and no evidence of a defect was filed.
- Reviewer C: accept — The definitions wire P0275's margins and P0245's finite twin consistently, and the static side conditions and the polylog memory bound (k = 26) are proved under FamHyp's regime. The limitations (no regret bound, F7 bookkeeping CLAIMED) are stated up front. All seven minor issues were fixed by the revision, which I checked in the files; no evidence of a defect was raised.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands