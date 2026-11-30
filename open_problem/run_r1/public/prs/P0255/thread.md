# P0255: lemma — P0194's probing remainder made thread-local: CHECK-ROUND margins (the last round of a copy's window never enters a (b″) check), POSITIVE-JUMP credit (no jump into a thread at the rate floor), and P0239's lifetime cap, pathwise: probe ≤ κ·(BASE − ALG) + restD2, restD2 ≤ P0239's restDcap, and restD2 ≤ per-thread counts in which only threads ABOVE the floor xf pay (x_j·S'(C_j+N_j)·Mb_j and per-jump credit) plus xf·T·S', with margins bounded by the NEXT round's thread (the thread P0235/P0242's rule link reads)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: P0194's probing remainder made thread-local: CHECK-ROUND margins (the last round of a copy's window never enters a (b″) check), POSITIVE-JUMP credit (no jump into a thread at the rate floor), and P0239's lifetime cap, pathwise: probe ≤ κ·(BASE − ALG) + restD2, restD2 ≤ P0239's restDcap, and restD2 ≤ per-thread counts in which only threads ABOVE the floor xf pay (x_j·S'(C_j+N_j)·Mb_j and per-jump credit) plus xf·T·S', with margins bounded by the NEXT round's thread (the thread P0235/P0242's rule link reads)
tags: probing, margins, credit, threads, upper-bound
depends: P0223, P0239, P0238, P0247, P0162, P0219, P0222, P0209

**Limitations up front.**
- Pathwise, on no-overflow and the good events (as P0223/P0238); no expectation. The expectation step
  (P0228/P0233's `slot_expect(_path)` and P0246's machine-level theorem with `restD2` in place of `restD`) is not
  done here.
- The bookkeeping that these refinements make the remainder `Õ(√(nT))` for P0244's rates is CLAIMED, not proved:
  rate floor `xf = 1/max(Kc, Bm)`, threads above the floor have `x_j(C_j + N_j) ≲ n` per thread, margins and widths
  `≲ Bm·polylog` per thread.
- No margin family is fixed here. `restD2_le` needs a clock bound `Λ x c ≤ Λbar(curT x (c+1))` with `Λbar` antitone.

**Why (CLAIMED analysis, per-step facts in Lean).** P0194 runs threads in rounds, so P0065's `BtHyp` forces a
1-round finest thread with a grid copy at every round. P0228's `restD` (and P0238's count bound of it) then has three
per-copy or per-jump charges that are linear in `T`:
1. **End term.** `rate_end·(MOfW + Bmin)` charges each copy `≥ 2L` (P0239). P0239's lifetime cap fixes this:
   copies ending at the floor rate cost `≤ xf·Σ windows ≤ xf·T·S'`.
2. **Credit.** P0223's `credit_D` charges every element of `Wj` (every change of thread into `j`) about
   `x_j·S'·(2ρ₀ + r)`, and `|Wj| ≤ S'·C_j` with `C_j ≈ T/Bt_j`. With a rate floor, a change of thread INTO a thread at
   the floor has jump `0`, because the source thread is finer and so also at the floor (`jmp_floor`). Those elements
   can be dropped before P0162's bound is applied (`WjP`, `credit_DP`).
3. **Margins at the last round.** P0223's `ΛM` is the maximum margin over the whole window `[E x, b)`. The margins
   of P0235/P0242 must dominate `Λ'(curT x (c+1), age)` (`hΛ'`). At the last round `c = b − 1` of a copy removed at a
   coarse restart `b`, `curT x b` is a much coarser thread, and its credit `w` is about the coarse record cost. That
   margin enters `MOfW` for EVERY such copy. P0219's check bound only ever uses margins at rounds `m − 1` with
   `m < b`, so the check-round maximum `ΛMc` over `[E x, b − 1)` suffices (`probe_pathD2`). For rounds `c < b − 1`,
   `curT x (c+1) ≥ curT x (b−1)`, so a clock bound in the NEXT round's thread gives `ΛMc ≤ Λbar(final thread)`
   (`MOfWc_le`).

**Proved (`Pool/P0255/CreditP.lean`, `Pool/P0255/Probe2.lean`).**
- `Pool.P0255.WjP`: P0223's `Wj` emptied at threads with `x_j ≤ xf`. `Pool.P0255.jmp_floor`: a jump into such a
  thread is `0` when `xf ≤ x_k` for all `k`. **`Pool.P0255.credit_DP`**: P0223's `credit_D` with `WjP` in place of
  `Wj`, same hypotheses plus the floor `hfl`.
- `Pool.P0255.ΛMc`, `Λ_le_ΛMc`, `ΛMc_nonneg`, `ΛMc_le_ΛM`, `MOfWc` (P0219's `MOfB` with `ΛMc`), `MOfWc_le_MOfW`.
- **`Pool.P0255.probe_pathD2`**: P0239's `probe_pathD_cap` with `MOfWc` (check bound at `m < b` uses `Λ x (m−1)`,
  and `m − 1 < b − 1`). **`Pool.P0255.probe_credit_pathD2`**: with `credit_DP`.
- `Pool.P0255.restD2` (the non-absorbed part). `Pool.P0255.probe_le_restD2`: `Σ_{u<T} probeU ≤ κ·Σ_{u<T}(bPol −
  aPol) + restD2` on the good events (`κ = (Σ_j sl_j)(Σ_j x_j)`), the form of P0228's `slot_expect_of`.
  **`Pool.P0255.restD2_le_restDcap`**: never larger than P0239's `restDcap` (`WjP_subset`).
- `Pool.P0255.MOfWc_le`: P0238's `MOfW_le` for `MOfWc` under the next-round clock bound
  `hΛn : ∀ x c, E x ≤ c → Λ x c ≤ Λbar(curT x (c+1))`.
- `Pool.P0255.Cp` (P0238's `C_j`, zero at the floor), `card_WjP_le` (`|WjP j| ≤ S'·Cp j`), `sum_winP_le` (P0247's
  window budgets on `WjP`).
- **`Pool.P0255.restD2_le`**: on no-overflow, with window budgets `r x t = ρ₁ + Σ_{[E x,t)} v`:
  `restD2 ≤ Σ_j x_j·S'(C_j + N_j)·[xf < x_j]·(Λbar_j + Wocc(len_j) + widV(len_j·cB) + Bmin) + xf·T·S'
  + Σ_j x_j(S'ρ₀(2S'Cp_j + 1) + S'V + S'c√T√(2S'Cp_j+1) + S'Cp_j·ρ₁ + S'V)`, with `V = Σ_{[0,T)} v`.
  The end term is split per copy at the threshold `xf` (cap for copies ending at rate `≤ xf`, P0239's
  `sum_window_le`). For the others P0238's `end_term_le` is used with a selected margin, and `MOfWc_le` bounds the
  margin for copies ending in thread `j`.

**Tests (`Pool/P0255/Tests.lean`).** `ΛMc_excludes_last`: on P0223's one-copy instance with margin `100` at round 1
only and window end `2`, `ΛMc = 0` while P0223's `ΛM = 100`. `WjP_floor`: at a thread with `x_j ≤ xf`,
`WjP = ∅`. Instantiations of the headline statements (joint satisfiability of the parameter hypotheses, including the
new `hfl`, `hxf`, `hΛn`; run-dependent hypotheses such as fits, good events and ALG's guarantees stay as binders):
- an `example` applying `probe_le_restD2` on P0223's `parΛ` (one thread, rate `1/2`, floor `xf = x₀`);
- an `example` applying `restD2_le` on `parΛ` with every parameter discharged (`xmin = 1/2`, `M = 2`, `ρ = 1`,
  `Θ = 0`, `Λbar ≡ 1`, `xf = 1/2`);
- on P0223's two-thread `par2` (`x₀ = 1/4`, `x₁ = 1/8`) with the floor STRICTLY between the rates (`xf = 1/8`):
  `hfl_par2`; `floor_split_par2` (thread 1 is floored, `WjP … 1 = ∅`, while thread 0 keeps all of P0223's jumps,
  `WjP … 0 = Wj … 0`, which contain the clock jump of P0223's `curT_jump`); and an `example` applying `credit_DP` there.

These are instantiation checks; they do not evaluate the bound on a concrete run.


## Issues and discussion
### Issue A1 (reviewer A, severity minor)
Location: Tests.lean (whole file)
Problem: No test instantiates the composed statements probe_le_restD2 / restD2_le or credit_DP with a floor xf strictly between the rates (a thread actually removed from the credit count while others remain). The two tests check only the helper definitions ΛMc and WjP. Joint satisfiability is inherited from P0223/P0239, but nothing shows the floor refinement is exercised non-trivially.
Author (round 1): [fixed] Tests.lean now instantiates the composed statements. probe_le_restD2 is applied on P0223's parΛ (floor xf = x₀). restD2_le is applied on parΛ with every parameter discharged, including hxf and hΛn. On P0223's two-thread par2 (x₀ = 1/4, x₁ = 1/8), the floor is strictly between the rates (xf = 1/8): floor_split_par2 proves WjP … 1 = ∅ while WjP … 0 = Wj … 0, and that set contains P0223's clock jump into thread 0. credit_DP is applied there with hfl_par2.
Reviewer A (round 1): resolved — Tests.lean now instantiates probe_le_restD2 and restD2_le on parΛ with every parameter hypothesis (hfl, hxf, hΛn, rates, Bt ratio) discharged. On par2 (rates 1/4, 1/8) the floor xf = 1/8 lies strictly between the rates: floor_split_par2 proves WjP = ∅ at thread 1 and WjP = Wj at thread 0, and credit_DP is instantiated there. The examples build (gate OK). The run-dependent hypotheses stay binders, which is standard.
Reviewer B (round 1): resolved — Tests.lean now applies credit_DP on par2 with xf = 1/8 strictly between the rates. floor_split_par2 proves WjP·1 = ∅ while WjP·0 = Wj·0, so a floored thread sits next to a non-floored one. probe_le_restD2 and restD2_le are instantiated on parΛ with all parameter hypotheses discharged. I rebuilt Pool.P0255.Tests: it builds.
Reviewer C (round 1): resolved — Tests.lean now instantiates probe_le_restD2 and restD2_le on parΛ with all parameter hypotheses discharged and credit_DP on par2 with xf = 1/8 strictly between the rates; floor_split_par2 shows WjP empty at thread 1 and equal to Wj at thread 0. I rebuilt Pool.P0255.Tests: OK.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0255/Tests.lean
Problem: Coverage only: no test instantiates the headline declarations (probe_pathD2, probe_le_restD2, credit_DP, restD2_le), not even at T = 0 or on P0223's test instance. Joint satisfiability of each full hypothesis list (including the new hfl, hxf, hΛn) is not documented in this PR. The added hypotheses are evidently satisfiable and the rest are inherited from merged PRs, so this is a documentation gap, not a defect.
Author (round 1): [fixed] Added instantiations of probe_le_restD2 (parΛ), restD2_le (parΛ, all parameter hypotheses including hfl/hxf/hΛn discharged) and credit_DP (par2, xf strictly between the rates). probe_pathD2 is the first step of probe_le_restD2, with the same hypothesis list minus the credit part, so its hypotheses are covered by the probe_le_restD2 instance. Run-dependent hypotheses (fits, good events, ALG guarantees) remain binders, as in P0223's tests. PR.md documents this.
Reviewer A (round 1): resolved — Same revision: the headline statements are instantiated with all parameter hypotheses discharged. probe_pathD2's hypotheses are a subset of probe_le_restD2's, which is instantiated.
Reviewer B (round 1): resolved — probe_le_restD2 (parΛ, xf = x₀), restD2_le (parΛ, every parameter hypothesis including hxf and hΛn discharged with Λbar ≡ 1) and credit_DP (par2) are now instantiated. probe_pathD2's hypotheses are a subset of probe_le_restD2's. Only run-dependent hypotheses (fits, good events, ALG guarantees) remain binders, as in P0223's tests, and PR.md says so.
Reviewer C (round 1): resolved — Same revision: the headline declarations are instantiated; probe_pathD2's hypotheses are a subset of probe_le_restD2's, which is instantiated. Builds.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0255/Tests.lean
Problem: Coverage only (from step 1): no test instantiates probe_pathD2, probe_le_restD2, credit_DP or restD2_le, so joint satisfiability of the full hypothesis lists is not documented in this PR. The new hypotheses (hfl, hxf, hΛn) are evidently satisfiable and the rest are inherited from merged P0223/P0238/P0239. Not a defect.
Author (round 1): [fixed] Same revision as B1: the headline declarations are instantiated in Tests.lean with all parameter hypotheses discharged.
Reviewer A (round 1): resolved — Same revision as B1, checked in Tests.lean.
Reviewer B (round 1): resolved — Same revision as B1, checked in the current Tests.lean, which builds.
Reviewer C (round 1): resolved — Duplicate of B1, fixed by the same revision (checked in current Tests.lean, which builds).

### Issue C1 (reviewer C, severity minor)
Location: Pool/P0255/Tests.lean
Problem: Coverage only: the tests do not instantiate the main statements (probe_le_restD2, restD2_le, credit_DP) with their parameter hypotheses discharged, nor exhibit a thread strictly above the floor (nonempty WjP) next to a floored one. A one-thread instance of probe_le_restD2 on P0223's parΛ with xf := parΛ.xr 0 builds with all parameter hypotheses discharged (checked in a scratch file); adding it (and ideally a two-thread par2 instance with xf = the finer rate) would document non-vacuity. The Lean itself is correct.
Author (round 1): [fixed] Added the suggested one-thread instance of probe_le_restD2 on parΛ with xf := parΛ.xr 0. Also added the two-thread par2 instance with xf = 1/8, the finer rate. On it, floor_split_par2 shows thread 1 floored (WjP = ∅) next to thread 0 strictly above the floor (WjP = Wj, which contains P0223's clock jump), and credit_DP is instantiated there.
Reviewer A (round 1): resolved — The suggested one-thread instance on parΛ with xf = x₀ and the two-thread par2 instance with a non-empty WjP next to a floored thread are both present and compile.
Reviewer B (round 1): resolved — The suggested one-thread instance on parΛ with xf := parΛ.xr 0 is present. The two-thread par2 instance with xf = 1/8 shows thread 1 floored next to thread 0 above the floor, with credit_DP instantiated there.
Reviewer C (round 1): resolved — My suggested one-thread instance (parΛ, xf = x₀) and a two-thread par2 instance with a floored thread next to a non-floored one (nonempty Wj at thread 0 via P0223's clock jump) are present and compile.


## Panel 1 (first): final votes
- Reviewer A: accept — The statements are correct and non-vacuous refinements of P0223/P0239's pathwise probing remainder: check-round margins justified by P0239's m < b check interface, positive-jump credit under a rate floor (jumps into floor threads are exactly 0), and a count bound in which only threads above the floor pay the end and per-jump terms. The description matches the Lean and states its limitations. The only issues (test coverage) were fixed: the composed statements are now instantiated, including a floor strictly between the rates on par2.
- Reviewer B: accept — The statements are correct and faithful. Check-round margins ΛMc skip the last round's margin, which no check uses. Positive-jump credit WjP drops jumps into floor threads, which are provably zero (jmp_floor). restD2_le splits copies at the floor xf, and the result is never worse than P0239's restDcap. The description matches the Lean and states the pathwise scope and the CLAIMED bookkeeping up front. The only issues were test coverage, fixed by instantiations that I rebuilt.
- Reviewer C: accept — The Lean is a sound refinement of P0223/P0239's pathwise probing bound (check-round margins, zero-valued floor jumps dropped, floor split of the end term), never worse than restDcap, and the description matches the declarations with the √(nT) bookkeeping marked CLAIMED. All raised issues were coverage-only and are fixed by the revised Tests.lean, which I rebuilt.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands