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
