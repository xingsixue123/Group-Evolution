type: lemma
title: Split credit bound for P0194's probing term: on any chosen set of "fine" threads each jump's lead is bounded by its window length (≤ Σ_{k>j} Bt(k−1), occupancy) and P0162's credit lemma is kept on the others — pathwise (credit_D_split, probe_pathD_split, with P0239's capped end term; fine part also in count form) and in expectation with path-dependent budgets (slot_expect_split); motivated by a CLAIMED (arithmetic, not proved) linear-in-T charge of P0223's credit upper bound for round-unit families with sub-B_min threads (≈ S'²T/Bt_j per fine thread)
tags: probing, credit, design-z, upper-bound, assembly
depends: P0239, P0233, P0223, P0162, P0171, P0154, P0228

**The problem (arithmetic CLAIMED; the cost structure is P0223's `credit_D`, kernel-checked).**
P0223's `credit_D` (also inside P0228's `restD`, P0239's `restDcap` and P0246's `goodTermP`) charges each destination
thread `j` the amount `x_j·S'·ρ₀·(2|Wj|+1)`, plus `x_j·Σ_{Wj} r⁺`. Here `|Wj| ≤ S'·C_j` (P0223's `card_Wj_le_canon`)
and `C_j = #{t < T : canonT t = j} ≈ T/(2·Bt j)`.
With ROUND units P0065's `BtHyp` forces threads down to epoch `1` (P0244's `finest_thread_dense`). In P0244's
`parC` the threads with `Bt j < Bm ≈ √(T/n)` have the rate floor `x_j = 1/max(Kc, Bm) ≈ √(n/T)`. ALG's interval
constant is `ρ₀ = ρOK ≈ (2L+1)·log|Spec|/η ≈ √(T/n)·polylog` (P0233). So such a thread costs
`≈ S'²·T/Bt j·polylog`, about `S'²·T·polylog` for the finest one. That is linear in `T`, whatever ALG does: in the
worst case every one of the `S'` active copies in finer threads jumps at each restart of thread `j`. P0244's
limitation list (x·Bmin, the Wocc range, the C_j count term) concerns the END term, which P0239 caps. This credit-side
term is not covered there.

**The fix.** A jump of copy `x` into thread `j` at round `t` has lead over BASE `≤ t − E x`, because every round's
gap is at most `1` (`lead_le_len`). Before `t` the copy was only in threads `j+1, …, Θn`, each for at most its
parent's epoch (P0171), so `t − E x ≤ Σ_{k ∈ [j+1, Θn]} Bt(k−1)` (`window_le_occ`). This is about `2·Bt j` for dyadic
epochs. So a fine thread costs `≤ x_j·S'·C_j·2Bt j ≈ 2S'·x_j·T`. At the rate floor this is `≈ 2S'·√(nT)` per fine
thread (CLAIMED arithmetic). The coarse threads (`Bt j ≥ Bm`, uncapped rate `x_j ≤ n·Bt j/T`) keep P0162's credit
lemma with `x_j·C_j ≲ n`. The price of taking the fine threads' share out of the absorbed coefficient is
`S'·(Σ_{fine} x_j)·(ρ₀ + V[0,T) + c√T)`. This uses `hint` on `[0,T)`, so the coefficient on `(BASE − ALG)[0,T)`
stays P0228's `κ = S'·Σ_j x_j` and P0234/P0246's absorption is unchanged.

**Proved (all for any decidable set `fine` of threads).** `credit_D_split`, `window_le_occ`, `fine_le` and
`restDsplit_le_count` need fits before `T` (plus `credit_D`'s hypotheses, incl. ALG's guarantees `hint`/`hA`, for
`credit_D_split`); `probe_pathD_split` has P0223's hypotheses: fits, P0203's slot good event, P0216's `B̂` good event,
`hint`, `hA`, `1 ≤ T`, `0 < L`, `0 < Bmin`, `LayOK`, positive rates antitone in the thread index, `cB ≥ 0`, `Λ ≥ 0`.
- `Pool.P0256.lead_le_len`: P0223's `lead x t ≤ t − E x`.
- `Pool.P0256.credit_D_split`: P0223's credit sum ≤ `(S'·Σ_{j∉fine} x_j)·(BASE−ALG)[0,T)` + P0162's per-thread
  slack over `j ∉ fine` + `Σ_{j∈fine} x_j·Σ_{(x,t)∈Wj}(t − E x)`. It has the hypotheses of `credit_D` and applies
  P0162's `jump_cost_threads` to the coarse threads only.
- `Pool.P0256.window_le_occ`: for `(x,t) ∈ Wj`, `t − E x ≤ Σ_{k ∈ [j+1, Θn]} Bt(k−1)` (positive epochs, entry
  threads `≤ Θn`).
- `Pool.P0256.fine_le`: the fine part is `≤ Σ_{j∈fine} x_j·S'·C_j·Σ_{k∈[j+1,Θn]} Bt(k−1)`.
- `Pool.P0256.restDsplit_le_count`: `fine_le` composed into `restDsplit` (the fine window part replaced by the count
  form), on fitting rounds.
- `Pool.P0256.restDsplit` (def) and `Pool.P0256.probe_pathD_split`: P0194's probing total ≤
  `κ·(BASE−ALG)[0,T) + restDsplit`. `restDsplit` = P0239's capped end term + coarse slack + fine window part +
  `S'(Σ_{fine} x_j)(ρ₀ + V[0,T) + c√T)`.
- `Pool.P0256.restDsplit_none`: with no fine thread, `restDsplit = P0239.restDcap` (consistency).
- `Pool.P0256.slot_expect_split`: P0233's `slot_expect_path` (path-dependent budgets `v`, `r`, same good event `G`
  and the same failure terms) with `restD` replaced by `restDsplit`. (CLAIMED, not composed
  in Lean here: P0246's machine-level assembly could use it in place of `slot_expect_path`.)

**Not done.** No parameter choice and no proof that the remaining terms are `Õ(√(nT))` for `parC`; the per-thread
arithmetic above (including the P0244/P0246 numbers) is CLAIMED. The exported expectation bound `slot_expect_split`
still contains the path-dependent fine window sum; the count form is the separate lemmas `fine_le` /
`restDsplit_le_count` (applied on the fitting event), and the count `C_j` vs `T/Bt j` is not formalized. The end term (P0239) and the walk/ALG side (P0249/P0250) are untouched. `C_j` vs
`T/Bt j` for P0065's clock is not formalized here.

**Tests (`Pool.P0256.Tests`).**
- `window_tight_par2`: on P0223's two-thread `par2`, the copy entering thread 1 at round 0 jumps into thread 0 at
  round 2, and its window `2` equals the occupancy bound `Bt 0 = 2`, so `window_le_occ` is tight.
- Instances with every parameter hypothesis discharged: `credit_D_split` on `par2` with thread 1 fine,
  `window_le_occ` on `par2`, `slot_expect_split` on P0233/P0239's consumer instance `parΛ`.
- Instances of `fine_le` (on `par2`, thread 1 fine) and `probe_pathD_split` (on `parΛ`, every parameter hypothesis
  discharged; run-dependent ones assumed).
- Illustration `shift_charged` (arithmetic only, NOT a negative control): the shift term's value `1` on `parΛ` with
  `ρ₀ = 2` when every thread is fine; it does not show the term is necessary.
