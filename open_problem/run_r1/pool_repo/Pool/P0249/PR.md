type: lemma
title: P0186's walk needs its (b″)-margin condition hΛ only at REACHABLE ages m ≤ lenOf j (P0238's deterministic lifetime of thread j, via P0171's occupancy): run_bound_mix_age, and P0235's run_bound_occ (ALG withAlg) and P0242's run_bound_occ (ALG withAlgG) re-derived with hΛ restricted to m ≤ lenOf j; motivation (argued, not proved in Lean): P0235/P0242's unrestricted hΛ (Λ'(j,m) ≥ Wocc(m) for EVERY age m; only Wocc's unboundedness is kernel-checked) is incompatible with P0238's clock-bounded margins Λ ≤ Λbar(curT)
tags: walk, margins, assembly, upper-bound
depends: P0186, P0235, P0242, P0238, P0171, P0065, P0222

**Limitations up front.**
- Interface change and re-derivation only; no new probability or expectation. The re-derived theorems have EXACTLY
  the hypotheses of P0186's `run_bound_mix`, P0235's `run_bound_occ` and P0242's `run_bound_occ`, except that `hΛ`
  is weakened to ages `m ≤ Pool.P0238.lenOf Θn T Bt j`. They also take a natural number `Θn` bounding every `thr0`
  (`hΘn`). Their conclusions are identical.
- This removes ONE of two obstructions to a margin family that satisfies P0235/P0242 and P0238 together. A second
  obstruction remains, and it is NOT addressed here (CLAIMED, analysed in the description of the follow-up). P0238's clock
  hypothesis reads the thread at round `c`, while the margin link `hΛ'` of P0235/P0242 reads it at `c + 1`. At a
  copy's last round before a coarse restart these differ.
- No concrete margin family is given here.

**Why.** For the final assembly (P0166's C11) the rule margins `Λ x c` must satisfy two merged interfaces at once:
- P0235/P0242's `hΛ'` (margins dominate `Λ'(curT(c+1), age)`) and `hΛ : ∀ j m, Ψ + α + Γ + WB(m) + Wocc(m) + w j ≤
  Λ' j m`, for EVERY age `m`;
- P0238's `hΛ : ∀ x c, Λ x c ≤ Λbar(curT x c)` with a per-thread constant `Λbar j` (antitone), which its count bound
  charges per copy.

P0222's `Wocc(m)` is unbounded in `m` (kernel-checked: `Pool.P0249.Tests.Wocc_unbounded`). So the unrestricted `hΛ`
forces `Λ'(j, m) → ∞` with the age (kernel-checked for the bounded margin family below:
`Pool.P0249.Tests.restricted_not_unrestricted`). The further step, that through `hΛ'` (quantified over every copy `c`,
e.g. a thread-0 copy at large ages) this is incompatible with any finite `Λbar`, is ARGUED here in prose, not proved in
Lean. The walk never
needs ages a copy cannot reach. `hΛ` is used only at a (b″)-record of thread `j = curT c e` (P0186's `outMix_bev`), and
there the copy is `e − E c` rounds old. `curT` is a DETERMINISTIC function of the copy and the round (P0065), and P0171
bounds the rounds a copy spends in each thread `i ≥ 1` by `Bt(i−1)`. So `e − E c ≤ Σ_{i∈[j,Θn]} Bt(i−1)` for `j ≥ 1`
(and `≤ T` for `j = 0`), in the actual run and in every forced run alike. With the restriction a margin bounded per thread becomes admissible for the walk, e.g.
`Λ'(j, m) = Cst_j + Wocc(lenOf j) + w j` with a PER-THREAD constant `Cst_j ≥ Ψ + α + Γ + WB(lenOf j)` (this needs `WB`
monotone, so that `WB(m) ≤ WB(lenOf j)` at reachable ages; `hΛ` also contains `WB(m)`, which grows with `m`).

**Proved (`Pool/P0249/AgeWalk.lean`).**
- `Pool.P0249.age_le`: if `E c ≤ e`, `thr0 c ≤ Θn` and `curT c e = j ≥ 1`, then
  `e − E c ≤ Σ_{i∈[j,Θn]} Bt(i−1)` (P0171's `card_curT_eq_le` summed over the threads `[j, Θn]` that the rounds of
  `[E c, e)` visit, by `curT_mono`/`curT_le_thr0`). This is P0238's `life_le` with no run.
- `Pool.P0249.age_le_lenOf`: `e − E c ≤ lenOf Θn T Bt (curT c e)` for `E c ≤ e ≤ T`.
- **`Pool.P0249.run_bound_mix_age`**: P0186's `run_bound_mix` with `hΛ` only for `n ≤ lenOf Θn T Bt j`. In the
  (b″)-record case the record's level is `i = min (curT c e) (D − 1) = curT c e` (P0186's `outMix_bev`, `curT ≤ thr0
  < D`), and its age is `≤ lenOf i` by `age_le_lenOf`.
- **`Pool.P0249.run_bound_occ_age`**: P0235's `run_bound_occ` (ALG `withAlg`) via `run_bound_mix_age`.
- **`Pool.P0249.run_bound_occG_age`**: P0242's `run_bound_occ` (ALG `withAlgG`, the one P0236's finite twin
  simulates) via `run_bound_mix_age`.

**Tests (`Pool/P0249/Tests.lean`).**
- `Wocc_unbounded`: for `L, M > 0`, `Wocc` exceeds every bound. This is why the unrestricted `hΛ` cannot coexist with
  per-thread margin bounds.
- A two-thread instance (`D = 2`, epochs `BtA = (2, 1, …)`, a copy entering thread `1` at round `0`):
  `canonT_one`, `curT_one` (the copy is in thread `1` at round `1`), **`age_le_instance`** (an application of `age_le`
  with `j = 1 ≥ 1`: age `1 ≤ Bt 0 = 2`), `lenOf_one` (`lenOf 1 10 BtA 1 = 2 < T = 10`), **`age_le_lenOf_instance`**.
- **`restricted_not_unrestricted`**: for `L, M > 0`, the per-thread bounded margin `Λ'(j, m) := C + Wocc(lenOf j)` (constant
  in the age) satisfies the RESTRICTED condition `∀ j m, m ≤ lenOf j → Wocc m + C ≤ Λ' j m`, and the UNRESTRICTED one
  fails (via `Wocc_unbounded`). **`restricted_instance`**: the same on the two-thread instance, thread `1` (`lenOf = 2`).
  This is the regime the PR is about, shown on the margin condition itself (not on `run_bound_mix_age`'s conclusion).
- Joint satisfiability of `run_bound_mix_age` on P0186's degenerate test instance (two copies, one thread, horizon 2,
  all sampled, no retirement, zero data), with `Θn = 0`. With `D = 1` the restriction is `n ≤ lenOf 0 = T` and changes
  nothing there. A full instantiation of `run_bound_mix_age` (or of `run_bound_occ_age`/`run_bound_occG_age`) with
  `D ≥ 2` and a nonzero margin is NOT given; the multi-thread content is tested on `age_le`/`age_le_lenOf` and on the
  margin condition above.
