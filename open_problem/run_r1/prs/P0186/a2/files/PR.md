type: lemma
title: Per-run regret bound of Design Z's retirement pool process over P0135's walk (P0166's C9, deterministic part; for any P0156 gRun): with SAMPLED comparator copies read from the actual run and unsampled ones from their own coupled forced runs, the mixed outcomes satisfy HypB on the unit grid, covered records satisfy P0160's retiring-member certificate and (b″)-records P0148's, and Σ_{u<T}(Atrue−g−V) ≤ T·a₀ + Σ_{1≤j<D} Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c, given per-run hypotheses (learner/IX/slot tails on ACTIVE members only, base meta-arm on retired segments, fake data ≥ drawn losses, upper tail only while the record's copy is active, the rule's margin, the coupling); none discharged here
tags: assembly, walk, certificate, retirement, upper-bound
depends: P0184, P0168, P0148, P0160, P0135, P0156, P0065, P0074, P0105, P0030

**Limitations up front.**
- **Deterministic, per run. All hypotheses are inputs; none is discharged here.** Most are bundled in the `Prop`
  structure `Pool.P0186.ActHyp` (fields `hL`, `hIX`, `hlo`, `hLB`, `hIXB`, `hDr`, `hBh`, `htrue`, `hfake`, `haux`).
  - Learner and data hypotheses on ACTIVE members only. `PresAct f s s'` means `f` is in the actual start pools
    and NOT in the retired set at every unit of `[s, s')`. On such intervals: the learner is within `α + Σ V` of
    `f`'s IX data (`hL`), IX is one-sided (`hIX`), and the slot lower tail of the actual data holds (`hlo`).
    Retired members stay in the pools until a merge, but they leave ALG, so nothing is asked of them there.
  - Base meta-arm, on every interval: the learner against the base meta-arm (`hLB`), its IX (`hIXB`), the draw and
    base widths (`hDr`, `hBh`).
  - `Σ Atrue ≤ Σ A + Ψ` (`htrue`).
  - Retired segments of cover-chain members are handled by P0160's split (`piece_of_presA`). Two hypotheses on the
    actual run's retired set: the fake data dominate the base meta-arm's drawn losses (`hfake`: retired at `u` ⇒
    `drawn u ≤ incrOf data u f`; for P0156's `zRun` the fake increment is 1 per unit, and for P0176's `dzRun` it
    is `Bm`, which needs `Bm ≥` the drawn loss of a unit); and retirement is monotone (`haux`, P0156's `aux_mono`
    for `zRun`).
  - Slot upper tail of the record's data (`hup`), only while the record's copy is ACTIVE in its record's run:
    `c ∉ recAux c u` for `E c < u < e`. After retirement the data grow by fake increments, so the tail is not
    asked there. Unit `E c` itself is not checked; in `zRun` a copy is never retired at its entry unit (P0168's
    `E_lt_of_mem_aux`).
  - The certificates use `hup` only at the record end: the removal time (before any retirement) or the
    retirement time.
- **These are the inputs for a later high-probability step.** That step is not done here, and no probability is
  claimed. `hL`/`hIX` against active members are what P0089/P0138's learner and P0146/P0149's IX bounds give for
  experts ALG holds. Whether the expectation assembly can discharge all of them is open.
- **The rule (b″) enters as a hypothesis** (`hrule`): retiring at `e` in the record's run implies the record's
  data minus BASE's estimate since entry is at least the margin `Λ(thread, age)`. For P0181's `rhZ` it should
  follow from P0168's `rule_of_bevZ` and the rule's definition; that instance is not done here.
- **The forced-run coupling is a hypothesis** (`hcoup`, `Coup`): an unsampled copy's forced run has the actual
  pools plus the copy, and the same data off the copy. For P0156's `zRun` this is P0156's `z_forced_erase` with
  `z_free_eq`; for P0176's `dzRun` it is `dz_forced_erase` with `dz_free_eq`. That instantiation is not done here.
- **Constant.** Because of P0160's split, the per-member constant of the cover certificate is `2α + 2Γ + W`, not
  P0148's `α + Γ + W`.
- `nBadB` counts epoch starts whose MIXED outcome is bad. Only unsampled copies can be bad. Bridging this to P0164's
  "never evicted" count (`outZ = bad ⇒ evict = none`) and taking expectations is left to the next step.
- **Tests are only a joint-satisfiability check in the trivial regime.** Zero losses, data, widths and margins; all
  copies sampled; no retirement. They do not exercise a certificate on a run with retirement.

## Why

P0166's C9 (expectation assembly) is open. Its deterministic core is the per-run bound: walk + outcomes +
certificates. P0168 gives `HypB` for outcomes read from each copy's own *forced* run (`forceS`/`forceF`: the copy
sampled and never a filter). For a copy the actual run samples itself, the forced run differs from the actual run
whenever the copy draws filter bits. Then the learner, which competes with the *actual* members, has no
certificate for it. P0086's `actEv` handled this for the K-query process by reading sampled copies from the actual
run. This PR does the same for Design Z's retirement process.

## Proved

**`Pool/P0186/OutMix.lean`**
- `Pool.P0186.aRet`, `Pool.P0186.aRem`: first retirement / first removal of a copy in the actual `gRun`.
- `Pool.P0186.outA`: the actual-run outcome. Retired first ↦ `bev e (min (curT c e) jmax)`, removed first ↦ `cov e`,
  neither before `T` ↦ `cov T` (never `bad`).
- `Pool.P0186.outMix`: `outA` for sampled copies, P0168's per-copy `outZ` (own rule `U c`, own initial state `A0 c`)
  for the others.
- Specs: `aRet_spec`, `aRem_spec`, `outA_cov`, `outA_bev`. `Pool.P0186.outA_cov_sched` gives P0065's removal schedule
  for an actually removed sampled copy, or the horizon.
- **`Pool.P0186.hypB_outMix_grid`**: the mixed outcomes satisfy P0135's `HypB` with `R = D`, `B = Bt`, no free
  copies. Unsampled points come from P0168's `hypB_outZ_grid_each`.

**`Pool/P0186/RecCert.lean`**
- `Pool.P0186.walkB_grid_free`: with a one-unit finest epoch the walk has no free record.
- `Pool.P0186.recD` and `Pool.P0186.recAux`: a record's data and its retired set, from the actual run if the copy is
  sampled and from the forced run otherwise.
- `Pool.P0186.PresA`: presence in the actual start pools on an interval. `Pool.P0186.PresAct`: presence and not
  retired.
- `Pool.P0186.Coup`: the coupling hypothesis.
- `Pool.P0186.fChat_eq_of_coup`, `Pool.P0186.presA_of_start` (via P0074's `present_back`),
  `Pool.P0186.presA_alive`, `Pool.P0186.aRet_le`, `Pool.P0186.aux_mono_le`.
- `Pool.P0186.ActHyp`: the bundled per-run hypotheses (see Limitations).
- `Pool.P0186.piece_split`: P0160's `piece_of_retire`, but the fake data need only dominate the drawn losses.
- `Pool.P0186.piece_of_presA`: the per-piece bound `Σ A ≤ Σ data + (2α + 2Γ + W) + Σ V` for any member present
  in the actual start pools, whether active or retired. The interval is split at the member's first retirement.
- **`Pool.P0186.cov_cert_mix`**: a copy with mixed outcome `cov e` costs, on `[E c, e)`, at most
  `θ + R(2α + 2Γ + W(len)) + W(len) + Ψ + Σ V`. Three cases:
  - sampled and removed: P0160's `cover_cert_ret` in the actual run with `piece_of_presA`. The filters come from
    P0168's `covered_of_removed_tpools` and are present until the merge, active or retired.
  - sampled and never removed before `T`: the copy is never retired either (else its outcome is `bev`), so it is
    actively present to `T`; learner + IX on the copy itself.
  - unsampled: `cover_cert_ret` on the forced run's data, via P0168's `cov_certZ`. Under `Coup` its filters are
    actual start-pool members (P0065's `startPools_erase`) with the actual data.
- `Pool.P0186.RetAt`, `Pool.P0186.outMix_bev`. **`Pool.P0186.bev_cert_mix`**: a copy with mixed outcome `bev e j` costs at
  most `Ψ + α + Σ V + Γ + W_D + W_B + W − Λ j (len)`, by P0148's `bend_cert`.

**`Pool/P0186/RunMix.lean`**
- **`Pool.P0186.run_bound_mix`**: under all the above hypotheses, define the record cost shape and the credit:
  - `f(n) ≥ θ + R(2α+2Γ+W n) + W n + Ψ`;
  - `f(Bt(D−1)) ≥ Bep·Bt(D−1)`, where `Bep` bounds `Atrue − g − V` per unit;
  - `Λ j n ≥ Ψ + α + Γ + WD n + WB n + W n + w j`;
  - P0184's domination condition on `w`.

  Then
  `Σ_{u<T}(Atrue u − g u − V u) ≤ T·a 0 + Σ_{1≤j<D} Bt(j−1)·nBadB(j−1)·a j + nBadB(D−1)·c`, where `nBadB` uses the
  mixed outcomes of the comparator's copies `cstar j a`. All copies of the comparator have its losses (`hg`). Proof:
  P0184's `walk_sum_fin` on `hypB_outMix_grid`, with the two certificates.

## Tests (`Pool/P0186/Tests.lean`)
- Joint satisfiability in the trivial regime (degenerate). Instance: two copies, one thread of one unit,
  horizon 2, all copies sampled (`Coup` never used), a zero-increment rule that retires nothing (`hfake`
  vacuous), and zero losses, data, widths and margins. Every hypothesis of `run_bound_mix` is discharged
  (`example`), and both sides are 0. This does NOT show the hypotheses can hold on a run with retirement.
- `Pool.P0186.Tests.retired_not_presAct` (control). A member in the actual retired set at some unit of `[s, s')`
  is not `PresAct` there, so `hL`/`hIX`/`hlo` do not concern it on that interval.
