type: lemma
title: Per-run regret bound of Design Z's retirement pool process over P0135's walk (P0166's C9, deterministic part; for any P0156 gRun, e.g. P0181's zRun): with SAMPLED comparator copies read from the actual run and unsampled ones from their own coupled forced runs, the mixed outcomes satisfy HypB on the unit grid, covered and (b″)-records satisfy P0148's certificates, and Σ_{u<T}(Atrue−g−V) ≤ T·a₀ + Σ_{1≤j<D} Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c, given every concentration event and the rule's margin as hypotheses
tags: assembly, walk, certificate, retirement, upper-bound
depends: P0184, P0168, P0148, P0135, P0156, P0065, P0074, P0105, P0030, P0181

**Limitations up front.**
- **Deterministic, per run.** Every concentration event is a hypothesis: the learner within `α + Σ V` of the IX data
  of every present member (`hL`) and of the base meta-arm (`hLB`), IX one-sided (`hIX`, `hIXB`), slot lower tail of
  the actual data (`hlo`), slot upper tail of each comparator copy's record data (`hup`), the draw and base widths
  (`hDr`, `hBh`), `Σ Atrue ≤ Σ A + Ψ` (`htrue`). No probability, no expectation, no union bound.
- **The rule (b″) enters as a hypothesis** (`hrule`): retiring at `e` in the record's run implies the record's
  data minus BASE's estimate since entry is at least the margin `Λ(thread, age)`. For P0181's `rhZ` it should
  follow from P0168's `rule_of_bevZ` and the rule's definition; that instance is not done here.
- **The forced-run coupling is a hypothesis** (`hcoup`, `Coup`): an unsampled copy's forced run has the actual
  pools plus the copy, and the same data off the copy. For P0156's `zRun` (P0181's pool) it is P0156's
  `z_forced_erase` with `z_free_eq`, and for P0176's `dzRun` it is `dz_forced_erase` with `dz_free_eq`. That
  instantiation is not done here.
- `nBadB` counts epoch starts whose MIXED outcome is bad. Only unsampled copies can be bad. Bridging this to P0164's
  "never evicted" count (`outZ = bad ⇒ evict = none`) and taking expectations is left to the next step.
- Tests: one joint-satisfiability instance (degenerate: zero losses, data, widths and margins) and one control.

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
  neither before `T` ↦ `cov T` (never `bad`, `Pool.P0186.outA_ne_bad`).
- `Pool.P0186.outMix`: `outA` for sampled copies, P0168's per-copy `outZ` (own rule `U c`, own initial state `A0 c`)
  for the others.
- Specs: `aRet_spec`, `aRem_spec`, `outA_cov`, `outA_bev`. `Pool.P0186.outA_cov_sched` gives P0065's removal schedule
  for an actually removed sampled copy, or the horizon.
- **`Pool.P0186.hypB_outMix_grid`**: the mixed outcomes satisfy P0135's `HypB` with `R = D`, `B = Bt`, no free
  copies. Unsampled points come from P0168's `hypB_outZ_grid_each`.

**`Pool/P0186/RecCert.lean`**
- `Pool.P0186.walkB_grid_free`, `Pool.P0186.countP_freeBad_eq_zero`: with a one-unit finest epoch the walk has no free
  record.
- `Pool.P0186.recD` (a record's data: actual if sampled, forced otherwise). `Pool.P0186.PresA` (presence in the actual
  start pools on an interval). `Pool.P0186.Coup` (the coupling hypothesis). `Pool.P0186.fChat_eq_of_coup`,
  `Pool.P0186.presA_of_start` (via P0074's `present_back`), `Pool.P0186.presA_alive`.
- **`Pool.P0186.cov_cert_mix`**: a copy with mixed outcome `cov e` costs, on `[E c, e)`, at most
  `θ + R(α + Γ + W(len)) + W(len) + Ψ + Σ V`. Three cases:
  - sampled and removed: P0148's `cover_cert` in the actual run, filters from P0168's `covered_of_removed_tpools`;
  - sampled and alive to `T`: learner + IX on the copy itself;
  - unsampled: `cover_cert` on the forced run's data, via P0168's `cov_certZ`. Under `Coup` its filters are
    actual start-pool members (P0065's `startPools_erase`) with the actual data.
- `Pool.P0186.RetAt`, `Pool.P0186.outMix_bev`. **`Pool.P0186.bev_cert_mix`**: a copy with mixed outcome `bev e j` costs at
  most `Ψ + α + Σ V + Γ + W_D + W_B + W − Λ j (len)`, by P0148's `bend_cert`.

**`Pool/P0186/RunMix.lean`**
- **`Pool.P0186.run_bound_mix`**: under all the above hypotheses, define the record cost shape and the credit:
  - `f(n) ≥ θ + R(α+Γ+W n) + W n + Ψ`;
  - `f(Bt(D−1)) ≥ Bep·Bt(D−1)`, where `Bep` bounds `Atrue − g − V` per unit;
  - `Λ j n ≥ Ψ + α + Γ + WD n + WB n + W n + w j`;
  - P0184's domination condition on `w`.

  Then
  `Σ_{u<T}(Atrue u − g u − V u) ≤ T·a 0 + Σ_{1≤j<D} Bt(j−1)·nBadB(j−1)·a j + nBadB(D−1)·c`, where `nBadB` uses the
  mixed outcomes of the comparator's copies `cstar j a`. All copies of the comparator have its losses (`hg`). Proof:
  P0184's `walk_sum_fin` on `hypB_outMix_grid`, with the two certificates.

## Tests (`Pool/P0186/Tests.lean`)
- Joint satisfiability (degenerate). Instance: two copies, one thread of one unit, horizon 2, all copies sampled,
  a zero-increment no-retirement rule, and zero losses, data, widths and margins. Every hypothesis of
  `run_bound_mix` is discharged (`example`), including `hlo`, `hup` and `hrule` through the zero data
  (`Pool.P0186.Tests.est_zero`).
- `Pool.P0186.Tests.sampled_not_bad` (control). At horizon 0 the forced outcome of any copy is `bad` (P0168), while a
  sampled copy's mixed outcome is `cov 0`. Sampled copies never enter the bad count.
