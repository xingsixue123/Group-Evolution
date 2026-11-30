type: lemma
title: Thread-dependent slot counts and units of several slot rounds (P0166's C4′, law part): multiplicity layouts (a member holds m(a,x) of s slots; entry order vs copy last are multi-compatible when the members fit — sufficient, not necessary) and the in-law step for P0156's generic process when a unit's update reads ANY observation of a unit draw (e.g. the vector of B rounds' slot contents), with cap removal on fitting paths; no process-specific update, coupling or count here
tags: coupling, rates, threads, upper-bound
depends: P0070, P0105, P0156, P0163, P0166, P0150

**Why.** P0166 (merged roadmap) lists as component C4′ the copy-last coupling and in-law step (P0150's N1) "for per-thread
slot sets, thread-dependent rates, several slot rounds per unit". It also says what remains after P0163: "per-thread
capped multi-slot layouts (copy last within its thread block), their MCompat, cap removal and the forced-copy erase
lemma". C5 (bad points) and C9 (expectation assembly) need this step. P0163 transfers laws only for one slot draw per
unit, given layouts already shown multi-compatible at every member set. This PR supplies the layouts, removes the cap,
and allows any per-unit draw. The forced-copy erase lemma, for the rate-weighted unit update, is in a follow-up PR.

**Modelling choice.** A member `x` holds `m a x` consecutive slots of `s` at unit `a`. So under one uniform slot draw it
is observed with probability `m a x / s`. P0150's rate `x_j` for thread `j` is `m/s` with `m` a function of
`curT x a` (deterministic, P0065). Exploitation and BASE rounds are the empty slots. The copy `c` is laid out last
among all members, not last within its own thread's block. For the coupling only two things matter: no other member's
slots depend on `c`'s presence (`mLast_erase`), and `c` holds `m a c` slots. Both hold for the global copy-last order.

**Proved (kernel-checked).**

`Pool/P0178/ThreadLay.lean` (layout combinatorics):
- `Pool.P0178.blockAt m l k`: the occupant of position `k` when the list `l` is laid out in consecutive blocks of `m x`
  slots. `Pool.P0178.mOcc s m l`: the same as a layout on `Fin s`.
- **`Pool.P0178.card_blockAt`**, **`Pool.P0178.card_mOcc`**: on a duplicate-free list with `Σ m ≤ s`, `x` holds
  exactly `m x` slots if `x ∈ l`, and none otherwise.
- `Pool.P0178.mSort s m a V` (entry order), `Pool.P0178.mLast s m c a V` (others in entry order, then `c`, via P0105's
  `lastList`), `Pool.P0178.MFits s m a V` (`Σ_{x∈V} m a x ≤ s`).
- **`Pool.P0178.mcompat_sort_last`**: if the members fit, `mSort` and `mLast` are multi-compatible (P0163's `MCompat`).
  The fit is sufficient, not necessary (when `c` is not a member, or is already last in entry order, the two layouts
  coincide whatever the fit), but it cannot be dropped in general: see the negative control in Tests.
- `Pool.P0178.blockAt_ge`, `Pool.P0178.blockAt_append`, `Pool.P0178.blockAt_append_some`, `Pool.P0178.mem_of_blockAt`:
  helper lemmas.
- **`Pool.P0178.mLast_erase`**: for `x ≠ c`, `mLast … V y = some x ↔ mLast … (V.erase c) y = some x`. This is the
  multiplicity version of P0095's `occLast_erase`, needed by the coupling. **`Pool.P0178.mLast_of_not_mem`**: without
  `c`, copy last is entry order.
- `Pool.P0178.capM` (observe nothing when the members do not fit). **`Pool.P0178.mcompat_cap`**: the capped layouts are
  multi-compatible at **every** member set.

`Pool/P0178/UnitLaw.lean` (law transfer for any unit draw):
- `Pool.P0178.oUpd U lay y`: an update for P0156's `gRun` that reads unit `a`'s draw `y a : Y` only through the
  observation `lay a (members) (y a) : O`. `Y` and `O` are arbitrary. The vector case is `Y = Fin B → Fin s`,
  `O = Fin B → Option ι`.
- `Pool.P0178.obsStep`, `Pool.P0178.gRun_succ_obs`, `Pool.P0178.gRun_congr_y`: one unit given the observation, and
  causality. `Pool.P0178.trStep`, `Pool.P0178.tr0`, `Pool.P0178.extD`, `Pool.P0178.run_trStep`, `Pool.P0178.traj`:
  the trajectory up to `T` is a P0070 `run`.
- `Pool.P0178.Relab μ layA layB`: some permutation of the draws preserves the weight `μ` and maps `layA` to `layB`.
- **`Pool.P0178.law_traj`**: layouts related by `Relab` at every unit and member set give the same expectation to
  every function of the trajectory up to `T`, under i.i.d. draws with weight `μ`. The proof uses P0070's `sum_run_eq`.
- `Pool.P0178.FitsPath`, `Pool.P0178.gRun_eq_of_agree`, `Pool.P0178.fitsPath_iff`, `Pool.P0178.traj_eq_of_fits`,
  and **`Pool.P0178.law_fits`** (cap removal). Let `occA, occB` be layouts related by `Relab` that agree with uncapped
  layouts `occA', occB'` on fitting member sets. Then `P(every member set before T fits ∧ G)` is the same for `occA'`
  and `occB'`, for every trajectory event `G`.
- `Pool.P0178.vecLay`, `Pool.P0178.μV s B` (`(1/s)^B`). **`Pool.P0178.relab_vec`**: multi-compatible slot layouts
  give `Relab`-compatible unit observations. P0163's slot permutation is applied in every round.
- **`Pool.P0178.law_vec_sort_last`**: for any update reading a unit's vector of `B` slot contents, under i.i.d.
  uniform slots in every round, the **uncapped** entry-order and copy-last multiplicity layouts give the same
  probability to `{members fit at every unit before T} ∧ G`.

**Tests (`Pool/P0178/Tests.lean`).** The multiplicities are `m3` (member `0` holds 2 slots, members `1` and `2` hold 1).
- The block layout of `[0, 2]` position by position, and its slot counts (2, 1, 0), by `decide`.
- Positive control: `mSort` and `mLast` (`c = 0`) are multi-compatible for `{0, 2}` in 4 slots, while the two
  layouts differ at slot 0 (`0` vs `2`).
- **Negative control:** for `{0, 1}` in 2 slots (they need 3), `mSort` and `mLast` are **not** multi-compatible.
  Member `1` holds 0 slots in one layout and 1 in the other. This is why the cap and the fits path are needed.
- `mcompat_cap` on that non-fitting set, `mLast_erase` on an instance, and `relab_vec` for `B = 3` rounds.
- Instantiations of the law theorems: `law_vec_sort_last` and `law_traj` with a concrete update `Tests.cntU` (each
  member's data grow by the number of rounds in which it is observed) and a nontrivial event `G` ("member `2` has
  positive data at unit `T`"), for `s = 4`, `B = 2`, `m3`, `c = 0`. They check that the statements apply as intended;
  they are not numeric computations of the probabilities.

**Limitations.**
- `law_vec_sort_last` is stated for the GLOBAL copy-last order. Copy last within its thread's block is not formalized.
  I believe the global order is all the coupling needs (see the modelling choice), but a design that insists on
  per-thread blocks would need its own `MCompat` proof (P0163's `mcompat_of_perm`).
- The equality is only for paths on which the members fit at every unit. Bounding the probability of an overflow is
  P0109/P0156's member-size bound (sizes ≤ `S` imply fit when `Σ m ≤ S·max m ≤ s`); that combination is not done here.
- No process-specific update. The rate-weighted retirement update over units of `B` rounds (importance weights
  `s / m`, fake increment per retired unit), its unbiasedness, and the forced-copy erase coupling with multiplicity
  layouts (P0156's `z_forced_erase`) are ready in my drafts and will be a follow-up PR on top of this one. There is no
  bad-point count (C5 for this process; P0164/P0170 cover the one-slot-per-unit process) and no probability bound.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
