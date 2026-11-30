type: lemma
title: P0194's round-level process (rule (b″) reads B̂): bad-point count in closed form, expected right-hand side of P0186's walk bound (NE·a₀ + M·count), P0186's rule hypothesis hrule and fake-data identity, via P0200's external-rule count with B̂ recomputed from the round coins' BASE part; these are the entry-order/copy-last runs with schedule levTh Ld, i.e. P0194's pool (up to NE, pool_eq_sort) only when P.lay = sortLay and P.lev = levTh Ld; no concentration, learner or regret bound
tags: assembly, design-z, counting, upper-bound
depends: P0200, P0194, P0186, P0197, P0185, P0176, P0168, P0105

**Limitations first.**
- The runs counted are `dzRun`s driven by a coin PREFIX `yy : Fin NE → RC P` with the rule `rhXR P ℓ (extE extR yy)`
  (P0194's rule with B̂ recomputed from the prefix) and slot coins `zE … yy`. `Pool.P0207.dzRun_eq` / `pool_eq`
  identify them with P0194's own `dzRun`/`pool` (rule `rhD`, slot coins `zc`) on the extended coin sequence, up to
  unit `NE`; the statements themselves are about the prefix-driven runs.
- **Layout and schedule.** `count_bad_round`, `exp_walkRHS_round` and `hrule_round` are stated for the entry-order
  layout `sortLay` (actual run), the copy-last layout `lastLay` (forced runs), and P0085's level schedule
  `levTh Ld P.Bt`. `ParD` leaves P0194's `lay` (only `lay_mem`) and `lev` arbitrary. So these results concern
  P0194's own process only when `P.lay = sortLay P.sl` and `P.lev = levTh Ld P.Bt`. Under these two equalities,
  `Pool.P0207.pool_eq_sort` identifies P0194's pool with the counted entry-order run, up to unit `NE`. For any
  other layout or schedule they are about a different run.
- Further assumptions: `ParD.IsLaw`, `N > 0`, P0185's pool-size side conditions, and P0091's coin law `pC ps q`.
- `hrule_round` is deterministic and per run; it needs P0186's margin `Λ'(thread, age)` to be below P0194's per-copy
  margin `Λ c u` at the thread/age of each check (hypothesis `hΛ`). No probability is claimed for the other
  hypotheses of P0186's `ActHyp` (learner, IX, slot tails, BASE draw, B̂ width, `htrue`); `dz_incr_retired` gives
  the identity behind `hfake` (a retired copy's data grow by `Bm` per unit), the inequality `drawn ≤ Bm` is not
  formalized here.

**Why.** P0186 (merged) bounds Σ(Atrue − g − V) per run by a walk right-hand side `NE·a₀ + Σ_j Bt_{j−1}·nBad_{j−1}·a_j
+ nBad_{D−1}·c`; P0197 took its expectation for `dzRun` with a FIXED rule. P0194's rule reads B̂, so P0185/P0197 did
not apply; P0200 (merged) proved the law step and count for rules reading an external coin part. This PR instantiates
P0200 for P0194 and closes P0186's `hrule` for it.

**Proved.**
`Pool/P0207/Round.lean` (P0194 instance of P0200):
- `extR rc = some (isB κ, yB, zB)`, `zOfR rc = κ.getD none` (= P0194's `zc`); `sBE`, `BhE`, `rhXR` (BASE's state,
  B̂ and rule (b″) recomputed from an external history); `sBE_congr`, `BhE_congr`, `causal_rhXR`;
  `sB_eq`, `Bh_eq`, **`rhD_eq : rhD P ℓ ω = rhXR P ℓ (extR ∘ ω)`**.
- `permR`, **`permActR`**: slot-kind permutations act on round coins preserving `zOfR`, `extR` and P0194's `wR`.
- `extω`, **`dzRun_eq`**, **`pool_eq`** (bridge above), **`pool_eq_sort`** (the same, under `P.lay = sortLay P.sl`
  and `P.lev = levTh Ld P.Bt`, with the counted run on the right), `ℓr_mem`.
- **`count_bad_round`**: E over `pC ps q` and `NE` round coins (weights `wR P`) of #{grid opportunities whose
  comparator copy is unsampled and, forced into its copy-last-within-thread run, is never evicted before `NE`}
  ≤ `D·Lv·(s0+D·Lv·S'+1)/(ps(1−q)^{K·D(2Ld+NE/2^Ld+1)}) + D·NE·(NE·D·δs + NE·D·(Lt+1)·K·delta)`.

`Pool/P0207/Walk.lean`: **`exp_walkRHS_X`** — P0197's `exp_walkRHS_DZ` for P0200's generic coins: E[walk RHS] ≤
`NE·a₀ + M·Kb` for any bound `Kb` on the expected count, when all level weights `Bt_{j−1}·a_j` and `c` are ≤ `M`.

`Pool/P0207/Rule.lean` (any `dzRun`, rule `rhOf E Bmin Λ Bh` = "[E x ≤ u] ∧ [Bmin ∣ u+1] ∧ [Λ x u ≤ data since entry −
(Bh(u+1) − Bh(E x))]"): `dz_mem_aux_succ`, `dz_aux_mono` (P0186's `haux`), `dz_E_lt_of_mem_aux`, `dz_rule_of_first`
(at a first retirement the rule fired at the previous unit), `dz_incr_retired`, `sum_Ico_telescope`, `dz_margin`,
**`dz_hrule`** (P0186's `hrule` for the mixed record runs, `Bhat u = Bh(u+1) − Bh u`).

`Pool/P0207/Assemble.lean`: `rhXR_eq` (= `rhOf` with `BhE`, by `rfl`), **`exp_walkRHS_round`** (`exp_walkRHS_X` with
`count_bad_round`'s closed form as `Kb`), **`hrule_round`** (`dz_hrule` at P0194's prefix rule).

**Tests (`Pool/P0207/Tests.lean`, on P0194's test instance `Pool.P0194.Tests.par`).** `bhE_base` (positive: one BASE
round with loss 1 gives B̂ = cB = 4, both recomputed and P0194's `Bh`), `bhE_exploit` (negative: an exploitation round
leaves B̂ at 0), `rule_before_entry` (negative: the rule never fires before entry), `rule_fires` (positive),
`par_isLaw` (the instance satisfies `ParD.IsLaw`), `perm_weight` (the action preserves `wR`).

**Joint satisfiability (`Pool.P0207.Tests2`).** A second instance `parBig` is built to satisfy all side conditions:
- two copies with entry units 0 and 1;
- one thread of 53 slots at rate 1/106;
- layout `sortLay`, schedule `levTh 0`;
- `wB = wE = 1/4`, which satisfies `IsLaw` (`parBig_isLaw`), and `parBig_bt`.

On it, `pool_eq_sort` applies with `rfl, rfl`, and `count_bad_round` and `exp_walkRHS_round` are instantiated with
every hypothesis discharged (`NE = 2`, `ps = 1`, `q = 0`, P0185's closed-form side conditions incl. `hsl`).
`hrule_round` is instantiated with `Λ' ≡ −1`, so `hΛ` holds with equality. These are instantiation checks only. With
`ps = 1` every copy is sampled and the counted set is empty, so nothing is exercised non-trivially.
