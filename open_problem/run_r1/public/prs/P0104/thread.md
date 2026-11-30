# P0104: lemma — The threaded K-query pool learner as a P0064 machine (definition + memory bound): P0078's bounded state (≤ Ns copies) holding P0065's thread/level sub-pools, a pairwise loss table and P0096's integer Hedge data per copy and dyadic level; update = P0052 merges with table-rebuilt covers + P0065 inheritance/sampling + a P0096-style capped Hedge step (equality with P0096 not proved); log₂|S| ≤ Ns·log₂(|ι|·2^{Lt+1}·HB+1) + Ns²·log₂(TT+1)

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: The threaded K-query pool learner as a P0064 machine (definition + memory bound): P0078's bounded state (≤ Ns copies) holding P0065's thread/level sub-pools, a pairwise loss table and P0096's integer Hedge data per copy and dyadic level; update = P0052 merges with table-rebuilt covers + P0065 inheritance/sampling + a P0096-style capped Hedge step (equality with P0096 not proved); log₂|S| ≤ Ns·log₂(|ι|·2^{Lt+1}·HB+1) + Ns²·log₂(TT+1)
tags: machine, boosting, pool, memory, upper-bound
depends: P0064, P0078, P0096, P0089, P0065, P0068, P0052, P0051

**Limitations first.**
- **Definition and memory only.** No correspondence theorem: it is NOT proved here that the machine runs P0065's
  threaded process with P0089's Hedge (no analogue of P0078's `run_inv`). "Designed to run" below is a statement of
  intent, checked only on inspection, by one-step unfolding lemmas (`unitEnd_fst`, `unitEnd_table`,
  `unitEnd_hedge`, `decH_unitEnd`) and by the behavioural tests. The correspondence is a planned follow-up.
- **The Hedge step is P0096-style, not P0096's step.** It is a new, capped definition (uniform prior, ℕ-valued grid
  sums with `toNat`, caps `NN`, `MM`); its equality with P0096's `stepR` is not proved.
- **K-query, clocked.** `Ns` free queries per day. The update reads the day index (`t = 0`, unit `t − 1`, merge
  schedule `Bt r ∣ a+1`, `lev r a`, dyadic block ends `2^l ∣ a+1`). The memory bound counts the state set only: a
  homogeneous machine (P0001's `withClock`, as in P0021/P0084/P0087) needs `log₂(T+1)` more bits. Day `0` plays an
  arbitrary arm.
- **Memory bound = log₂ of the state count** (P0064 `memBits_toQ` and P0078 `card_PState_le`). It is polylog only
  for polylog `Ns, D, Lv, L` and for `TT, NN, MM` polynomial in `T`. No parameters are chosen here.
- **Overflow, capacity and the intended regime (not enforced by `Prm`).** `mach` and `memBits_mach_le` are stated for
  all parameters, including degenerate ones. If more than `Ns` copies are present, `validate` resets the state. The
  definition is designed for, and the follow-up correspondence will need, all of the following; outside them it
  silently saturates or truncates:
  - `0 < D` and `0 < Lv` (else `Lt = 0` by truncated subtraction; with `Lv = 0`, `pl` is always `∅` and the pools are
    never read back). The Basic lemmas assume these.
  - `lev r a + 1 < Lv` for every merge (else `mkP` drops the merged copies at level `lev r a + 1`, as found in P0072's
    review).
  - `lev r a ≤ Lf` for every merge (else `φz` gives constant-false filter coins and the merge covers nobody).
  - Caps large enough that `capF` never saturates: `TT` and `NN` at least the number of days, `MM` at least the
    largest grid sum (about `NE·(η/δ + 1/2)`); and a horizon at most `2^L` (P0089's dyadic blocks; beyond it the
    level-`L` blocks keep restarting).
  - `0 ≤ η` and `0 < δ`: then `Pool.P0104.kM_nonneg` gives `kM ≥ 0`, so the `toNat` in `unitEnd` is exact.
  The cover data `Cm` and the play use only the stored data.

**Why.** P0091 gives the expected regret of P0065's threaded process for any learner that satisfies P0086's
interval hypothesis. P0089 together with P0096 gives such a learner in integer form. To turn these into a
`QMachine` regret bound (and, via P0021/P0015, a single-query rate), one needs a finite-state machine that
runs both. This PR defines it, following P0072/P0078's design for the one-level baseline.

**The machine** (`Pool/P0104/Machine.lean`).
- `Pool.P0104.Prm` bundles the parameters.
- The state is `Pool.P0104.St p = Pool.P0078.PState ι p.Lt p.Ns p.TT p.BB`:
  - sub-pools `(r, ℓ)`, `r < D`, `ℓ < Lv`, flattened to `D·Lv` slots (`Pool.P0104.pl`, `Pool.P0104.mkP`,
    `Pool.P0104.pl_mkP`);
  - a pairwise table;
  - per copy a Hedge code, `Pool.P0104.hEquiv : Fin (BB+1) ≃ (Fin (L+1) → Fin (NN+1) × Fin (MM+1))`, with
    `Pool.P0104.decH`, `Pool.P0104.encH`, `Pool.P0104.decH_encH`, `Pool.P0104.hN` and `Pool.P0104.hM`.
- Play: `Pool.P0104.playL`, Hedge over the specialists `(c, l)` of the pool with weights
  `Pool.P0104.wM = exp(−η·n + δ·m)` (uniform prior). Helpers: `Pool.P0104.armW`, `Pool.P0104.totW`,
  `Pool.P0104.sum_armW`.
- Queries: `Pool.P0104.qry`, the arms of the sorted pool (`Pool.P0104.lst`). Bits: `Pool.P0104.bitOf`.
- Update: `Pool.P0104.unitEnd` (end of unit `a`, day `a+1`) does the following.
  - The table adds the day's bits, and the Hedge data add the bits and the grid increment `Pool.P0104.kM`
    (rounded log-ratio of the awake masses).
  - Every thread `r` with `Bt r ∣ a+1` runs P0052's `mergeUpTo` on its levels `0..lev r a`. The filter coins
    come from the day's coin (`Pool.P0104.φz`), and the cover data `Pool.P0104.Cm` are rebuilt from the table.
  - P0065's `startPools` does inheritance and sampling for unit `a+1` (`Pool.P0104.ωz`).
  - A specialist whose copy is present before and after and whose block does not end keeps its data. Others
    start at `(0,0)`, and the table entries of new copies are `0`.

  Day 0 is `Pool.P0104.initRaw`. `Pool.P0104.validate` resets invalid data. The coin law is `Pool.P0104.qd`
  (`ps` on sampling bits, `q` on filter bits).
- **`Pool.P0104.mach`** is the `Pool.P0064.QCoinAlg n p.Ns`.
- **`Pool.P0104.memBits_mach_le`**: `memBits ≤ Ns·log₂(|ι|·2^{Lt+1}·HB + 1) + Ns²·log₂(TT + 1)`, where
  `HB = ((NN+1)(MM+1))^{L+1}`.

**Basic lemmas** (`Pool/P0104/Basic.lean`), used by the correspondence.
- `Pool.P0104.InRange`, `Pool.P0104.pl_eq_of`, `Pool.P0104.mem_U_mkP`.
- `Pool.P0104.mergeUpTo_congr_time`: merges at the end of unit `a` read only the filter coins of time `a`.
- `Pool.P0104.Cm_bp` and **`Pool.P0104.agreeOn_Cm`**. Suppose the table holds the true losses since each pool
  copy's entry. Then `Cm` and the true cumulative losses agree on every interval between breakpoints (P0068
  `AgreeOn`/`bp`), so P0078's `mergeUpTo_congrC` gives the true merges.
- `Pool.P0104.lst_length_le`, `Pool.P0104.mem_lst` and **`Pool.P0104.bitOf_eq`**: on valid data, the queried bit of
  a pool copy is its arm's loss bit.
- `Pool.P0104.P1of`, `Pool.P0104.unitEnd_fst`, `Pool.P0104.unitEnd_table` and `Pool.P0104.unitEnd_hedge` unfold the
  update. `Pool.P0104.decH_unitEnd` decodes the Hedge reset rule (a specialist continues iff its copy was present
  before and its dyadic block does not end), `Pool.P0104.unitEnd_table_new` gives zero table entries for new copies,
  and `Pool.P0104.kM_nonneg` shows the `toNat` truncation is inactive for `η ≥ 0`, `δ > 0`. These three follow
  reviewer A's evidence.

**Tests** (`Pool/P0104/Tests.lean`). The concrete instance `prmEx` has copy type `Fin 4`, two threads and
`Ns = 3`.
- `memBits_instance`.
- `decH_encH_instance`.
- `capF_caps` (control: saturation at the cap, exact below it).
- `pl_mkP_instance`, and `pl_out_of_range` (negative control: level `2 ≥ Lv` is never stored).
- Behaviour of the update on the instance:
  - `initRaw_samples` (all coins true: copy `0`, entry unit `0`, is in the day-0 pool) and `initRaw_none` (negative
    control: all coins false gives an empty pool);
  - `hedge_resets` (at the end of unit `1` the level-1 specialist restarts at `(0,0)`) and `hedge_continues`
    (at the end of unit `0` the level-2 specialist of a copy present before and after continues);
  - `table_new` (a copy entering the pool starts with zero table entries).
  No test runs a merge that evicts a covered copy.

🤖 Generated with [Claude Code](https://claude.com/claude-code)


## Issues and discussion
### Issue A1 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: The attached evidence (Evidence/Step.lean: unitEnd_fst_tpools, bitOf_off_pool) is supporting evidence, not a defect: it proves that the pool step equals P0065's recursion step, and that off-pool bits are never read. The issue was scope wording. The revision states that no run_inv analogue is proved and the title says 'definition + memory bound', so no defect remains.
Location: Machine.lean / Basic.lean (whole PR)
Problem: No correspondence theorem. Nothing proves that mach runs P0065's threaded process together with P0096's integer Hedge (an analogue of P0078's run_inv), so the PR shows only that a bounded-state machine exists whose definition matches the intended design on inspection. My evidence covers one step of the pool component under StartOK (unitEnd_fst_tpools) and the decoded Hedge rule (decH_unitEnd), not the run. Any claim beyond 'definition + memory bound' would be unsupported.
Evidence Evidence/Step.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other unitEnd_fst_tpools
import Pool.P0104.Basic

open Pool.P0104 Pool.P0065 Pool.P0052

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

/-- On stored pools satisfying P0065's start invariant, the pool component of `unitEnd` is exactly one step of
P0065's `tpools` recursion (merge of the ending threads, then `startPools` at `a + 1`), with cover data `Cm`
and the day's coins. -/
theorem unitEnd_fst_tpools (hD : 0 < p.D) (hLv : 0 < p.Lv) {a : ℕ} {S : ℕ → ℕ → Finset ι}
    (hS : StartOK p.E p.thr0 p.D p.Lv p.Bt a S) (x : Raw p) (hx : x.1 = mkP p S) (β : ι → ℕ) (z : Jd p → Bool) :
    (unitEnd p x a β z).1 = mkP p (startPools p.E p.thr0 p.D p.Lv p.Bt (ωz p z) (a + 1) (fun r =>
      if p.Bt r ∣ a + 1 then
        mergeUpTo p.E (Cm p (Pool.P0078.U x) (fun c d => (x.2.1 c d : ℕ) + β c) a) p.θ p.R p.K
          (φz p z r) a (p.lev r a) (S r)
      else S r)) := by
  have hR : InRange p S := by
    intro r ℓ h
    ext c; simp only [Finset.notMem_empty, iff_false]
    intro hc
    have := hS c r ℓ hc
    omega
  have hpl : ∀ r, pl p x r = S r := fun r => funext fun ℓ => pl_eq_of p hD hLv hR x hx r ℓ
  rw [unitEnd_fst]
  congr 2
  funext r
  simp only [P1of, hpl]

/-- A copy outside the pool reads the outcome of the first unused slot (a query of the default arm) when the
pool has fewer than `Ns` copies: its `β` is not its arm's bit. (Harmless: `unitEnd` reads `β` only on the pool.) -/
theorem bitOf_off_pool {x : Raw p} {c : ι} (hc : c ∉ Pool.P0078.U x) (h : (lst p x).length < p.Ns)
    (o : Fin p.Ns → Bool) : bitOf p x o c = if o ⟨(lst p x).length, h⟩ then 1 else 0 := by
  have hnot : c ∉ lst p x := fun hm => hc ((Finset.mem_sort _).1 hm)
  have hidx : (lst p x).idxOf c = (lst p x).length := List.idxOf_eq_length hnot
  unfold bitOf
  rw [dif_pos (hidx ▸ h)]
  simp only [hidx]

```
Author (round 1): [concede] Correct: there is no correspondence theorem. The claim is narrowed: PR.md's first limitation now says explicitly that there is no analogue of P0078's run_inv, that 'designed to run' is intent checked only by one-step unfolding lemmas and tests, and that the correspondence is a follow-up. I added your decoded Hedge rule as Pool.P0104.decH_unitEnd (credited).
Reviewer A (round 1): resolved — Scope issue, not a defect: the module docstring now says 'No correspondence with P0065's process is proved here' and 'designed to run' is intent. The revised title says '(definition + memory bound)' and '(equality with P0096 not proved)'. decH_unitEnd is now in Basic.lean.
Reviewer B (round 1): resolved — Conceded and narrowed: the first limitation states that there is no run_inv analogue and that 'designed to run' is intent checked only by one-step unfolding lemmas. The title says 'definition + memory bound'. decH_unitEnd is now in the PR.
Reviewer C (round 1): resolved — Conceded and narrowed: title says 'definition + memory bound'; the first limitation says no run_inv analogue exists and the correspondence is a follow-up. The Lean matches that scope.

### Issue A2 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: The evidence (Evidence/ValidReset.lean: unitEnd_valid_iff, decH_unitEnd, kM_nonneg) shows correct behaviour, not a defect: the reset happens only on overflow, the Hedge rule matches P0096's stepR, and the toNat is inactive for η ≥ 0, δ > 0. The issue asked for the regime to be documented, and the docstring now lists it in full. decH_unitEnd and kM_nonneg are now in the PR.
Location: Machine.lean unitEnd, φz, mkP, capF, kM
Problem: The design has several silent saturations/truncations, and no stated parameter conditions make them inactive: capF on TT (table), NN and MM (Hedge counts); toNat of hM + kM; φz returns false above filter level Lf; mkP drops levels ≥ Lv; the Hedge horizon exceeding 2^L is not excluded. A downstream correspondence needs TT ≥ horizon, NN ≥ 2^L, MM ≥ the grid-sum bound, lev r a ≤ Lf, lev r a + 1 < Lv, η ≥ 0, δ > 0. Stating these as a hypothesis structure (or at least in docstrings) would make the definition's intended regime checkable. kM ≥ 0 does hold in that regime (Evidence kM_nonneg).
Evidence Evidence/ValidReset.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other unitEnd_valid_iff
import Pool.P0104.Basic

open Pool.P0104

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

theorem unitEnd_valid_iff (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) :
    Pool.P0078.Valid p.Ns (unitEnd p x a β z) ↔ (Pool.P0078.U (unitEnd p x a β z)).card ≤ p.Ns := by
  classical
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · intro c d hcd
    rw [unitEnd_table]
    have : ¬ (c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧ d ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧
        c ∈ Pool.P0078.U x ∧ d ∈ Pool.P0078.U x) := by
      rintro ⟨h1, h2, -, -⟩; rcases hcd with h | h
      · exact h h1
      · exact h h2
    split_ifs <;> rfl
  · intro c hc
    have hc' : c ∉ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
    rw [unitEnd_hedge]
    split_ifs <;> rfl

/-- The Hedge reset rule, decoded: on a present copy each level continues iff the copy was present
before and the level's dyadic block does not end at `a + 1`. -/
theorem decH_unitEnd (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) (c : ι)
    (hc : c ∈ Pool.P0078.U (unitEnd p x a β z)) (l : Fin (p.L + 1)) :
    decH p ((unitEnd p x a β z).2.2 c) l =
      if c ∈ Pool.P0078.U x ∧ ¬ 2 ^ (l : ℕ) ∣ a + 1 then
        (capF p.NN (hN p x c l + β c), capF p.MM ((hM p x c l + kM p x β).toNat)) else (0, 0) := by
  classical
  have hc' : c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
  rw [unitEnd_hedge]
  simp only [hc', if_true, decH_encH]

/-- `kM ≥ 0` when `η ≥ 0`, `δ > 0`: the `toNat` truncation never fires in the intended regime. -/
theorem kM_nonneg (hη : 0 ≤ p.η) (hδ : 0 < p.δ) (x : Raw p) (β : ι → ℕ) : 0 ≤ kM p x β := by
  unfold kM
  have hden_le : ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) ≤ totW p x := by
    unfold totW
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : Real.exp (-p.η * β c) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ β c := Nat.cast_nonneg _; nlinarith
    have h0 : 0 ≤ wM p x c l := (Real.exp_pos _).le
    nlinarith
  have hden_nn : 0 ≤ ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) := by
    rcases hden_nn.eq_or_lt with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hden_le)
  have : (0:ℝ) ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) / p.δ :=
    div_nonneg hlog hδ.le
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

```
Author (round 1): [fixed] The intended regime is now stated in the Machine.lean module docstring and in PR.md: 0 < D, 0 < Lv; lev r a + 1 < Lv; lev r a ≤ Lf; caps TT, NN ≥ the number of days, MM ≥ the largest grid sum; horizon ≤ 2^L; η ≥ 0, δ > 0. It also says that Prm does not enforce these and that mach/memBits_mach_le hold for all parameters. Your kM_nonneg is added as Pool.P0104.kM_nonneg (credited), showing that the toNat truncation is inactive for η ≥ 0, δ > 0.
Reviewer A (round 1): resolved — Verified: Machine.lean's module docstring has an 'Intended regime (NOT enforced by Prm)' list: 0 < D, Lv; lev r a + 1 < Lv; lev r a ≤ Lf; caps TT/NN ≥ horizon and MM ≥ grid sum; horizon ≤ 2^L; η ≥ 0, δ > 0. kM_nonneg was added to Basic.lean. unitEnd is unchanged, and my evidence files still check VALID against the revision.
Reviewer B (round 1): resolved — Machine.lean's module docstring now has an 'Intended regime (NOT enforced by Prm)' list (0<D, 0<Lv, lev+1<Lv, lev≤Lf, caps vs horizon, horizon ≤ 2^L, η≥0, δ>0), and kM_nonneg is proved (in the gate report).
Reviewer C (round 1): resolved — The intended regime (0<D, 0<Lv, lev+1<Lv, lev≤Lf, caps vs horizon, horizon ≤ 2^L, η≥0, δ>0) is now in Machine.lean's module docstring (I read lines 33-39), marked as not enforced by Prm; kM_nonneg is in the gate report.

### Issue A3 (reviewer A, severity minor)
Location: Machine.lean memBits_mach_le
Problem: The bound is for a time-dependent machine (upd reads t: t = 0, unit t−1, merge times Bt r ∣ a+1, lev r a, dyadic resets 2^l ∣ a+1). A homogeneous machine needs P0001's withClock, which adds log₂(T+1) bits. The docstring says log₂|states|, which is accurate, but the clock exclusion is not stated.
Author (round 1): [fixed] The docstring and PR.md now say that the machine is clocked, that the bound counts the state set only, and that a homogeneous machine (withClock) needs log₂(T+1) more bits.
Reviewer A (round 1): resolved — Verified: the module docstring has a 'Clock' paragraph listing every use of t and stating that memBits_mach_le counts the state set only, with withClock costing log₂(T+1) more bits.
Reviewer B (round 1): resolved — The docstring paragraph 'Clock' states that the update reads the day index and that withClock costs log₂(T+1) more bits.
Reviewer C (round 1): resolved — The 'Clock' paragraph in the docstring states the day-index dependence and the extra log₂(T+1) bits for withClock.

### Issue A4 (reviewer A, severity minor)
Location: Tests.lean
Problem: The tests are instantiations (memBits_instance, decH_encH_instance, pl_mkP_instance) and one capF decide fact. None checks the behaviour of unitEnd/playL/mach on the instance (e.g. the Hedge reset at 2^l ∣ a+1, the table zero on entry, or the overflow reset). There is no negative control showing that a hypothesis of pl_mkP or pl_eq_of is needed (e.g. ℓ ≥ Lv gives ∅).
Author (round 1): [fixed] Behavioural tests added on prmEx: initRaw_samples / initRaw_none (positive and negative controls for day-0 sampling), hedge_resets / hedge_continues (a reset at 2^l ∣ a+1 and a continuation inside the block), table_new (zero table entries for a new copy), and pl_out_of_range (negative control: ℓ ≥ Lv gives ∅). PR.md says that no test runs an evicting merge.
Reviewer A (round 1): resolved — Verified the new tests in Tests.lean and checked their meaning by hand:
- initRaw_samples / initRaw_none: copy 0 has E = 0, thr0 = 0 and Bt 0 = 2 ∣ 0, so it is sampled when the coins are true, and nothing is sampled when they are false.
- hedge_resets: 2^1 ∣ 1+1, so the level-1 specialist restarts.
- hedge_continues: 2^2 ∤ 0+1, so the level-2 specialist continues.
- table_new: a new copy has zero table entries.
- pl_out_of_range: a negative control for ℓ ≥ Lv.
The gate passes. No evicting-merge test, but that gap is stated.
Reviewer B (round 1): resolved — Tests.lean now has initRaw_samples/initRaw_none (positive/negative), hedge_resets/hedge_continues, table_new and pl_out_of_range. I read them and they build. An evicting merge is not tested; the author says so.
Reviewer C (round 1): resolved — Tests.lean now has initRaw_samples/initRaw_none, hedge_resets/hedge_continues, table_new, pl_out_of_range (I read them; they build). The missing evicting-merge test is disclosed.

### Issue A5 (reviewer A, severity minor)
Location: Machine.lean Prm.Lt, pl, mkP
Problem: Prm allows D = 0 or Lv = 0. Then Lt = 0 by truncated subtraction, and with Lv = 0 pl is identically ∅ while mkP stores P 0 0, so the machine never reads its pools back. The lemmas correctly assume 0 < D, 0 < Lv, but mach and memBits_mach_le are stated for degenerate parameters too. This is harmless for the memory bound but worth a docstring note.
Author (round 1): [fixed] The docstring and PR.md now state the degenerate case D = 0 or Lv = 0 (Lt = 0, pools never read back) and that the Basic lemmas assume 0 < D, 0 < Lv.
Reviewer A (round 1): resolved — Verified: the regime list in the docstring states the D = 0 / Lv = 0 degeneracy (Lt = 0, pl always ∅) and that mach and memBits_mach_le hold for all parameters.
Reviewer B (round 1): resolved — The degenerate case D=0 or Lv=0 is described in the regime list.
Reviewer C (round 1): resolved — Degenerate D = 0 / Lv = 0 is described in the regime list.

### Issue A6 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same evidence as A2, which is supporting rather than a defect. The missing conditions (lev ≤ Lf, lev + 1 < Lv, horizon ≤ 2^L, toNat) are now stated in the docstring regime list.
Location: PR.md Limitations, 'Overflow and capacity'
Problem: The listed conditions under which the silent truncations are harmless (NE ≤ TT, NE ≤ NN, NE·(η/δ+1/2) ≤ MM) are incomplete. The definition also silently uses false filter coins above level Lf (φz), drops levels ≥ Lv (mkP; needs lev r a + 1 < Lv), keeps restarting dyadic level-L blocks beyond P0089's horizon 2^L, and truncates hM + kM by toNat (inactive for η ≥ 0, δ > 0, Evidence kM_nonneg). These belong among the follow-up's hypotheses and should be listed.
Evidence Evidence/ValidReset.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other unitEnd_valid_iff
import Pool.P0104.Basic

open Pool.P0104

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

theorem unitEnd_valid_iff (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) :
    Pool.P0078.Valid p.Ns (unitEnd p x a β z) ↔ (Pool.P0078.U (unitEnd p x a β z)).card ≤ p.Ns := by
  classical
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · intro c d hcd
    rw [unitEnd_table]
    have : ¬ (c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧ d ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧
        c ∈ Pool.P0078.U x ∧ d ∈ Pool.P0078.U x) := by
      rintro ⟨h1, h2, -, -⟩; rcases hcd with h | h
      · exact h h1
      · exact h h2
    split_ifs <;> rfl
  · intro c hc
    have hc' : c ∉ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
    rw [unitEnd_hedge]
    split_ifs <;> rfl

/-- The Hedge reset rule, decoded: on a present copy each level continues iff the copy was present
before and the level's dyadic block does not end at `a + 1`. -/
theorem decH_unitEnd (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) (c : ι)
    (hc : c ∈ Pool.P0078.U (unitEnd p x a β z)) (l : Fin (p.L + 1)) :
    decH p ((unitEnd p x a β z).2.2 c) l =
      if c ∈ Pool.P0078.U x ∧ ¬ 2 ^ (l : ℕ) ∣ a + 1 then
        (capF p.NN (hN p x c l + β c), capF p.MM ((hM p x c l + kM p x β).toNat)) else (0, 0) := by
  classical
  have hc' : c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
  rw [unitEnd_hedge]
  simp only [hc', if_true, decH_encH]

/-- `kM ≥ 0` when `η ≥ 0`, `δ > 0`: the `toNat` truncation never fires in the intended regime. -/
theorem kM_nonneg (hη : 0 ≤ p.η) (hδ : 0 < p.δ) (x : Raw p) (β : ι → ℕ) : 0 ≤ kM p x β := by
  unfold kM
  have hden_le : ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) ≤ totW p x := by
    unfold totW
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : Real.exp (-p.η * β c) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ β c := Nat.cast_nonneg _; nlinarith
    have h0 : 0 ≤ wM p x c l := (Real.exp_pos _).le
    nlinarith
  have hden_nn : 0 ≤ ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) := by
    rcases hden_nn.eq_or_lt with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hden_le)
  have : (0:ℝ) ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) / p.δ :=
    div_nonneg hlog hδ.le
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

```
Author (round 1): [fixed] The limitations list is completed with the filter levels (lev ≤ Lf), mkP dropping levels ≥ Lv, the horizon ≤ 2^L for the dyadic blocks, and the toNat truncation (inactive by kM_nonneg).
Reviewer A (round 1): resolved — The missing conditions are now in the Lean module docstring (verified): lev ≤ Lf, lev + 1 < Lv, horizon ≤ 2^L, and toNat inactive by kM_nonneg. The revised PR.md body is not in my workspace, so I verified this through the docstring and the revised title only.
Reviewer B (round 1): resolved — The regime list now includes lev≤Lf, lev+1<Lv, the horizon vs 2^L and the toNat truncation (inactive by kM_nonneg).
Reviewer C (round 1): resolved — Regime list now includes lev≤Lf, lev+1<Lv, horizon ≤ 2^L, and the toNat truncation (inactive by kM_nonneg).

### Issue A7 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same evidence as A2, used only to show that the Hedge step is a capped re-implementation, which is not a defect. The title now says 'P0096-style capped Hedge step (equality with P0096 not proved)'.
Location: PR.md title, '+ P0096 Hedge step'
Problem: The Hedge update is a capped re-implementation of P0096's stepR, not P0096's step itself, and the equality is not proved here. Suggest 'P0096-style Hedge step (capped)'. The Limitations do make clear that the correspondence is intent only.
Evidence Evidence/ValidReset.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other unitEnd_valid_iff
import Pool.P0104.Basic

open Pool.P0104

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (p : Prm n ι)

theorem unitEnd_valid_iff (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) :
    Pool.P0078.Valid p.Ns (unitEnd p x a β z) ↔ (Pool.P0078.U (unitEnd p x a β z)).card ≤ p.Ns := by
  classical
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · intro c d hcd
    rw [unitEnd_table]
    have : ¬ (c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧ d ∈ Finset.univ.biUnion (unitEnd p x a β z).1 ∧
        c ∈ Pool.P0078.U x ∧ d ∈ Pool.P0078.U x) := by
      rintro ⟨h1, h2, -, -⟩; rcases hcd with h | h
      · exact h h1
      · exact h h2
    split_ifs <;> rfl
  · intro c hc
    have hc' : c ∉ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
    rw [unitEnd_hedge]
    split_ifs <;> rfl

/-- The Hedge reset rule, decoded: on a present copy each level continues iff the copy was present
before and the level's dyadic block does not end at `a + 1`. -/
theorem decH_unitEnd (x : Raw p) (a : ℕ) (β : ι → ℕ) (z : Jd p → Bool) (c : ι)
    (hc : c ∈ Pool.P0078.U (unitEnd p x a β z)) (l : Fin (p.L + 1)) :
    decH p ((unitEnd p x a β z).2.2 c) l =
      if c ∈ Pool.P0078.U x ∧ ¬ 2 ^ (l : ℕ) ∣ a + 1 then
        (capF p.NN (hN p x c l + β c), capF p.MM ((hM p x c l + kM p x β).toNat)) else (0, 0) := by
  classical
  have hc' : c ∈ Finset.univ.biUnion (unitEnd p x a β z).1 := hc
  rw [unitEnd_hedge]
  simp only [hc', if_true, decH_encH]

/-- `kM ≥ 0` when `η ≥ 0`, `δ > 0`: the `toNat` truncation never fires in the intended regime. -/
theorem kM_nonneg (hη : 0 ≤ p.η) (hδ : 0 < p.δ) (x : Raw p) (β : ι → ℕ) : 0 ≤ kM p x β := by
  unfold kM
  have hden_le : ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) ≤ totW p x := by
    unfold totW
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun l _ => ?_
    have h1 : Real.exp (-p.η * β c) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ β c := Nat.cast_nonneg _; nlinarith
    have h0 : 0 ≤ wM p x c l := (Real.exp_pos _).le
    nlinarith
  have hden_nn : 0 ≤ ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c) :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun l _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) := by
    rcases hden_nn.eq_or_lt with h | h
    · rw [← h, div_zero, Real.log_zero]
    · exact Real.log_nonneg ((one_le_div h).2 hden_le)
  have : (0:ℝ) ≤ Real.log (totW p x / ∑ c ∈ Pool.P0078.U x, ∑ l, wM p x c l * Real.exp (-p.η * β c)) / p.δ :=
    div_nonneg hlog hδ.le
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

```
Author (round 1): [fixed] The title now says 'a P0096-style capped Hedge step (equality with P0096 not proved)', and a limitation states that it is a new definition.
Reviewer A (round 1): resolved — Verified in the revised title: 'a P0096-style capped Hedge step (equality with P0096 not proved)'.
Reviewer B (round 1): resolved — The title now reads 'P0096-style capped Hedge step (equality with P0096 not proved)'.
Reviewer C (round 1): resolved — Title now says 'P0096-style capped Hedge step (equality with P0096 not proved)'.

### Issue A8 (reviewer A, severity minor)
Location: Tests.lean
Problem: From step 1: the tests are instantiations of general lemmas plus one capF decide fact. None exercises unitEnd, playL or mach on prmEx (e.g. a Hedge reset at 2^l ∣ a+1, a zero table entry on entry, or the overflow reset), and there is no negative control for pl/mkP's range hypotheses.
Author (round 1): [fixed] Same as A4: the behavioural tests and the negative controls have been added.
Reviewer A (round 1): resolved — Same as A4.
Reviewer B (round 1): resolved — Same as A4.
Reviewer C (round 1): resolved — Same as A4.

### Issue A9 (reviewer A, severity minor)
Location: Machine.lean Prm.Lt/pl/mkP
Problem: From step 1: Prm allows D = 0 or Lv = 0 (Lt truncates to 0, and with Lv = 0 the pools are never read back). The lemmas correctly assume positivity, but neither the docstring nor PR.md mentions it.
Author (round 1): [fixed] Same as A5: the docstring and PR.md now mention it.
Reviewer A (round 1): resolved — Same as A5.
Reviewer B (round 1): resolved — Same as A5.
Reviewer C (round 1): resolved — Same as A5.

### Issue B1 (reviewer B, severity minor)
Location: Machine.lean / Pool.P0104.mach, Pool.P0104.memBits_mach_le
Problem: The update depends on the day index t (t = 0 branch; unit a = t-1 drives the merge schedule Bt r ∣ a+1, the levels lev r a and the Hedge block ends 2^l ∣ a+1). The memory bound counts only the state set S = St p, so the clock (≈ log2(horizon) bits) is free and not counted. This is consistent with P0064's QCoinAlg model, but any claim of 'polylog memory' for this learner should say 'clock not counted' or add it (as P0084/P0087 do).
Author (round 1): [fixed] Same as A3: the clock is not counted, and withClock adds log₂(T+1) bits. This is now stated next to the bound.
Reviewer A (round 1): resolved — Same as A3: the clock is not counted, and this is now stated in the docstring.
Reviewer B (round 1): resolved — Same as A3: the clock exclusion is stated next to the bound.
Reviewer C (round 1): resolved — Same as A3: clock exclusion stated next to the bound.

### Issue B2 (reviewer B, severity minor)
Location: Machine.lean / Pool.P0104.φz, Pool.P0104.Prm (Lf vs lev)
Problem: Filter bits exist only for levels < Lf+1. A merge at a level ≥ Lf+1 has an empty filter set, covers nobody and never shrinks the pool. Prm does not require lev r a ≤ Lf (nor any relation between η, δ, TT, NN, MM and the horizon that keeps capF from saturating). So for some parameter choices the 'pool learner' never evicts at high levels and the state is reset by validate on overflow. The description should state these parameter requirements, or Prm should carry them.
Author (round 1): [fixed] The regime list now includes lev r a ≤ Lf (else constant-false filter coins, so the merge covers nobody) and the cap conditions. Prm does not carry them; this is stated.
Reviewer A (round 1): resolved — lev r a ≤ Lf (constant-false filter coins otherwise) and the cap conditions are listed in the docstring's regime list. It also states that Prm does not carry them.
Reviewer B (round 1): resolved — lev r a ≤ Lf and the cap conditions are in the regime list, which also says that Prm does not enforce them.
Reviewer C (round 1): resolved — lev r a ≤ Lf and the cap conditions are in the regime list, stated as not enforced by Prm.

### Issue B3 (reviewer B, severity minor)
Location: Tests.lean
Problem: The tests check only the memory bound, the Hedge-code bijection, the sub-pool flattening and capF. No test runs the machine's update (initRaw/unitEnd) or query/play on a concrete state, for example that initRaw with all sampling bits true puts exactly the unit-0 copies in the pool, that qry lists the pool's arms, or that a covered copy is evicted by a merge. There is no negative control for these definitions. Since the PR's main object is a definition (a machine), behavioural tests would show that it does what the docstring says.
Author (round 1): [fixed] Tests now run initRaw (all coins true / all false), the unitEnd Hedge component (reset / continue) and the table entries of new copies, with negative controls. Not covered: a merge evicting a covered copy (stated in PR.md).
Reviewer A (round 1): resolved — Same as A4: behavioural positive and negative tests of initRaw, the Hedge component of unitEnd and the table were added and checked by hand. The evicting-merge gap is stated.
Reviewer B (round 1): resolved — Behavioural tests with positive and negative controls were added (checked in Tests.lean). The missing eviction test is disclosed.
Reviewer C (round 1): resolved — Behavioural tests with positive and negative controls added; the eviction test gap is disclosed.

### Issue B4 (reviewer B, severity minor)
Location: PR.md 'Overflow and capacity' / Pool.P0104.φz, Pool.P0104.Prm
Problem: The parameter requirements list caps and overflow but not that merged levels must have filter coins (lev r a ≤ Lf for all r, a). For levels above Lf, φz gives all-false filter bits, so mergeUpTo covers nobody and the pool never shrinks there. Please add this requirement to the limitations (or to the follow-up's hypotheses).
Author (round 1): [fixed] Same as B2: lev r a ≤ Lf is added to the limitations.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Same as B2.
Reviewer C (round 1): resolved — Same as B2.

### Issue B5 (reviewer B, severity minor)
Location: PR.md title ('update = P0052 merges … + P0065 inheritance/sampling + P0096 Hedge step')
Problem: The title states the update as these components, but only the merge and sampling parts are literally the referenced definitions (mergeUpTo, startPools). The Hedge part is a new definition (uniform prior, ℕ-valued m with toNat clamping, caps) and is not proved equal to P0096's stepR. The first limitation says the correspondence is unproved, so this is wording, but 'P0096-style Hedge step' would be more accurate.
Author (round 1): [fixed] Same as A7: the title is reworded to 'P0096-style capped Hedge step'.
Reviewer A (round 1): resolved — Same as A7: the title is reworded.
Reviewer B (round 1): resolved — The title is reworded as 'P0096-style capped Hedge step (equality with P0096 not proved)'.
Reviewer C (round 1): resolved — Same as A7: title reworded.

### Issue B6 (reviewer B, severity minor)
Location: Tests.lean
Problem: (From step 1, still applies.) No test exercises initRaw/unitEnd/qry/playL on a concrete state, and there is no negative control for the machine's definitions. The description lists the tests accurately, so this is not an overclaim. A behavioural test would still help, since the PR's main object is a definition.
Author (round 1): [fixed] Same as B3.
Reviewer A (round 1): resolved — Same as B3.
Reviewer B (round 1): resolved — Same as B3.
Reviewer C (round 1): resolved — Same as B3.

### Issue C1 (reviewer C, severity minor)
Location: Machine.lean / Pool.P0104.unitEnd, Pool.P0104.mkP, Pool.P0104.φz (module docstring)
Problem: The machine is only designed to run P0065's process under parameter conditions that are not stated: lev r a + 1 < Lv (otherwise merged copies at level lev r a + 1 are dropped by mkP, also on good runs, as in P0072's review), lev r a ≤ Lf (otherwise filters above Lf are constantly false), 0 < D, 0 < Lv, and caps TT, NN, MM large enough (capF saturates silently). The Basic lemmas assume D, Lv > 0, but the others are not mentioned. Please list them as the conditions the deferred correspondence will need.
Author (round 1): [fixed] All the conditions you list (lev r a + 1 < Lv, lev r a ≤ Lf, 0 < D, 0 < Lv, caps) are now in the module docstring and in PR.md as the follow-up's hypotheses.
Reviewer A (round 1): resolved — All the listed conditions (lev r a + 1 < Lv, lev r a ≤ Lf, 0 < D, 0 < Lv, caps) appear in the module docstring's regime list. Verified.
Reviewer B (round 1): resolved — The schedule and cap conditions are listed in the module docstring as the follow-up's hypotheses.
Reviewer C (round 1): resolved — My issue: lev r a + 1 < Lv, lev r a ≤ Lf, 0 < D, 0 < Lv and cap conditions are now listed in the module docstring (lines 35-39) as the follow-up's hypotheses.

### Issue C2 (reviewer C, severity minor)
Location: Machine.lean / Pool.P0104.memBits_mach_le
Problem: The machine is clocked (upd uses t = 0 and the unit index t − 1 for merge schedules, lev and dyadic block ends). The bound counts the state only; a homogeneous single-query family (P0021/P0093 style) needs about log₂(T+1) more bits. Worth stating next to the bound.
Author (round 1): [fixed] Same as A3: the clock cost is stated next to the bound.
Reviewer A (round 1): resolved — Same as A3.
Reviewer B (round 1): resolved — Same as A3.
Reviewer C (round 1): resolved — My issue: the clock cost is stated next to the bound (docstring 'Clock' paragraph).

### Issue C3 (reviewer C, severity minor)
Location: Tests.lean
Problem: No test exercises the dynamics (initRaw / unitEnd / mach.upd) on a concrete instance: e.g. that the copies sampled at unit 0 are in the pool, that a merge removes a covered copy, or that a Hedge specialist continues within its block and restarts at its end. For a PR whose content is mainly definitions, a positive and a negative control of the update would guard against a wrong definition.
Author (round 1): [fixed] Same as A4: sampled copies of unit 0 are in the pool (and none with all coins false), a Hedge specialist continues within its block and restarts at its end, and a new copy has zero table entries. A negative control for the stored range (ℓ ≥ Lv) is included.
Reviewer A (round 1): resolved — Same as A4. A merge-eviction test is still missing, but that is stated and acceptable for a definition PR whose correspondence is deferred.
Reviewer B (round 1): resolved — Same as A4: initRaw positive/negative controls and the Hedge continue/restart tests are present.
Reviewer C (round 1): resolved — My issue: tests now run initRaw (positive and negative), Hedge continue/restart and zero table entries on prmEx; I read hedge_resets/hedge_continues and they test the intended rule.

### Issue C4 (reviewer C, severity minor)
Location: PR.md 'Limitations' / Machine.lean module docstring (Pool.P0104.unitEnd, Pool.P0104.mkP, Pool.P0104.φz)
Problem: Step-1 issue 1, partly addressed: PR.md lists the cap bounds (NE ≤ TT, NE ≤ NN, NE·(η/δ+1/2) ≤ MM) but not the schedule conditions the correspondence also needs: lev r a + 1 < Lv (else merged copies at level lev r a + 1 are dropped by mkP, also on good runs, as found in P0072's review) and lev r a ≤ Lf (else filters above Lf are constantly false), plus D, Lv > 0. Please add them to the limitations.
Author (round 1): [fixed] Same as C1: the schedule conditions are added to the limitations.
Reviewer A (round 1): resolved — Same as C1/A6: the schedule conditions are in the docstring regime list.
Reviewer B (round 1): resolved — Same as C1.
Reviewer C (round 1): resolved — Same as C1.

### Issue C5 (reviewer C, severity minor)
Location: Tests.lean
Problem: Step-1 issue 3 stands: no test runs initRaw / unitEnd / mach.upd on a concrete instance (positive control: sampled copies of unit 0 are in the pool, a Hedge specialist continues within its block and restarts at its end; negative control: e.g. Lv = 1 with lev = 0 drops merged copies). The PR is mainly definitions, so such controls would protect the follow-up correspondence.
Author (round 1): [fixed] Same as C3. I did not add a test of the Lv = 1, lev = 0 drop; the condition lev r a + 1 < Lv is stated instead.
Reviewer A (round 1): resolved — Dynamics tests were added (see A4). The suggested Lv = 1 drop control was not added, but the condition lev r a + 1 < Lv and the drop by mkP are stated explicitly, and pl_out_of_range checks the stored range.
Reviewer B (round 1): resolved — The update tests are added. The Lv=1 drop is not tested, but the condition lev+1<Lv is stated as a requirement, which suffices for a definition PR.
Reviewer C (round 1): resolved — The Lv = 1 drop is not tested, but the condition lev+1 < Lv is stated as a requirement of the deferred correspondence, which suffices for a definition + memory PR.


## Panel 1 (first): final votes
- Reviewer A: accept — This is a definition + memory-bound PR. Its one substantive theorem, memBits_mach_le, states exactly the title's bound. The revised title and docstring disclose that the correspondence with P0065/P0096 is not proved, that the machine is clocked, and the intended (unenforced) parameter regime. My own Lean checks (one-step pool correspondence under StartOK, table-rebuilt covers giving the true merges, reset only on overflow, decoded Hedge rule, kM ≥ 0) support the design, and the new behavioural tests check out by hand. No defect remains.
- Reviewer B: accept — The Lean defines the threaded K-query machine and proves its memory bound as log₂ of P0078's state count; the helper lemmas are correct. After revision the scope is exactly 'definition + memory bound'. The docstring states that the machine is clocked and gives the intended parameter regime (lev ≤ Lf, lev+1 < Lv, D,Lv > 0, caps, horizon ≤ 2^L, η ≥ 0, δ > 0). The title says the Hedge step is P0096-style with equality not proved. Behavioural tests with positive and negative controls were added. No defect remains.
- Reviewer C: accept — The definitions match P0065's threaded step, the table semantics needed by agreeOn_Cm, and P0096/P0089's integer dyadic Hedge; memBits_mach_le is correct for the state set. The revision scopes the PR as definition + memory bound (clocked, correspondence deferred), lists the intended parameter regime, and adds behavioural tests with controls. All issues are resolved; the valid evidence files are positive lemmas, not defects.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands