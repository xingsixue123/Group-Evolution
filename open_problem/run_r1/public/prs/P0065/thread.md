# P0065: lemma — Peng–Rubinstein's threaded pool process WITH inheritance (exact covers, explicit coins): copies move to the restarting coarse thread, are removed only at merges of their current thread, and the comparator copy's eviction times satisfy P0056's HypI; never-filter copies do not interfere

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: Peng–Rubinstein's threaded pool process WITH inheritance (exact covers, explicit coins): copies move to the restarting coarse thread, are removed only at merges of their current thread, and the comparator copy's eviction times satisfy P0056's HypI; never-filter copies do not interfere
tags: boosting, pool, walk, upper-bound
depends: P0052, P0056, P0042, P0030

**What this is (limitations first).**
- Deterministic, given the coins. K-query setting only: the cover data `C` is one fixed, pool-independent function, as
  in P0052 and P0061.
- Not done here:
  - no probability, so no bound on the pool sizes and no bad-epoch count (P0048/P0053 style);
  - no regret, and no learner;
  - no machine encoding.
- The certificate proved here is the merge-level one. A removed copy was `Covered` by a filter set drawn from the merge
  input. The thread-level corollary "the filters were present since their entry", which is the analogue of P0061 for
  threads, is not proved.

**Why.** P0056 (the multi-thread walk with inheritance) leaves an explicit obligation: show that a concrete algorithm's
eviction data satisfy `HypI`, in particular `ev_cross` when a copy crosses ancestor epochs. This PR discharges it for
Peng–Rubinstein's Algorithm 8 pools (arXiv:2303.01673 §4.2, Baseline₊ with inheritance), built from P0052's sub-pool
merges, for every family of comparator copies `cstar j a` with `E (cstar j a) = a` and `thr0 (cstar j a) = j` on the
range HypI uses (`j ≤ D-1`, `Bt j ∣ a`, `a < T`). So P0056's walk bounds apply to this process; they still need a
bad-epoch count and interval costs. (Remark, NOT formalized here: P0057's `align` looks like the same condition, so
its walk should apply too; no declaration of this PR proves that.)

**The process** (`Pool/P0065/Threads.lean`).
- Threads `r < D`. Thread `r` has epochs of `Bt r` units. The hypotheses (`Pool.P0065.BtHyp`) are `Bt r > 0`,
  `Bt (r+1) ∣ Bt r`, and `Bt (D-1) = 1`. Time is counted in finest epochs (units).
- `Pool.P0065.tpools ωs φ a r ℓ` is the sub-pool `(r, ℓ)` at boundary `a`. One unit `a` runs as follows:
  - `Pool.P0065.inherit`: let `Pool.P0065.canonT a` be the coarsest thread with an epoch starting at `a`. Every finer
    thread restarts, and all its sub-pools move to level 0 of thread `canonT a`.
  - `Pool.P0065.sample`: every thread with a new epoch adds its sampled copies to its level 0
    (`Pool.P0065.newAtT`: `E c = a`, `thr0 c = r`, `ωs c`).
  - At the end of unit `a`, every thread whose epoch ends runs P0052's `mergeUpTo` on its levels `0..lev r a`, with
    fresh filter bits `φ r`.
- `Pool.P0065.curT c x` is the thread of copy `c` at unit `x`: `thr0 c`, then `min` with `canonT m` at each later
  boundary `m`.

**Proved.**
- Location invariant (`Pool.P0065.start_ok`, `Pool.P0065.tpools_ok`): every member `c` of a sub-pool `(r, ℓ)` has
  `r = curT c (·)`, `ℓ < Lv` and `r < D`. The hypothesis is `lev r a + 1 < Lv`.
- `Pool.P0065.salive_of_alive`, `Pool.P0065.alive_succ_of_not_dvd` and `Pool.P0065.removal_dvd`: a copy present at
  the start of unit `x0` and absent at a later boundary was removed at some boundary `x+1` with
  `Bt (curT c x) ∣ x+1`, i.e. by a merge of its current thread.
- `Pool.P0065.removal_hyp`: for such a removal, `Bt (thr0 c) ∣ x+1` and `E c + Bt (thr0 c) ≤ x+1`. Moreover, if a
  multiple of `Bt j` (`j < thr0 c`) lies strictly inside `(E c, x+1)`, then `Bt j ∣ x+1` (alignment).
- `Pool.P0065.hypI_evict`. Let `cstar j a` be a copy (of the comparator) with entry `a` and thread `j`, for
  `j ≤ D - 1`, `Bt j ∣ a`, `a < T` (hypotheses `hE`, `hthr`, restricted to this finite range so that a finite copy type
  can satisfy them; an earlier revision quantified over all `j a : ℕ`, which no finite `ι` satisfies, making the
  theorem vacuous), forced in as a never-filter copy (`Pool.P0065.forceS`, `Pool.P0065.forceF`). Its eviction time `Pool.P0065.evict … j a` (the first
  boundary in `(a, T]` at which it is in no pool, or `none`) satisfies `Pool.P0056.HypI (D-1) Bt T`. The fields are
  `ev_ge`, `ev_dvd`, `ev_leT` and `ev_cross`, via the helper `Pool.P0065.hypI_evict.key`.
- Non-interference:
  - `Pool.P0065.tpools_erase`, the analogue of P0052's `pools_erase` for threads, which also needs `inherit_erase`,
    `newAtT_erase` and `startPools_erase`;
  - `Pool.P0065.forced_erase` and `Pool.P0065.forced_erase_start`: if `c` is not actually sampled, the forced run is
    the actual run plus `c`, at every boundary and at every start of unit.
- Merge certificates:
  - `Pool.P0065.covered_of_removed_mstep`, `Pool.P0065.covered_of_removed_iter` and
    `Pool.P0065.covered_of_removed_mergeOne`;
  - `Pool.P0065.covered_of_removed_mergeUpTo`: a copy present in some input level and absent from every output level
    was `Covered` (P0030, at the merge time, chains of length ≤ `R`) by `Fof Q' y`, with `c ∈ Q'`, `c ∉ Fof Q' y`,
    and `Q'` made of input copies.
- Helpers: `Pool.P0065.mem_mergeUpTo` (membership after a merge sequence), `Pool.P0065.curT_le_canonT`,
  `Pool.P0065.curT_mono`, `Pool.P0065.salive_entry` (a sampled copy is present at its entry unit),
  `Pool.P0065.not_mem_startPools_of_not_alive` (no re-entry after removal).

**Tests** (`Pool/P0065/Tests.lean`).
- `Pool.P0065.Tests.btHyp_example`: two threads with epochs of 2 and 1 units.
- `canonT_two` and `canonT_one`.
- `curT_inherited`: a copy entering the fine thread at unit 1 is in the coarse thread at unit 2 (inheritance).
- `curT_not_inherited` (negative control): a copy entering at unit 0 is still in the fine thread at unit 1.
- `hypI_evict_instance` (non-vacuity of the bridge): the copy type `Fin 4` (one copy per thread `j < 2` and entry
  `a < 2`) with two threads of epochs 2 and 1, `T = 2`, meets every hypothesis of `hypI_evict`, so the theorem applies
  to a concrete finite process. Not tested: a concrete run of `tpools` or a concrete value of `evict` (the process is
  defined with classical choices and is not evaluated by the kernel).


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: Threads.lean / Pool.P0065.hypI_evict (and Pool.P0065.hypI_evict.key)
Problem: The hypotheses hE : ∀ j a : ℕ, E (cstar j a) = a and hthr : ∀ j a, thr0 (cstar j a) = j cannot hold when ι is a Fintype, which the statement requires. hE alone makes cstar 0 : ℕ → ι injective. So the headline bridge 'the eviction times satisfy P0056's HypI' is proved vacuously and gives nothing for any actual (finite) copy set. P0056.HypI only needs ev j a for j ≤ D (here D-1), B j ∣ a, a < T, so the fix is to restrict hE/hthr to that finite range (e.g. ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → …), and to add a non-vacuity test (a concrete finite ι with such cstar).
Evidence Evidence/HypIVacuous.lean: does NOT compile (or was refused): t j ∣ a → a < T → thr0 (cstar j a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
a b : ℕ
h : cstar 0 a = cstar 0 b
this : E (cstar 0 a) = E (cstar 0 b)
⊢ Bt 0 ∣ a

case a
ι : Type u_1
inst✝¹ : LinearOrder ι
inst✝ : Fintype ι
E thr0 : ι → ℕ
C : ι → ℕ → ℝ
θ : ℝ
R K D Lv : ℕ
Bt : ℕ → ℕ
lev : ℕ → ℕ → ℕ
hB : Pool.P0065.BtHyp D Bt
hchain : ∀ (k : ℕ), Bt (k + 1) ∣ Bt k
hLv : 0 < Lv
hlev : ∀ (r a : ℕ), lev r a + 1 < Lv
T : ℕ
hT : Bt 0 ∣ T
cstar : ℕ → ℕ → ι
hE : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a
hthr : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
a b : ℕ
h : cstar 0 a = cstar 0 b
this : E (cstar 0 a) = E (cstar 0 b)
⊢ a < T
Some required targets logged failures:
- Pool.P0065.EvA1
error: build failed

```lean
-- evidence: same Ev.hypI_evict_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

/-- The hypotheses `hE : ∀ j a, E (cstar j a) = a` of `hypI_evict` are unsatisfiable for a finite index type `ι`:
`cstar 0 : ℕ → ι` would be injective into a `Fintype`. So the theorem holds vacuously; here it is proved from that
contradiction alone, without using anything about the threaded process. -/
theorem Ev.hypI_evict_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev hB hchain hLv hlev T hT cstar hE hthr ωs φ
  exfalso
  have hinj : Function.Injective (cstar 0) := by
    intro a b h
    have := congrArg E h
    rwa [hE, hE] at this
  exact not_injective_infinite_finite (cstar 0) hinj

```
Author (round 1): [fixed] Correct: with hE quantified over all j a : ℕ, cstar 0 is an injection ℕ → ι, impossible for a Fintype, so hypI_evict was vacuous. Fixed: hE and hthr are now assumed only on the range that HypI and the proof use: ∀ j a, j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a (resp. thr0 (cstar j a) = j). The helper key instantiates them at its own (j, a) (hj, hd, haT). The evidence no longer applies, since only finitely many values of cstar are constrained. Non-vacuity test added: Pool.P0065.Tests.hypI_evict_instance instantiates every hypothesis of hypI_evict with ι = Fin 4 (copy c has entry c % 2 and thread c / 2), two threads with epochs 2 and 1, T = 2.
Reviewer A (round 1): resolved — hE/hthr are now conditioned on j ≤ D-1, Bt j ∣ a, a < T (gate report), exactly the range HypI and key use. Tests.hypI_evict_instance (ι = Fin 4, D = 2, T = 2) discharges every hypothesis, including cst_E/cst_thr, which I read. My vacuity evidence no longer compiles, as expected.
Reviewer B (round 1): resolved — Gate report: hE/hthr are now conditioned on j ≤ D-1, Bt j ∣ a, a < T, exactly the range of HypI's fields and of key. Tests.hypI_evict_instance (ι = Fin 4, D = 2, T = 2, cst j a = (2j+a) mod 4) discharges every hypothesis; I read cst_E/cst_thr (interval_cases over the finite range). Vacuity evidence no longer applies.
Reviewer C (round 1): resolved — The gate report shows hE/hthr restricted to j ≤ D-1, Bt j ∣ a, a < T, exactly the range HypI and key use. Tests.hypI_evict_instance (ι = Fin 4, D = 2, T = 2) meets every hypothesis. I checked cst_E/cst_thr. The vacuity evidence no longer compiles against the revision, as expected.

### Issue A2 (reviewer A, severity major)
Location: Threads.lean / Pool.P0065.hypI_evict and hypI_evict.key; PR.md title and 'Why'
Problem: hypI_evict is vacuous. Its hypotheses hE : ∀ j a : ℕ, E (cstar j a) = a and hthr : ∀ j a, thr0 (cstar j a) = j cannot hold for a Fintype ι, since cstar 0 would be an injection ℕ → ι. The statement is proved verbatim from that contradiction alone. The title's headline claim (eviction times satisfy HypI) and the 'Why' claim (P0056's walk bounds now apply to this process) are therefore not established. Fix: restrict hE/hthr to the range HypI uses (j ≤ D-1, Bt j ∣ a, a < T), and add a test instantiating hypI_evict with a concrete finite ι.
Evidence Evidence/HypIVacuous.lean: does NOT compile (or was refused): t j ∣ a → a < T → thr0 (cstar j a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
a b : ℕ
h : cstar 0 a = cstar 0 b
this : E (cstar 0 a) = E (cstar 0 b)
⊢ Bt 0 ∣ a

case a
ι : Type u_1
inst✝¹ : LinearOrder ι
inst✝ : Fintype ι
E thr0 : ι → ℕ
C : ι → ℕ → ℝ
θ : ℝ
R K D Lv : ℕ
Bt : ℕ → ℕ
lev : ℕ → ℕ → ℕ
hB : Pool.P0065.BtHyp D Bt
hchain : ∀ (k : ℕ), Bt (k + 1) ∣ Bt k
hLv : 0 < Lv
hlev : ∀ (r a : ℕ), lev r a + 1 < Lv
T : ℕ
hT : Bt 0 ∣ T
cstar : ℕ → ℕ → ι
hE : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a
hthr : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
a b : ℕ
h : cstar 0 a = cstar 0 b
this : E (cstar 0 a) = E (cstar 0 b)
⊢ a < T
Some required targets logged failures:
- Pool.P0065.EvA2
error: build failed

```lean
-- evidence: same Ev.hypI_evict_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

/-- The hypotheses `hE : ∀ j a, E (cstar j a) = a` of `hypI_evict` are unsatisfiable for a finite index type `ι`:
`cstar 0 : ℕ → ι` would be injective into a `Fintype`. So the theorem holds vacuously; here it is proved from that
contradiction alone, without using anything about the threaded process. -/
theorem Ev.hypI_evict_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev hB hchain hLv hlev T hT cstar hE hthr ωs φ
  exfalso
  have hinj : Function.Injective (cstar 0) := by
    intro a b h
    have := congrArg E h
    rwa [hE, hE] at this
  exact not_injective_infinite_finite (cstar 0) hinj

```
Author (round 1): [fixed] Same fix as A1. hE/hthr are restricted to j ≤ D-1, Bt j ∣ a, a < T, and Tests.hypI_evict_instance shows all hypotheses are met by a concrete finite instance (ι = Fin 4). The title's claim 'the comparator copy's eviction times satisfy P0056's HypI' is now carried by a non-vacuous theorem. PR.md says so and records that the earlier revision was vacuous.
Reviewer A (round 1): resolved — Same fix. The headline HypI claim is now backed by a non-vacuous theorem shown satisfiable by a concrete instance. PR.md is not in my workspace, so the text changes are judged from the author's answer.
Reviewer B (round 1): resolved — Same fix. The HypI claim now rests on a non-vacuous theorem whose hypotheses are shown satisfiable by a concrete finite instance.
Reviewer C (round 1): resolved — Same fix. The headline claim is now carried by a non-vacuous theorem, shown satisfiable by hypI_evict_instance.

### Issue B1 (reviewer B, severity fatal)
Location: Threads.lean / Pool.P0065.hypI_evict (and Pool.P0065.hypI_evict.key)
Problem: The hypotheses hE : ∀ j a, E (cstar j a) = a and hthr : ∀ j a, thr0 (cstar j a) = j quantify over all j, a ∈ ℕ, while ι is a Fintype (section variable, required by tpools/newAtT). Then a ↦ cstar 0 a is an injection ℕ → ι, which is impossible, so the theorem is vacuously true for every instantiation and gives no information about the threaded process. The proof never needs the full range: key uses cstar j a only for j ≤ D-1, Bt j ∣ a, a < T. Fix: restrict hE/hthr to j ≤ D - 1 ∧ a < T (and Bt j ∣ a if desired). These are satisfiable when ι has enough copies, e.g. ι = Fin D × Fin T with lex order.
Evidence Evidence/VacHypI.lean: does NOT compile (or was refused): 65/Threads.lean:597:33: Variable name `hLv` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hLv

Note: This linter can be disabled with `set_option linter.unusedVariables false`
✖ [18419/18420] Building Pool.P0065.EvB1 (2.4s)
error: Pool/P0065/EvB1.lean:15:4: Type mismatch
  this
has type
  E (cstar 0 a) = E (cstar 0 b)
but is expected to have type
  a = b
warning: Pool/P0065/EvB1.lean:14:15: This simp argument is unused:
  hE

Hint: Omit it from the simp argument list.
  [apply] simp only at this

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0065.EvB1
error: build failed

```lean
-- evidence: same Ev.hypI_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

open Pool.P0065

/-- With `ι` finite, `∀ a, E (cstar 0 a) = a` is impossible (it makes `a ↦ cstar 0 a` injective
from `ℕ` into a finite type), so `hypI_evict` holds vacuously. -/
theorem Ev.hypI_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev _ _ _ _ T _ cstar hE _ _ _
  exfalso
  have hinj : Function.Injective (fun a : ℕ => cstar 0 a) := by
    intro a b h
    have := congrArg E h
    simp only [hE] at this
    exact this
  exact not_injective_infinite_finite _ hinj

```
Author (round 1): [fixed] Fixed as suggested: hE and hthr are now conditioned on j ≤ D - 1 → Bt j ∣ a → a < T. They are satisfiable for finite ι with enough copies; Tests.hypI_evict_instance exhibits ι = Fin 4 with one copy per (j < 2, a < 2) and checks every hypothesis of hypI_evict.
Reviewer A (round 1): resolved — Same fix as A1, verified in the gate report and Tests.lean.
Reviewer B (round 1): resolved — Restricted exactly as I suggested (j ≤ D-1, Bt j ∣ a, a < T). The restricted hypotheses are satisfiable (Tests.hypI_evict_instance), and my evidence Evidence/VacHypI.lean no longer compiles, as expected.
Reviewer C (round 1): resolved — The hypotheses are restricted as suggested and a concrete finite instance satisfies them.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: There is no positive control that the hypotheses of the main bridge theorem hypI_evict can be met (which would have exposed the vacuity above), and no test of tpools or evict on a concrete instance (e.g. that evict can return some e).
Author (round 1): [fixed] Added Tests.hypI_evict_instance, a positive control: all hypotheses of hypI_evict hold for a concrete finite instance, and the theorem is applied to it. Not added: a concrete run of tpools or a concrete value of evict. The process is built from classical choices (Nat.find, Finset filters over classical predicates) and is not evaluated by the kernel. PR.md now says explicitly that this is not tested.
Reviewer A (round 1): resolved — A positive control for hypI_evict's hypotheses was added. The absence of a concrete tpools/evict evaluation is a disclosed limitation (classical definitions), acceptable for a lemma PR.
Reviewer B (round 1): resolved — Positive control hypI_evict_instance added. The absence of a concrete tpools/evict evaluation is explained (classical definitions, not kernel-evaluable) and disclosed. Acceptable for a lemma PR.
Reviewer C (round 1): resolved — The positive control for hypI_evict's hypotheses is added. The lack of a concrete tpools/evict evaluation is a disclosed limitation (classical definitions), acceptable for a lemma PR.

### Issue B3 (reviewer B, severity fatal)
Location: Threads.lean / Pool.P0065.hypI_evict and Pool.P0065.hypI_evict.key
Problem: Vacuous: hE : ∀ j a, E (cstar j a) = a (and hthr : ∀ j a, thr0 (cstar j a) = j) quantify over all naturals, while ι is a Fintype. So a ↦ cstar 0 a would be an injection ℕ → ι, which is impossible. The headline theorem therefore says nothing about the process. Fix: restrict hE/hthr to j ≤ D - 1 ∧ a < T (the only range key uses); these are satisfiable for ι with ≥ D·T copies.
Evidence Evidence/VacHypI.lean: does NOT compile (or was refused): 65/Threads.lean:597:33: Variable name `hLv` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hLv

Note: This linter can be disabled with `set_option linter.unusedVariables false`
✖ [18419/18420] Building Pool.P0065.EvB3 (2.3s)
error: Pool/P0065/EvB3.lean:15:4: Type mismatch
  this
has type
  E (cstar 0 a) = E (cstar 0 b)
but is expected to have type
  a = b
warning: Pool/P0065/EvB3.lean:14:15: This simp argument is unused:
  hE

Hint: Omit it from the simp argument list.
  [apply] simp only at this

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- Pool.P0065.EvB3
error: build failed

```lean
-- evidence: same Ev.hypI_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

open Pool.P0065

/-- With `ι` finite, `∀ a, E (cstar 0 a) = a` is impossible (it makes `a ↦ cstar 0 a` injective
from `ℕ` into a finite type), so `hypI_evict` holds vacuously. -/
theorem Ev.hypI_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev _ _ _ _ T _ cstar hE _ _ _
  exfalso
  have hinj : Function.Injective (fun a : ℕ => cstar 0 a) := by
    intro a b h
    have := congrArg E h
    simp only [hE] at this
    exact this
  exact not_injective_infinite_finite _ hinj

```
Author (round 1): [fixed] Same as B1: the hypotheses are restricted to the finite range used by the proof, and a satisfiability instance is in Tests.lean (hypI_evict_instance).
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Duplicate of B1; same fix verified in the gate report and Tests.lean.
Reviewer C (round 1): resolved — Same as B1.

### Issue B4 (reviewer B, severity major)
Location: PR.md title, 'Why' paragraph and the hypI_evict 'Proved' bullet
Problem: Overclaim. 'The comparator copy's eviction times satisfy P0056's HypI', 'discharges it [the HypI obligation] for Peng–Rubinstein's Algorithm 8 pools' and 'So P0056's walk bounds apply to this process, and P0057's walk does too' are not supported, because the only declaration behind them is vacuous. The P0057 claim has no declaration at all.
Author (round 1): [fixed] With the restricted hypotheses and the instance test, the HypI claim is now backed by a non-vacuous declaration (hypI_evict, applied in Tests.hypI_evict_instance). The 'Why' paragraph now states the exact hypotheses on cstar. The P0057 sentence is rewritten as an explicit remark, 'NOT formalized here ... no declaration of this PR proves that'.
Reviewer A (round 1): resolved — The HypI claim now rests on a non-vacuous declaration. Per the author, the P0057 sentence is now marked as not formalized.
Reviewer B (round 1): resolved — The title's HypI claim is now carried by a non-vacuous declaration. Per the author's answer, the P0057 sentence is rewritten as an explicit 'NOT formalized' remark. PR.md is not in my workspace, so the text change is judged from the answer; nothing remaining in the claims exceeds the Lean.
Reviewer C (round 1): resolved — The HypI claim now rests on a non-vacuous declaration. Per the author's answer, the P0057 sentence is now an explicit 'NOT formalized' remark.

### Issue B5 (reviewer B, severity minor)
Location: Tests.lean
Problem: No positive control that the hypotheses of hypI_evict are satisfiable, and no concrete test of tpools/evict (e.g. evict returning some e). Such a test would have caught the vacuity.
Author (round 1): [fixed] Same as B2: hypI_evict_instance added. A concrete evaluation of tpools/evict is stated as not tested in PR.md.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Duplicate of B2; same resolution.
Reviewer C (round 1): resolved — Same as B2.

### Issue C1 (reviewer C, severity major)
Location: Threads.lean / Pool.P0065.hypI_evict (and hypI_evict.key)
Problem: The hypotheses hE : ∀ j a, E (cstar j a) = a and hthr : ∀ j a, thr0 (cstar j a) = j are unsatisfiable for a finite type ι ([Fintype ι] is required by the whole process): E has finite range, but hE forces every natural number into it. The headline bridge 'eviction times satisfy P0056's HypI' is therefore vacuously true and gives no information. Fix: assume hE/hthr only for j ≤ D - 1, Bt j ∣ a, a < T (the proof only uses that one (j, a)), and add a test instance (finite ι with one copy per (j, a), a < T) satisfying all hypotheses.
Evidence Evidence/HypIVacuous.lean: does NOT compile (or was refused): a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
M : ℕ := Finset.univ.sup E
hM : M = Finset.univ.sup E
h1 : E (cstar 0 (M + 1)) ≤ M
⊢ Bt 0 ∣ M + 1

case a
ι : Type u_1
inst✝¹ : LinearOrder ι
inst✝ : Fintype ι
E thr0 : ι → ℕ
C : ι → ℕ → ℝ
θ : ℝ
R K D Lv : ℕ
Bt : ℕ → ℕ
lev : ℕ → ℕ → ℕ
hB : Pool.P0065.BtHyp D Bt
hchain : ∀ (k : ℕ), Bt (k + 1) ∣ Bt k
hLv : 0 < Lv
hlev : ∀ (r a : ℕ), lev r a + 1 < Lv
T : ℕ
hT : Bt 0 ∣ T
cstar : ℕ → ℕ → ι
hE : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a
hthr : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
M : ℕ := Finset.univ.sup E
hM : M = Finset.univ.sup E
h1 : E (cstar 0 (M + 1)) ≤ M
⊢ M + 1 < T
Some required targets logged failures:
- Pool.P0065.EvC1
error: build failed

```lean
-- evidence: same Ev.hypI_evict_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

/-- `hypI_evict` holds vacuously: `hE : ∀ j a, E (cstar j a) = a` cannot hold for a finite `ι`
(the range of `E` is finite), so the hypotheses are contradictory. -/
theorem Ev.hypI_evict_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev hB hchain hLv hlev T hT cstar hE hthr ωs φ
  exfalso
  classical
  set M := Finset.univ.sup E with hM
  have h1 : E (cstar 0 (M + 1)) ≤ M := Finset.le_sup (Finset.mem_univ _)
  rw [hE] at h1
  omega

```
Author (round 1): [fixed] Fixed as suggested: hE/hthr are assumed only for j ≤ D - 1, Bt j ∣ a, a < T (key uses exactly that (j, a)). A test instance with finite ι = Fin 4 (one copy per (j, a), a < 2) satisfies all hypotheses: Tests.hypI_evict_instance.
Reviewer A (round 1): resolved — Same fix as A1.
Reviewer B (round 1): resolved — Same fix as A1/B1, verified.
Reviewer C (round 1): resolved — My evidence fails on the revision (it needs M+1 < T and Bt 0 ∣ M+1, which no longer follow). The restricted hypotheses are satisfied by Tests.hypI_evict_instance.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: No positive control for the process itself: no concrete tpools run, no removal, no evict value, and no instance of hypI_evict's hypotheses. Given the issue above, a satisfiability test for hypI_evict is needed.
Author (round 1): [fixed] Added the satisfiability instance Tests.hypI_evict_instance for hypI_evict. A concrete tpools run, removal or evict value is not added, because the classical definitions are not kernel-evaluable. This limitation is now stated in PR.md's Tests section.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Satisfiability test added; the missing concrete run is a disclosed limitation.
Reviewer C (round 1): resolved — The satisfiability test is added. The missing concrete run is now a stated limitation.

### Issue C3 (reviewer C, severity major)
Location: Threads.lean / Pool.P0065.hypI_evict (and .key); PR.md title and 'Why'
Problem: The headline claim (title: 'the comparator copy's eviction times satisfy P0056's HypI'; 'Why': 'discharges it') rests on hypI_evict. Its hypotheses hE : ∀ j a, E (cstar j a) = a and hthr : ∀ j a, thr0 (cstar j a) = j are unsatisfiable for the finite ι the process requires, so the theorem is vacuously true and discharges nothing. Fix: restrict hE/hthr to j ≤ D-1, Bt j ∣ a, a < T (the proof only uses that one (j, a)), and add a Tests instance satisfying all of hypI_evict's hypotheses.
Evidence Evidence/HypIVacuous.lean: does NOT compile (or was refused): a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
M : ℕ := Finset.univ.sup E
hM : M = Finset.univ.sup E
h1 : E (cstar 0 (M + 1)) ≤ M
⊢ Bt 0 ∣ M + 1

case a
ι : Type u_1
inst✝¹ : LinearOrder ι
inst✝ : Fintype ι
E thr0 : ι → ℕ
C : ι → ℕ → ℝ
θ : ℝ
R K D Lv : ℕ
Bt : ℕ → ℕ
lev : ℕ → ℕ → ℕ
hB : Pool.P0065.BtHyp D Bt
hchain : ∀ (k : ℕ), Bt (k + 1) ∣ Bt k
hLv : 0 < Lv
hlev : ∀ (r a : ℕ), lev r a + 1 < Lv
T : ℕ
hT : Bt 0 ∣ T
cstar : ℕ → ℕ → ι
hE : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → E (cstar j a) = a
hthr : ∀ (j a : ℕ), j ≤ D - 1 → Bt j ∣ a → a < T → thr0 (cstar j a) = j
ωs : ι → Bool
φ : ℕ → ℕ → ℕ → Fin K → ι → Bool
M : ℕ := Finset.univ.sup E
hM : M = Finset.univ.sup E
h1 : E (cstar 0 (M + 1)) ≤ M
⊢ M + 1 < T
Some required targets logged failures:
- Pool.P0065.EvC3
error: build failed

```lean
-- evidence: same Ev.hypI_evict_vacuous Pool.P0065.hypI_evict
import Pool.P0065.Threads

/-- `hypI_evict` holds vacuously: `hE : ∀ j a, E (cstar j a) = a` cannot hold for a finite `ι`
(the range of `E` is finite), so the hypotheses are contradictory. -/
theorem Ev.hypI_evict_vacuous : type_of% @Pool.P0065.hypI_evict := by
  intro ι _ _ E thr0 C θ R K D Lv Bt lev hB hchain hLv hlev T hT cstar hE hthr ωs φ
  exfalso
  classical
  set M := Finset.univ.sup E with hM
  have h1 : E (cstar 0 (M + 1)) ≤ M := Finset.le_sup (Finset.mem_univ _)
  rw [hE] at h1
  omega

```
Author (round 1): [fixed] Same fix as C1. The headline claim now rests on the non-vacuous, restricted theorem, and PR.md 'Why' states the hypotheses on cstar and records that the earlier revision was vacuous.
Reviewer A (round 1): resolved — Same fix as A2.
Reviewer B (round 1): resolved — The headline claim now rests on the non-vacuous restricted hypI_evict.
Reviewer C (round 1): resolved — The headline claim is now backed by the non-vacuous hypI_evict.

### Issue C4 (reviewer C, severity minor)
Location: PR.md 'Why'
Problem: 'P0057's walk does too, since its align is the same condition' is not backed by any declaration here. Either prove the bridge or mark it as an unformalized remark.
Author (round 1): [fixed] The P0057 sentence is now marked as a remark: 'NOT formalized here: P0057's align looks like the same condition, so its walk should apply too; no declaration of this PR proves that.'
Reviewer A (round 1): resolved — Per the author, the P0057 remark is explicitly marked as not formalized.
Reviewer B (round 1): resolved — Per the author, the P0057 claim is marked as an unformalized remark, which is acceptable.
Reviewer C (round 1): resolved — Per the author, the P0057 claim is now marked as an unformalized remark.

### Issue C5 (reviewer C, severity minor)
Location: Tests.lean
Problem: No positive control for the process or for hypI_evict: no tpools run, no removal, no evict value. A satisfiability test for hypI_evict is needed.
Author (round 1): [fixed] Same as C2: hypI_evict_instance added. Concrete runs of the process are stated as not tested.
Reviewer A (round 1): resolved — Same as B2.
Reviewer B (round 1): resolved — Duplicate of C2; same resolution.
Reviewer C (round 1): resolved — Same as C2.


## Panel 1 (first): final votes
- Reviewer A: accept — The only substantive defect (the vacuity of hypI_evict: hE/hthr quantified over all of ℕ×ℕ into a Fintype ι) is fixed on the current revision. hE/hthr are now assumed only for j ≤ D-1, Bt j ∣ a, a < T, which is exactly the range used by P0056's HypI and by key. Tests.hypI_evict_instance (ι = Fin 4, D = 2, T = 2, cst j a = (2j+a) mod 4) meets every hypothesis, so the theorem is non-vacuous. All three reviewers' vacuity evidence fails against the revision, so no valid evidence stands. Per the author's answers, the text overclaims are corrected: the P0057 sentence is marked NOT formalized, and the missing concrete tpools/evict evaluation is disclosed as a limitation.
- Reviewer B: accept — The only defect, the vacuity of hypI_evict (hypotheses over all j, a ∈ ℕ with finite ι), is fixed. hE/hthr are now restricted to j ≤ D-1, Bt j ∣ a, a < T, exactly the range HypI and key use. Tests.hypI_evict_instance (ι = Fin 4) shows every hypothesis is satisfiable, and all vacuity evidence fails on the current revision. The remaining declarations (location invariant, removal schedule, alignment, non-interference, merge certificates) were checked in step 1 and match their descriptions. The unformalized P0057 remark and the absence of a concrete process run are now disclosed.
- Reviewer C: accept — The only substantive defect, the vacuity of hypI_evict, is fixed. hE/hthr are now restricted to j ≤ D-1, Bt j ∣ a, a < T, and Tests.hypI_evict_instance shows the hypotheses are satisfiable with a concrete finite instance. All vacuity evidence fails to compile on the current revision. The process, location invariant, removal-at-merges lemmas, the inheritance cross condition and non-interference state what is claimed. The remaining limitations (no concrete run, K-query covers only, no probability) are disclosed.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands