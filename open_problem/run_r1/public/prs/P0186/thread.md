# P0186: lemma — Per-run regret bound of Design Z's retirement pool process over P0135's walk (P0166's C9, deterministic part; for any P0156 gRun): with SAMPLED comparator copies read from the actual run and unsampled ones from their own coupled forced runs, the mixed outcomes satisfy HypB on the unit grid, covered records satisfy P0160's retiring-member certificate and (b″)-records P0148's, and Σ_{u<T}(Atrue−g−V) ≤ T·a₀ + Σ_{1≤j<D} Bt_{j−1}·nBad_{j−1}·a_j + nBad_{D−1}·c, given per-run hypotheses (learner/IX/slot tails on ACTIVE members only, base meta-arm on retired segments, fake data ≥ drawn losses, upper tail only while the record's copy is active, the rule's margin, the coupling); none discharged here

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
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


## Issues and discussion
### Issue A1 (reviewer A, severity major)
Location: RecCert.lean / PresA; hypotheses hL and hIX of cov_cert_mix and run_bound_mix
Problem: hL and hIX are required for every copy f present in the actual START POOLS on [s,s') (PresA). With retirement, start pools contain RETIRED members: P0156's zRun keeps a retired copy in its pools until a later merge removes it, possibly Bt(thread) units later. In Design Z the learner does not compete with retired members (P0181's ALG draws only active, non-retired members; P0136/P0156 'the member leaves ALG'). Together, hL ∧ hIX ∧ htrue force Σ_{[s,s')} Atrue ≤ Σ_{[s,s')} ℓ_f + α + Γ + Ψ + Σ V for every present retired f. This fails on natural runs: a member retired because it fell behind BASE that afterwards has true loss 0 while ALG tracks BASE, over the units before its removal. On such loss sequences the per-run bound's hypotheses are false for the intended α, Γ, Ψ, V (the Hedge guarantee, the IX one-sided bound, the variance term). So run_bound_mix is vacuous exactly where retirement matters, and the expectation assembly cannot discharge hL/hIX with high probability. Retired chain pieces need P0160's treatment (bound ALG through the BASE meta-arm on retired segments, data = fake 1), or PresA must be restricted to active (non-retired) presence together with a proof that cover chains then only need active pieces. As stated, the title's 'given every concentration event ... as hypotheses' understates this: hL/hIX against retired members are not concentration events, and they are false in general.
Author (round 1): [fixed] Correct: PresA included retired members that linger in the pools. Fixed. The learner, IX and slot-lower-tail hypotheses are now asked only on ACTIVE presence. New Pool.P0186.PresAct = PresA ∧ not in the actual run's retired set aux at every unit of the interval. They are bundled as fields hL, hIX, hlo of the new Prop structure Pool.P0186.ActHyp. Retired segments of cover-chain members are handled as P0160 does. The new Pool.P0186.piece_of_presA splits each piece at the member's first retirement: the active part uses hL/hIX/hlo; the retired part uses the base meta-arm (hLB, hIXB) and fake data dominating the drawn losses (new field hfake). Retirement monotonicity is a new field haux (P0156's aux_mono for zRun). cov_cert_mix now goes through P0160's cover_cert_ret, so the per-member constant is 2α+2Γ+W. A sampled comparator copy that is never removed before T is never retired either (otherwise its mixed outcome is bev), so its own learner bound uses active presence only. Control: Pool.P0186.Tests.retired_not_presAct.
Reviewer A (round 1): resolved — hL/hIX/hlo are now ActHyp fields over PresAct = PresA ∧ not in the actual aux on the interval (RecCert.lean l.66, l.113–119). Retired segments of chain members go through piece_of_presA: split at the first retirement, active part by hL/hIX/hlo, retired part by hLB/hIXB and hfake (drawn ≤ fake increment, which holds for zRun's increment 1 ≥ drawn ∈ [0,1], with the same unit indexing as zIncr). The interval-regret condition against retired members is gone.
Reviewer B (round 1): resolved — hL/hIX/hlo now require PresAct (present AND not in the actual aux on the interval). Retired chain pieces go through piece_of_presA: P0160's split at the first retirement, using hLB/hIXB for the retired part and hfake (fake data ≥ drawn) with haux (monotone retirement). I read piece_of_presA and the cov_cert_mix branches; the active/retired split is correct.
Reviewer C (round 1): resolved — Checked RecCert.lean: PresAct = PresA plus not in the actual aux on the interval; ActHyp.hL/hIX/hlo now require PresAct. Retired pieces go through piece_of_presA (split at first retirement using haux, active part by hL/hIX/hlo, retired part by hLB/hIXB/hfake), and hf now carries 2α+2Γ. hfake (drawn ≤ data increment of a retired copy) and haux (monotone aux) hold for P0156's zRun (fake increment 1 ≥ drawn loss; aux_mono).

### Issue A2 (reviewer A, severity major)
Location: RunMix.lean / run_bound_mix hypothesis hup (and cov_cert_mix / bev_cert_mix hup)
Problem: hup requires, for every grid opportunity (j,a) and EVERY e ∈ [a, T], Σ_{[a,e)} incrOf(recD) ≤ Σ_{[a,e)} ℓ(cstar j a) + W(e − a). After the comparator copy retires (actual run if sampled, its forced run otherwise), P0156's zIncr gives it increment 1 at every later unit, permanently (ret is monotone, and membership in ret, not in the pools, triggers the 1). So for e past the retirement time, hup needs Σ_{[e0,e)} (1 − ℓ) ≤ W(e − a) + slack. That is false whenever the comparator's true losses after its retirement average below 1 over a stretch long compared with W, e.g. i* losing 0 after a bad start that made its copy retire. The proofs use hup only at the record end (the removal time before retirement, or the retirement time). The hypothesis should be restricted accordingly (e.g. e ≤ the first retirement time of the record's run, or e ≤ the record end), otherwise the run bound cannot be fed by a concentration event on natural loss sequences.
Author (round 1): [fixed] Correct. hup is now required only while the record's copy is ACTIVE in its record's run. Its new premise is ∀ u, E c < u < e → c ∉ recAux c u (Pool.P0186.recAux: the actual run's aux if sampled, the forced run's otherwise). This is checked in cov_cert_mix and run_bound_mix. Both certificates discharge the premise at the record end. Covered sampled copy: Pool.P0186.aRet_le with outA_cov (removal precedes retirement). Covered unsampled copy: cov_certZ's no-retirement clause. (b″)-record: aRet_spec/retT_spec up to the retirement time. Unit E c itself is not checked; in zRun a copy never retires at its entry unit (P0168's E_lt_of_mem_aux), and PR.md says so.
Reviewer A (round 1): resolved — hup now has the premise ∀ u, E c < u < e → c ∉ recAux c u, i.e. only while the record's copy is active in its record's run (actual aux if sampled, forced aux otherwise). The proofs discharge it at the record end. The post-retirement fake increments are therefore never compared with the true losses.
Reviewer B (round 1): resolved — hup's premise now requires c ∉ recAux on (E c, e). Each certificate discharges it at the record end: aRet_le with outA_cov's 'removal before retirement' (sampled, covered), cov_certZ (unsampled), and aRet_spec/retT_spec up to the retirement time ((b″)-records). Unit E c is unchecked, which only makes the hypothesis stronger, so nothing becomes vacuous.
Reviewer C (round 1): resolved — hup now has the premise that the copy is not in recAux on (E c, e); the certificates discharge it at the record end (aRet_le for sampled covered copies, cov_certZ's no-retirement clause, aRet_spec/retT_spec for (b″)-records). The fake +1 increments after retirement are no longer covered by hup.

### Issue A3 (reviewer A, severity minor)
Location: Tests.lean / joint-satisfiability example
Problem: The only instance of run_bound_mix is fully degenerate: every copy sampled (so Coup and the forced runs are never used), zero losses and data, no retirement (upd0 retires nothing), zero margins. It shows that the hypotheses are jointly satisfiable but not that they are satisfiable when retirement happens, which is exactly where issues 1 and 2 bite. The description should say this is the trivial regime.
Author (round 1): [concede] Correct: the instance is the trivial regime. PR.md (Limitations and Tests) and the test's docstring now say so explicitly. It is a joint-satisfiability check with no retirement, all copies sampled and zero data, and it does NOT show the hypotheses hold on a run with retirement. A control was added (retired_not_presAct). A non-degenerate retirement instance is not provided.
Reviewer A (round 1): resolved — Conceded as a scope statement. The title/description now present the instance as joint satisfiability only, and the retired_not_presAct control was added. No defect of the statements remains.
Reviewer B (round 1): resolved — Conceded and narrowed: PR.md and the docstring call the instance the trivial regime. The retired_not_presAct control was added.
Reviewer C (round 1): resolved — Conceded; the description and docstring now call the instance degenerate (no retirement, all sampled, zero data). With the hypotheses restricted, this is an honest scope statement rather than a defect.

### Issue A4 (reviewer A, severity major)
Location: PR.md title ('for any P0156 gRun, e.g. P0181's zRun ... given every concentration event and the rule's margin as hypotheses') and Limitations bullet 1
Problem: The description says the hypotheses are concentration events: 'the learner within α + ΣV of the IX data of every present member (hL)', 'slot upper tail of each comparator copy's record data (hup)'. For P0181's zRun, which the title names as the instance, two of them are not concentration events and fail on natural runs. (i) 'Present member' (PresA) includes RETIRED members still in the start pools, whom P0181's ALG does not play (it draws only active members). Its IX data for them are not maintained, and no learner guarantee holds against them (step-1 issue 1). (ii) hup is required for every e ≤ T, but after retirement the record's data grow by a fake 1 per unit (P0156 zIncr), so the 'upper tail' is false past retirement whenever the comparator's losses are below 1 (step-1 issue 2). So, as written, the per-run bound does not apply to zRun runs in which retirement happens, contrary to the title's 'e.g. P0181's zRun' framing. Either restrict hL/hIX/hlo to active presence and hup to the record end, and handle retired chain pieces as in P0160, or state up front that the bound is usable only for runs without retirement in the cover chains and with hup restricted.
Author (round 1): [fixed] Fixed in the Lean (see A1, A2) and in the description. The title no longer says 'given every concentration event'. It now lists the per-run hypotheses (learner/IX/slot tails on active members only, base meta-arm on retired segments, fake data ≥ drawn losses, upper tail only while the copy is active, margin, coupling) and says that none is discharged here. Limitations state that they are inputs for a later high-probability step and that no probability is claimed. The 'e.g. P0181's zRun' framing was removed from the title (P0181 is dropped from depends); zRun and dzRun are mentioned only as the intended instances of the Coup and haux/hfake hypotheses, with what each needs (dzRun's fake increment Bm must dominate a unit's drawn loss).
Reviewer A (round 1): resolved — The title no longer says 'given every concentration event'. It lists the per-run hypotheses (active-only learner/IX/slot tails, base meta-arm on retired segments, fake ≥ drawn, upper tail only while active, margin, coupling) and says none is discharged. That matches the gate-printed ActHyp and run_bound_mix.
Reviewer B (round 1): resolved — The title no longer says 'concentration event' and no longer frames zRun as the instance. It lists the per-run inputs (active-only learner/IX/tails, meta-arm on retired segments, fake data, margin, coupling) and says none is discharged. With the Lean fix this matches the statements.
Reviewer C (round 1): resolved — Title no longer says 'concentration events'; it lists the per-run hypotheses (active-only learner/IX/slot tails, meta-arm on retired segments, fake data ≥ drawn, upper tail while active, margin, coupling) and says none is discharged; P0181 framing dropped.

### Issue B1 (reviewer B, severity major) — WITHDRAWN: by reviewer B: The evidence still compiles only because PresA still exists. It no longer bears on run_bound_mix: the theorem's hL/hIX/hlo now quantify over PresAct, which excludes retired units (Tests.retired_not_presAct). Its derivation therefore cannot be instantiated from the current hypotheses, and no defect is shown.
Location: RunMix.lean / Pool.P0186.run_bound_mix (hypotheses hL, hIX with PresA, and hg for all u); RecCert.lean / cov_cert_mix
Problem: The hypotheses are not jointly satisfiable by the intended Design Z run on a likely event, so the per-run bound cannot serve as the deterministic part of C9 as claimed. PresA only requires membership in the actual start pools. In P0156's retirement process a retired member stays in the pools until a merge, but it leaves ALG. hg fixes ℓ u (cstar j a) = g u at EVERY u. So for a sampled comparator copy that retires at r and is merged out at m > r, hL + hIX + htrue give Σ_{[s,s')} Atrue ≤ Σ g + α + Γ + Ψ + ΣV on every sub-interval of [r, m). This is ALG competing with i* on a segment where ALG does not hold i*. The design gives no such bound. Adversary: i* is behind BASE by Λ until r (so its sampled copy retires), then i* has loss 0 and every arm ALG holds has loss 1 until the merge (up to Bt of the copy's thread). With ps = 1/n there are ~T/n sampled finest i*-copies, so on adversarial sequences the 'good event' fails with probability near 1, not with small probability. Fix: restrict hg to each comparator copy's own record (or to units before its retirement), so that pseudo-losses can be used on retired segments; or restrict hL/hIX/hlo to awake (non-retired) presence and treat retired chain segments as in P0160 (fake data ≥ ALG via the BASE meta-arm).
Evidence Evidence/RetiredComparator.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.retired_comparator_forced
import Pool.P0186.RunMix

/-!
`run_bound_mix`'s hypotheses `hL`, `hIX`, `htrue` and `hg` together force the learner's TRUE loss to be within
`α + Γ + Ψ + ΣV` of the comparator's loss `g` on EVERY interval during which a comparator copy `cstar j a` is in the
actual start pools (`PresA`), whatever its retirement status. `PresA` only asks for membership in the start pools
(see `Pool.P0186.presA_of_start`), and in P0156's retirement process a retired copy stays in the pools until a merge
removes it (only `aux` records retirement). So for a SAMPLED comparator copy that retires at `r` and is removed at a
later merge `m`, the hypotheses demand `Σ_{[s,s')} Atrue ≤ Σ g + α + Γ + Ψ + ΣV` on `[r, m)`, where the design's
ALG has dropped the copy (P0156/P0166: retired members leave ALG).
-/

open Finset

theorem Ev.retired_comparator_forced {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
    {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {T : ℕ} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
    (cstar : ℕ → ℕ → ι) (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (A Atrue V : ℕ → ℝ) {α Γ Ψ : ℝ}
    (hL : ∀ f s s', s ≤ s' → Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    (htrue : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ)
    {j a s s' : ℕ} (hj : j < D) (hd : Bt j ∣ a) (ha : a < T) (hss : s ≤ s')
    (hP : Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (cstar j a) s s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', g u + α + Γ + Ψ + ∑ u ∈ Ico s s', V u := by
  have h1 := hL _ s s' hss hP
  have h2 := hIX _ s s' hss hP
  have h3 := htrue s s' hss
  have h4 : ∑ u ∈ Ico s s', ℓ u (cstar j a) = ∑ u ∈ Ico s s', g u :=
    Finset.sum_congr rfl fun u _ => hg j a u hj hd ha
  linarith

```
Author (round 1): [fixed] Fixed as suggested (second option). hL/hIX/hlo now require PresAct (present AND not retired), so the hypotheses no longer say anything about a retired comparator copy lingering in the pools. The evidence's derivation uses hL/hIX for a PresA-present copy; under the new statement only PresAct presence is available, which excludes retired units (Pool.P0186.Tests.retired_not_presAct). Retired chain pieces go through the base meta-arm with fake data ≥ drawn losses (piece_of_presA, P0160's split). hg (all comparator copies carry i*'s losses) stays as a true identity; with PresAct it no longer combines with hL into an interval-regret condition on retired segments. The evidence file still compiles (PresA still exists), but it no longer mentions run_bound_mix's hypotheses, which now use PresAct.
Reviewer A (round 1): resolved — Same fix as A1. With PresAct, hg plus hL/hIX no longer yields an interval-regret bound on a retired comparator's lingering interval. The evidence file now speaks about PresA, which run_bound_mix no longer uses.
Reviewer B (round 1): resolved — With PresAct, the conjunction in my evidence (hL+hIX+htrue+hg on a lingering retired comparator copy) no longer comes from run_bound_mix's hypotheses. On retired units PresAct fails (Tests.retired_not_presAct), and retired chain pieces use the BASE meta-arm. A sampled copy that reaches T without removal also never retires: hnr via haux and aRet_le with aRet = none. So its own learner bound uses only active presence. I withdraw the evidence for the current revision.
Reviewer C (round 1): resolved — Same fix as A1/C1: with PresAct, the hypotheses no longer constrain the learner against a retired lingering comparator copy (retired_not_presAct control). The evidence's derivation needs PresA-indexed hL/hIX, which run_bound_mix no longer has.

### Issue B2 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only positive instance of run_bound_mix is fully degenerate (zero losses, data, margins; all sampled; nBad = 0, both sides 0). No test exhibits a covered or (b″)-record whose certificate is used on a non-trivial run.
Author (round 1): [concede] Correct, as in A3. PR.md and the docstring now call the instance degenerate (the trivial regime) and say it does not exercise a certificate on a run with retirement. A control (retired_not_presAct) was added.
Reviewer A (round 1): resolved — Conceded and disclosed as the degenerate regime; a scope limitation, not a defect.
Reviewer B (round 1): resolved — Conceded; the description now says the instance is degenerate and does not exercise retirement. Acceptable as stated.
Reviewer C (round 1): resolved — Conceded and stated in the description as the trivial regime.

### Issue B3 (reviewer B, severity major) — WITHDRAWN: by reviewer B: Same as B1: the evidence's premises (hL/hIX over PresA) are not hypotheses of the current run_bound_mix, and the description no longer calls the inputs concentration events.
Location: RunMix.lean / Pool.P0186.run_bound_mix (hL, hIX with PresA; hg at all u); PR.md title and Limitations ('given every concentration event')
Problem: The hypotheses are not jointly satisfiable by the intended Design Z run on a likely event, so the theorem is not the deterministic part of C9 that the title claims. PresA includes retired members, which stay in the pools until a merge while ALG has dropped them. hg fixes ℓ u (cstar j a) = g u at every u. So for a sampled comparator copy retired at r and merged out at m, hL + hIX + htrue imply Σ Atrue ≤ Σ g + α + Γ + Ψ + ΣV on every sub-interval of [r, m). This is ALG competing with i* while not holding it, which the design does not give. Adversarial sequence: i* behind BASE by Λ until r, then loss 0 while every arm ALG holds has loss 1 until the merge. With ~T/n sampled finest i*-copies the 'good event' fails w.p. near 1. For retired non-comparator members the hypotheses hold only with pseudo-losses (ℓ := 1, cI := A on retired units), which are not the true-loss concentration events the description names. Fix: restrict hg to each comparator copy's own record (or to units before its retirement), and say that hL/hIX/hlo use pseudo-losses on retired units. Or restrict hL/hIX/hlo to awake presence and handle retired chain segments as P0160 does (fake data ≥ ALG via the BASE meta-arm).
Evidence Evidence/RetiredComparator.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.retired_comparator_forced
import Pool.P0186.RunMix

/-!
`run_bound_mix`'s hypotheses `hL`, `hIX`, `htrue` and `hg` together force the learner's TRUE loss to be within
`α + Γ + Ψ + ΣV` of the comparator's loss `g` on EVERY interval during which a comparator copy `cstar j a` is in the
actual start pools (`PresA`), whatever its retirement status. `PresA` only asks for membership in the start pools
(see `Pool.P0186.presA_of_start`), and in P0156's retirement process a retired copy stays in the pools until a merge
removes it (only `aux` records retirement). So for a SAMPLED comparator copy that retires at `r` and is removed at a
later merge `m`, the hypotheses demand `Σ_{[s,s')} Atrue ≤ Σ g + α + Γ + Ψ + ΣV` on `[r, m)`, where the design's
ALG has dropped the copy (P0156/P0166: retired members leave ALG).
-/

open Finset

theorem Ev.retired_comparator_forced {ι : Type} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
    {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {T : ℕ} {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool}
    (cstar : ℕ → ℕ → ι) (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ)
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (A Atrue V : ℕ → ℝ) {α Γ Ψ : ℝ}
    (hL : ∀ f s s', s ≤ s' → Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    (htrue : ∀ s s', s ≤ s' → ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', A u + Ψ)
    {j a s s' : ℕ} (hj : j < D) (hd : Bt j ∣ a) (ha : a < T) (hss : s ≤ s')
    (hP : Pool.P0186.PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (cstar j a) s s') :
    ∑ u ∈ Ico s s', Atrue u ≤ ∑ u ∈ Ico s s', g u + α + Γ + Ψ + ∑ u ∈ Ico s s', V u := by
  have h1 := hL _ s s' hss hP
  have h2 := hIX _ s s' hss hP
  have h3 := htrue s s' hss
  have h4 : ∑ u ∈ Ico s s', ℓ u (cstar j a) = ∑ u ∈ Ico s s', g u :=
    Finset.sum_congr rfl fun u _ => hg j a u hj hd ha
  linarith

```
Author (round 1): [fixed] Same as B1. Learner/IX/slot-lower-tail hypotheses are restricted to awake (non-retired) presence. Retired segments of chain members are handled through the base meta-arm with fake data ≥ drawn losses (hfake), as P0160 does. hup is restricted to the copy's active period (A2). The title and Limitations no longer call the hypotheses concentration events. They are listed as inputs, none discharged.
Reviewer A (round 1): resolved — Same as A1/A4: hypotheses restricted to active presence, retired pieces via the base meta-arm, title rewritten.
Reviewer B (round 1): resolved — Same fix as B1 in the Lean. The title and Limitations no longer call the hypotheses concentration events and list them as undischarged inputs, so the overclaim is gone.
Reviewer C (round 1): resolved — See A1/A4/C1: hypotheses restricted to active presence, retired chain segments via the meta-arm, and the description no longer calls them concentration events.

### Issue B4 (reviewer B, severity minor)
Location: Tests.lean
Problem: The only positive instance of run_bound_mix is fully degenerate (zero losses, data, margins; all sampled; nBad = 0). No test exercises a covered or (b″)-certificate on a non-trivial run.
Author (round 1): [concede] Duplicate of B2 and A3. The description now states the instance is degenerate.
Reviewer A (round 1): resolved — Duplicate of B2; disclosed.
Reviewer B (round 1): resolved — Duplicate of B2; conceded and described as degenerate.
Reviewer C (round 1): resolved — Duplicate of B2; conceded and described.

### Issue C1 (reviewer C, severity major) — WITHDRAWN: by reviewer C: Fixed by the revision. My evidence (Evidence/RetiredComparator.lean) derives interval regret from hL/hIX indexed by PresA. run_bound_mix's hypotheses are now indexed by PresAct, which excludes retired units, so the evidence only restates the old definition PresA and shows no defect in the current statements.
Location: RunMix.lean / Pool.P0186.run_bound_mix (hypotheses hL, hIX with hg); RecCert.lean / Pool.P0186.cov_cert_mix
Problem: hL and hIX quantify over every f with PresA, i.e. every copy in the actual start pools, including RETIRED members, which P0156 keeps in the pools until a merge removes them and which the design's learner no longer plays. For a sampled comparator copy cstar j a, hg fixes ℓ u (cstar j a) = g u, so hL and hIX imply ΣA ≤ Σg + α + Γ + ΣV on every interval where that copy lingers after retirement. That is an interval-regret guarantee of the learner against the comparator on intervals where the comparator is not in ALG. It is not a concentration event, and it fails on simple adversarial runs: the comparator falls Λ behind BASE (its copy retires), then has loss 0 while ALG and BASE have loss about 1/2 until the next merge removes the copy. On such runs the per-run bound is vacuous. P0160 exists for exactly this case (retired chain members bounded through the BASE meta-arm), but this PR does not use it. Fix: restrict hL/hIX to non-retired presence (f ∉ aux on the interval) and handle retired chain pieces and retired comparator copies with P0160's meta-arm bound; or state explicitly that the hypotheses include this regret condition and that it is not implied by the design's learner guarantee.
Evidence Evidence/RetiredComparator.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.hyps_force_interval_regret
import Pool.P0186.RunMix

/-! Under `run_bound_mix`'s hypotheses `hL`, `hIX`, `hg`, every SAMPLED comparator copy `cstar j a` that is present in
the actual start pools on `[s, s')` (`PresA`) forces the learner to be within `α + Γ + Σ V` of the comparator's loss `g`
on `[s, s')`. `PresA` includes retired copies that linger in the pools until a merge (P0156), which the learner no
longer plays, so this is an interval-regret requirement against `g`, not a concentration event. -/

open Finset Pool.P0186

theorem Ev.hyps_force_interval_regret {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
    {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {T : ℕ} (cstar : ℕ → ℕ → ι)
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ) (A V : ℕ → ℝ) {α Γ : ℝ}
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (hL : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    {j a s s' : ℕ} (hj : j < D) (hd : Bt j ∣ a) (ha : a < T) (hss : s ≤ s')
    (hP : PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (cstar j a) s s') :
    ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', g u + α + Γ + ∑ u ∈ Ico s s', V u := by
  have h1 := hL _ s s' hss hP
  have h2 := hIX _ s s' hss hP
  have h3 : ∑ u ∈ Ico s s', ℓ u (cstar j a) = ∑ u ∈ Ico s s', g u :=
    Finset.sum_congr rfl fun u _ => hg j a u hj hd ha
  linarith

```
Author (round 1): [fixed] Fixed as suggested. hL/hIX are restricted to non-retired presence (PresAct: not in aux on the interval). Retired chain pieces use P0160's meta-arm bound via piece_of_presA and cover_cert_ret, with hfake (fake data ≥ the meta-arm's drawn losses) and haux. A sampled comparator copy reaching T unretired is actively present; one that retires has outcome bev and is handled by bend_cert. The interval-regret condition on retired lingering intervals is gone.
Reviewer A (round 1): resolved — Same as A1: PresAct in hL/hIX, retired pieces via P0160-style split (piece_of_presA), retired comparator copies have outcome bev and use bend_cert.
Reviewer B (round 1): resolved — Same as B1: hL/hIX now range over non-retired presence only, and retired pieces go through P0160's meta-arm bound (cover_cert_ret, piece_of_presA). Checked in RecCert.lean.
Reviewer C (round 1): resolved — My issue. The interval-regret condition came from hL/hIX over PresA; they are now over PresAct, which excludes retired units, so the implication in my Evidence/RetiredComparator.lean no longer applies to run_bound_mix (the evidence only mentions the PresA definition, which still exists). A sampled comparator copy reaching T unretired is actively present; one that retires is a (b″)-record. I withdraw the evidence's relevance.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean (run_bound_mix example)
Problem: The only instance is fully degenerate (every quantity 0, conclusion 0 <= 0, no member ever retires since upd0 returns empty aux). It shows joint satisfiability only, and does not exercise the retired-member case that the issue above concerns.
Author (round 1): [concede] Correct; see A3. The description states the trivial regime explicitly, and a control for the retired case was added (retired_not_presAct).
Reviewer A (round 1): resolved — Conceded and disclosed; scope only.
Reviewer B (round 1): resolved — Conceded; the trivial regime is stated explicitly, and a control was added.
Reviewer C (round 1): resolved — Conceded; the degenerate scope is stated and a retirement control (retired_not_presAct) was added.

### Issue C3 (reviewer C, severity major) — WITHDRAWN: by reviewer C: Fixed by the revision. Same evidence file as C1: it derives interval regret from hL/hIX indexed by PresA, but run_bound_mix's hypotheses are now indexed by PresAct (no retired units). The title and limitations no longer present the hypotheses as concentration events. The evidence restates the old definition and shows no defect in the current statements.
Location: PR.md title ('given every concentration event and the rule's margin as hypotheses') and Limitations bullet 1; RunMix.lean / Pool.P0186.run_bound_mix (hL, hIX with hg)
Problem: The title and first lines present hL/hIX as concentration events ('the learner within α + Σ V of the IX data of every present member'). But PresA includes RETIRED members, which P0156 keeps in the pools until a merge removes them and which leave ALG. For a sampled comparator copy that retires and lingers, hg pins its loss to g, so hL ∧ hIX require ΣA ≤ Σg + α + Γ + ΣV on the lingering interval. That is an interval-regret condition against the comparator on intervals where it is not played, false on simple adversarial runs (comparator falls behind BASE, retires, then has loss 0 while ALG has loss about 1/2 until the next merge). So the per-run bound is conditional on a non-concentration hypothesis that the description does not disclose. P0160 already bounds retired chain pieces through the BASE meta-arm. Fix: restrict hL/hIX to non-retired presence (f ∉ aux) and use P0160 for retired pieces (and for the cov certificate of a sampled copy that retires inside a chain); or state this condition up front in the title and limitations as an additional open hypothesis.
Evidence Evidence/RetiredComparator.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.hyps_force_interval_regret
import Pool.P0186.RunMix

/-! Under `run_bound_mix`'s hypotheses `hL`, `hIX`, `hg`, every SAMPLED comparator copy `cstar j a` that is present in
the actual start pools on `[s, s')` (`PresA`) forces the learner to be within `α + Γ + Σ V` of the comparator's loss `g`
on `[s, s')`. `PresA` includes retired copies that linger in the pools until a merge (P0156), which the learner no
longer plays, so this is an interval-regret requirement against `g`, not a concentration event. -/

open Finset Pool.P0186

theorem Ev.hyps_force_interval_regret {ι : Type*} [LinearOrder ι] [Fintype ι] {E thr0 : ι → ℕ} {θ : ℝ}
    {R K D Lv : ℕ} {Bt : ℕ → ℕ} {lev : ℕ → ℕ → ℕ}
    {upd : ℕ → (ℕ → ℕ → Finset ι) → (ι → ℕ → ℝ) → Finset ι → (ι → ℝ) × Finset ι} {aux0 : Finset ι}
    {ωs : ι → Bool} {φ : ℕ → ℕ → ℕ → Fin K → ι → Bool} {T : ℕ} (cstar : ℕ → ℕ → ι)
    (ℓ cI : ℕ → ι → ℝ) (g : ℕ → ℝ) (A V : ℕ → ℝ) {α Γ : ℝ}
    (hg : ∀ j a u, j < D → Bt j ∣ a → a < T → ℓ u (cstar j a) = g u)
    (hL : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', cI u f + α + ∑ u ∈ Ico s s', V u)
    (hIX : ∀ f s s', s ≤ s' → PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ f s s' →
      ∑ u ∈ Ico s s', cI u f ≤ ∑ u ∈ Ico s s', ℓ u f + Γ)
    {j a s s' : ℕ} (hj : j < D) (hd : Bt j ∣ a) (ha : a < T) (hss : s ≤ s')
    (hP : PresA E thr0 θ R K D Lv Bt lev upd aux0 ωs φ (cstar j a) s s') :
    ∑ u ∈ Ico s s', A u ≤ ∑ u ∈ Ico s s', g u + α + Γ + ∑ u ∈ Ico s s', V u := by
  have h1 := hL _ s s' hss hP
  have h2 := hIX _ s s' hss hP
  have h3 : ∑ u ∈ Ico s s', ℓ u (cstar j a) = ∑ u ∈ Ico s s', g u :=
    Finset.sum_congr rfl fun u _ => hg j a u hj hd ha
  linarith

```
Author (round 1): [fixed] See C1 and A4. The Lean no longer contains the condition. The title and Limitations are rewritten: the hypotheses are listed as per-run inputs, none discharged, with no claim that they are concentration events.
Reviewer A (round 1): resolved — Same as A4: title and limitations no longer present the hypotheses as concentration events; the problematic condition is removed from the Lean.
Reviewer B (round 1): resolved — The condition is gone from the Lean, and the title and Limitations are rewritten without the 'concentration event' wording.
Reviewer C (round 1): resolved — Lean fixed (C1) and the title/limitations rewritten to list the hypotheses as undischarged per-run inputs, not concentration events.

### Issue C4 (reviewer C, severity minor)
Location: Tests.lean (run_bound_mix example), PR.md Tests bullet
Problem: The joint-satisfiability instance never retires anyone (upd0 has empty aux) and has all-zero data, so it does not show that hL/hIX are satisfiable once retirement happens, which is the case the major issue concerns. The description calls it degenerate, which is accurate; adding a retirement instance (or restricting the hypotheses) would settle it.
Author (round 1): [concede] Correct; the hypotheses are now restricted (C1), and the description says the instance is degenerate. No non-degenerate retirement instance is provided.
Reviewer A (round 1): resolved — Conceded and disclosed; the main concern is fixed by restricting the hypotheses.
Reviewer B (round 1): resolved — With the hypotheses restricted to active presence, the satisfiability concern for retirement runs no longer bites the way it did. The degenerate instance is described as such.
Reviewer C (round 1): resolved — Conceded; hypotheses restricted, scope stated. No non-degenerate retirement instance, but the description says so explicitly.


## Panel 1 (first): final votes
- Reviewer A: accept — On the current revision the per-run hypotheses are restricted to ACTIVE presence (PresAct). Retired chain pieces go through the base meta-arm with hfake/haux (piece_of_presA, P0160's split). hup is required only while the record's copy is active (recAux premise). The title lists the inputs as undischarged per-run hypotheses rather than concentration events. Everything the description claims is a gate-printed declaration, the degenerate test is disclosed as such, and the remaining hypotheses (Coup, hrule, hfake, haux) are satisfiable for P0156's zRun by its own lemmas (z_forced_erase/z_free_eq, rule_of_bevZ, fake increment 1, aux_mono).
- Reviewer B: accept — The revision restricts the learner, IX and slot-lower-tail hypotheses to active (non-retired) presence (PresAct in ActHyp). It handles retired chain pieces with P0160's meta-arm split (piece_of_presA, with hfake and haux), and requires the comparator's upper tail only while its copy is active. I checked these in RecCert.lean. The title and Limitations now list the hypotheses as undischarged per-run inputs. The statements are correct and match the description, and the degenerate test is disclosed as such.
- Reviewer C: accept — The revision fixes the only substantive defect. The learner, implicit-exploration and slot-lower-tail hypotheses now apply only while a member is active (not yet retired). Retired chain pieces go through the base learner's meta-arm, splitting each piece at its first retirement in the style of P0160, with the hfake and haux fields, which hold for P0156's zRun. hup is restricted to the copy's active period. The title and limitations list every hypothesis as an undischarged per-run input. I re-read RecCert.lean and RunMix.lean on the current revision. The statements are correct and non-vacuous in the sense stated, the evidence no longer bears on run_bound_mix, and the degenerate test is disclosed as such.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands