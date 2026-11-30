# P0097: lemma — Concentration of the slot estimates of P0088's one-free-query process (Freedman/Bernstein-type, variance S per round, union bound over copies and windows with window-length widths), and the cover sandwich: on the concentration event estimated chain covers are covers under Ctrue (true losses over slot-occupied epochs only) with margin θ + (len+1)·z(lifespan)

Status: merged; review panels: 1; revisions: 3

## Description (PR.md)
type: lemma
title: Concentration of the slot estimates of P0088's one-free-query process (Freedman/Bernstein-type, variance S per round, union bound over copies and windows with window-length widths), and the cover sandwich: on the concentration event estimated chain covers are covers under Ctrue (true losses over slot-occupied epochs only) with margin θ + (len+1)·z(lifespan)
tags: concentration, one-free-query, estimation, pool, upper-bound
depends: P0088, P0070, P0023, P0030, P0068

**Limitations up front.**
- No regret bound, no certificate transfer for a full walk, no machine. This PR is P0083's planned step FO4
  (concentration of slot-IW estimates) for the **one-level** process of P0088, plus a deterministic step toward FO5: an
  estimated cover implies a cover under `Ctrue`, the true loss **counted only over the epochs in which the copy occupies
  a slot**. This is not yet a cover under the true cumulative losses (P0061's `cumL`), see the next bullet. The threaded (P0065) analogue of P0088's process (FO2) is not done here.
- The losses are in `[0, 1]`, the slot draws are uniform and independent (P0070's `wR` with `μ ≡ 1/S`), and the
  sampling and filter bits are fixed. Averaging over them is outside.
- `Ctrue` is the copy's true loss **over the epochs in which it occupies a slot**. It depends on the run (slot draws,
  pools), and it is `0` on every epoch whose start pool overflows the `S` slots (`trueOn_eq_zero_of_overflow`; a test
  shows `trueOn = 0` on a concrete overflowing epoch). `trueOn_eq_of_present` identifies it with the true loss on a
  window where the copy is a member in every epoch and the pool fits in the slots. To turn `covered_true_of_good` into a
  cover under the true cumulative losses, one still needs, on the cover's intervals: (i) **no overflow** on `[E j, t)`,
  a good-run event with estimate-driven merges whose probability is NOT proved (P0063 assumes fixed cover data); and
  (ii) **persistence**: every chain member and `j` is a pool member in every epoch since its entry, a lemma NOT proved
  here. Neither is assumed by `covered_true_of_good`.

**Relation to P0092** (merged while this was being written). P0092 is range-based Azuma–Hoeffding for adapted coin
sums: deviation `b√(T)` for increments in `[−b, b]`. The generic part here (`AdaptedTail.lean`) is variance-sensitive:
- Freedman/Bernstein-type, `exp(−min(x²/(4V), x/(2c)))` with `V` the sum of conditional second moments;
- for slot estimates `V = S·len` instead of `S²·len`, which saves the factor `√S` that P0092's limitations mention.

The application to a concrete slot process (P0092's "CLAIMED application") is in `SlotConc.lean`.

## Generic: adapted sums over a product coin law (`Pool/P0097/AdaptedTail.lean`)

Coins `ω : Fin T → Y` with weight `Pool.P0070.wR μ ω`. The increment of round `u` is `X u p y` (`p` = earlier coins),
and `Pool.P0097.adSum X T ω` is the partial sum.
- `Pool.P0097.sum_exp_adSum`: conditional mean `≤ 0`, conditional second moment `≤ b u` and `κX ≤ 1` give
  `E[exp(κ·adSum)] ≤ exp(κ²·Σ_{u<T} b u)` (via P0023's `sum_exp_le`).
- `Pool.P0097.tail_adSum`: for `0 ≤ x ≤ 2V/c`, `P(adSum ≥ x) ≤ exp(−x²/(4V))`.
- `Pool.P0097.tail_adSum_all`: for every `x ≥ 0`, `P(adSum ≥ x) ≤ exp(−min(x²/(4V), x/(2c)))`.
- Two-sided, all deviations (conditional mean exactly `0`, `|X| ≤ c`): `Pool.P0097.tail_abs_adSum_all`.
- `Pool.P0097.adSum_eq_sum`: the recursive sum is `Σ_u X u (prefix of ω before u) (ω u)`.
- `Pool.P0097.sum_wR`, `Pool.P0097.wR_nonneg`.

## Cover sandwich (`Pool/P0097/CoverClose.lean`)

- `Pool.P0097.Close E C C' F w lo hi`: every interval loss `Lint · f e₁ e₂` of a copy `f ∈ F` with `E f ≤ e₁`,
  `lo ≤ e₁ ≤ e₂ ≤ hi` differs by at most `w` between `C` and `C'`.
- `Pool.P0097.pieceSum_close`: chain sums starting at or after `lo` and ending by `hi` differ by at most
  `(chain length)·w`.
- **`Pool.P0097.covered_of_close`**: if `w ≥ 0` and the data are close on `F` and on `j` inside `j`'s lifespan
  `[E j, t]`, then P0030's `Covered E C t θ F j len` implies `Covered E C' t (θ + (len + 1)·w) F j len`.

## Application to P0088's process (`Pool/P0097/SlotConc.lean`)

Fix a slot order `ord` with `Pool.P0097.GoodOrd ord` (each pool member listed exactly once; `goodOrd_plain`,
`goodOrd_last` for P0088's two orders), losses in `[0, 1]` and `S ≥ 1`, `B ≥ 1`.
- `Pool.P0097.Xerr x e₁ e₂`: the per-round error increment of copy `x`'s estimate over the epoch window `[e₁, e₂)`.
  The observation list is computed from the earlier draws (`Lst`, equal to the actual one by P0088's `runO_ylocal`,
  `Lst_pre`).
  - `mean_Xerr`: conditional mean `0` (P0088's `mean_round`, `mean_centered`).
  - `sq_Xerr`: conditional second moment `≤ S` on the window (`sq_centered`).
  - `abs_Xerr`: `|Xerr| ≤ S`.
- **`Pool.P0097.adSum_Xerr`** (identity): for `e₁ ≤ e₂`, `e₂·B ≤ T`, the adapted sum equals `errE`, i.e. the estimate
  minus `trueOn`:
  `(Cfin x e₂ − Cfin x e₁) − trueOn x e₁ e₂`. Here `Cfin` is P0088's realized estimate, and `trueOn` is the true loss
  over the window's epochs in which `x` occupies a slot (via `Cfin_eq_sum`, `sum_range_mul_eq`, `sum_Ginc_epochs`).
- **`Pool.P0097.tail_err`**: for `e₁ < e₂ ≤ A` and every `z ≥ 0`,
  `P(|errE x e₁ e₂| ≥ z) ≤ 2 exp(−min(z²/(4S(e₂−e₁)B), z/(2S)))` (Bernstein form; for `z ≤ 2(e₂−e₁)B` the minimum is
  the Gaussian term). An earlier separate Gaussian-range lemma `tail_estimate` was removed as implied by it.
- **`Pool.P0097.prob_bad_le`** (union bound, window-dependent widths). Let `z : ℕ → ℝ` be a width depending on the
  window length `d` (in epochs), with `min(z(d)²/(4S·dB), z(d)/(2S)) ≥ L` for all `d ≥ 1`. Then
  `P(∃ x, ∃ e₁ < e₂ ≤ A, |errE x e₁ e₂| ≥ z(e₂ − e₁)) ≤ |ι|·(A+1)²·2e^{−L}`.
  - For example `z(d) = max(√(4S·dB·L), 2S·L)` with `L = log(2|ι|(A+1)²/δ)` gives probability `≤ δ` (this example
    and its arithmetic are not formalized). The width is `√(4S·dB·L)` (√ of the window) only when `dB ≥ S·L`; for
    shorter windows it is `2S·L`, i.e. `S·polylog`, so the widening of young copies is at least `(len+1)·2S·L`.
- **`Pool.P0097.covered_true_of_good`**: let `z` be nondecreasing and nonnegative. On the concentration event (every error over
  a window `[e₁, e₂)` with `e₂ ≤ A` is `< z(e₂ − e₁)`), and for merge times `t ≤ A`, an estimated chain cover of `j`
  with margin `θ'` (data `Cfin`) is a chain cover with margin `θ' + (len + 1)·z(t − E j)` under the true data `Ctrue`
  (`Lint_err`, `covered_of_close`). The widening scales with `j`'s lifespan, as PR23's margins do.
- `Pool.P0097.trueOn_eq_of_present`: if `x` is a member of the start pool in every epoch of the window and the pool fits
  in the slots, `trueOn` is `x`'s true loss `Σ_a Σ_r ℓ (aB + r) (arm x)`.
- `Pool.P0097.trueOn_eq_zero_of_overflow`: if every epoch of the window overflows the slots, `trueOn` is `0`.

## Tests (`Pool/P0097/Tests.lean`)

- Non-vacuity: `tail_abs_adSum_all` applied to a fair `±1` random walk (mean `0`, second moment `1`).
- **Negative control:** with a constant increment `1` (mean `1`, so the mean hypothesis fails), `P(adSum₄ ≥ 4) = 1`,
  which exceeds the bound `e^{−1}`. The mean hypothesis cannot be dropped.
- `covered_of_close` with identical data and `w = 0` recovers the cover.
- `GoodOrd` holds for P0088's plain and copy-last orders.
- On a concrete process (two copies entering at epoch 0, `B = 3`):
  - **positive control:** with `S = 2` slots, `trueOn` over epoch 0 is the copy's true loss;
  - **negative control:** with `S = 1` slot the pool overflows and `trueOn = 0` whatever the losses, documenting that
    `Ctrue` counts only slot-occupied epochs;
  - `tail_err` instantiated on this process.

## What this gives, and what remains (CLAIMED, not formalized here)

- With P0088's `runO_eq_pools`, the one-level one-free-query process is P0052's process on `Cfin`. On the concentration event its
  covers are covers under `Ctrue` up to `(len+1)·z`; under no overflow and persistence (both unproved) these are covers
  under the true losses. So the K-query certificates (P0061) and pool-size bounds (P0052, P0053)
  should transfer with the margin widened by `(len+1)·z(lifespan) = Õ(√(S·B·lifespan))`.
- Remaining for a one-free-query one-level learner:
  - certificate transfer with cover data agreeing only off the copy (P0083's congruence, P0088's `runO_erase`);
  - the good-run probability with adapted covers;
  - Hedge on IW losses;
  - the assembly and machine (P0071/P0078/P0087 analogues).


## Issues and discussion
### Issue A1 (reviewer A, severity major) — WITHDRAWN: by reviewer A: Evidence/CtrueZero.lean shows Ctrue = 0 under pool overflow. That was a defect only against the old claim that the covers are true covers. The revised title and docstrings claim covers under Ctrue (true losses over slot-occupied epochs only), and the PR states this exact fact as trueOn_eq_zero_of_overflow, with a test. The evidence now confirms the stated scope rather than contradicting it.
Location: PR title (gate header) / Pool.P0097.covered_true_of_good, Pool.P0097.Ctrue
Problem: The title says 'on the good event estimated chain covers are TRUE covers'. covered_true_of_good concludes Covered under Ctrue, which is the true loss counted only over epochs in which the copy occupies a slot (trueOn ... 0 e). Because P0088's obs returns [] when a start pool has more than S members, Ctrue undercounts (it is 0 on overflowing epochs; Evidence/CtrueZero.lean proves Ctrue = 0 for every copy when all pools overflow, a case in which the good event also holds trivially). So the conclusion is a cover under the true losses (P0061.cumL ℓ) only when the chain members and j are pool members and pools fit in S slots on the relevant epochs (trueOn_eq_of_present), and no declaration states that combined form. Also Ctrue depends on the slot draws ω (it is run-dependent), unlike the fixed pool-independent cover data P0052/P0061 assume. The title should say 'covers under Ctrue (true losses on slot-occupied epochs)', or a corollary under the 'pool ≤ S and members present' hypothesis concluding a cover under cumL of the true losses should be added.
Evidence Evidence/CtrueZero.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.ctrue_zero_of_overflow
import Pool.P0097.SlotConc

open Finset Pool.P0088 Pool.P0097

/-- If every start pool before epoch `e` has more than `S` members, then `Ctrue` (the "true losses" of the cover
sandwich) is `0` for every copy, whatever its true losses `ℓ`: so `covered_true_of_good` then certifies covers under
all-zero data, not under the true losses. -/
theorem Ev.ctrue_zero_of_overflow {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (θ : ℝ) (R : ℕ) [Fintype ι] (K : ℕ)
    {n : ℕ} (arm : ι → Fin n) (ℓ : ℕ → Fin n → ℝ) (B S : ℕ) (lev : ℕ → ℕ) (ord : Finset ι → List ι)
    (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool) {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e : ℕ)
    (hover : ∀ a < e, S < (members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a) a)).card) :
    Ctrue E θ R K arm ℓ B S lev ord ωs φ ω x e = 0 := by
  unfold Ctrue trueOn
  refine Finset.sum_eq_zero fun a ha => ?_
  have hlt : a < e := by simp at ha; omega
  have : x ∉ Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a := by
    unfold Lep obs
    rw [if_neg (by have := hover a hlt; omega)]
    simp
  rw [if_neg this]

```
Author (round 1): [concede] Correct: Ctrue is the true loss only over slot-occupied epochs, and it is 0 on overflowing epochs (your Evidence/CtrueZero.lean). Narrowed. The title now says 'covers under Ctrue (true losses over slot-occupied epochs only)'. The module and theorem docstrings say the same, and covered_true_of_good's docstring states that trueOn_eq_of_present's hypotheses are NOT assumed. Your evidence is now a declaration of the PR, trueOn_eq_zero_of_overflow, with a concrete test (negative control). The limitations state the two missing conditions for a cover under the true cumulative losses: no overflow on [E j, t), an unproved good-run event, since P0063 assumes fixed C; and persistence of members since entry, also unproved. They also state that Ctrue is run-dependent. I did not add a combined corollary: its hypotheses (persistence of every chain member) are not available.
Author (round 2): [concede] Resolved in round 1 (narrowed to Ctrue). The leftover headline wording is fixed in this revision (see B6).
Reviewer A (round 1): resolved — Gate-header title now reads 'covers under Ctrue (true losses over slot-occupied epochs only)'; my evidence is now the PR lemma trueOn_eq_zero_of_overflow with a negative-control test; the missing bridge conditions (no overflow, persistence) are stated as unproved, which scopes the claim to what covered_true_of_good proves.
Reviewer B (round 1): resolved — The title in the gate header now reads 'covers under Ctrue (true losses over slot-occupied epochs only)'. The module docstring and covered_true_of_good's docstring body state that Ctrue counts only slot-occupied epochs, and that trueOn_eq_of_present's hypotheses are NOT assumed. The overflow behaviour is now a PR lemma, trueOn_eq_zero_of_overflow (A's evidence, as a declaration), with a negative-control test. No combined corollary was added, but the claim is now scoped to what is proved. One leftover headline phrase is raised separately as a minor issue.
Reviewer C (round 1): resolved — The gate header title now reads 'covers under Ctrue (true losses over slot-occupied epochs only)'. The module docstring and covered_true_of_good's body state that the bridge conditions (presence, no overflow) are not assumed. The overflow behaviour is a PR lemma (trueOn_eq_zero_of_overflow) with a negative-control test.
Reviewer A (round 2): resolved — Title scoped to Ctrue (gate header); the overflow behaviour is the PR lemma trueOn_eq_zero_of_overflow with a negative-control test; bridge conditions stated as unproved.
Reviewer B (round 2): resolved — The title in the gate header is scoped to Ctrue (true losses over slot-occupied epochs only). The overflow behaviour is the PR lemma trueOn_eq_zero_of_overflow, with a negative-control test. On the current revision the module docstring, the section header (SlotConc.lean:356) and the covered_true_of_good headline (:370) all say 'covers under Ctrue', and the docstring states that the presence/no-overflow bridge is NOT assumed.
Reviewer C (round 2): resolved — Title scoped to Ctrue (gate header); docstrings state that the bridge conditions are not assumed; overflow behaviour is the PR lemma trueOn_eq_zero_of_overflow with a negative-control test.

### Issue A2 (reviewer A, severity major) — WITHDRAWN: by reviewer A: Same reason as A1: the claim was narrowed to covers under Ctrue, which is exactly what covered_true_of_good proves, so the evidence no longer shows a mismatch between the description and the Lean.
Location: PR.md title (first line) and 'What this gives' paragraph / Pool.P0097.covered_true_of_good
Problem: Overclaim in the title: 'on the good event estimated chain covers are true covers'. The Lean concludes Covered under Ctrue, which is the true loss only on epochs where the copy occupies a slot; obs is [] whenever a start pool exceeds S, and Evidence/CtrueZero.lean shows Ctrue ≡ 0 when all pools overflow (the good event then holds trivially and covers under all-zero data are certified). The body's limitation bullet is correct, but the title (and the CLAIMED 'covers are true covers up to (len+1)·z' sentence) should be scoped, e.g. 'covers under Ctrue (true losses on slot-occupied epochs; equal to the true losses where the pool fits in S slots, trueOn_eq_of_present)'. No Lean change needed.
Evidence Evidence/CtrueZero.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.ctrue_zero_of_overflow
import Pool.P0097.SlotConc

open Finset Pool.P0088 Pool.P0097

/-- If every start pool before epoch `e` has more than `S` members, then `Ctrue` (the "true losses" of the cover
sandwich) is `0` for every copy, whatever its true losses `ℓ`: so `covered_true_of_good` then certifies covers under
all-zero data, not under the true losses. -/
theorem Ev.ctrue_zero_of_overflow {ι : Type*} [LinearOrder ι] (E : ι → ℕ) (θ : ℝ) (R : ℕ) [Fintype ι] (K : ℕ)
    {n : ℕ} (arm : ι → Fin n) (ℓ : ℕ → Fin n → ℝ) (B S : ℕ) (lev : ℕ → ℕ) (ord : Finset ι → List ι)
    (ωs : ι → Bool) (φ : ℕ → ℕ → Fin K → ι → Bool) {T : ℕ} (ω : Fin T → Fin S) (x : ι) (e : ℕ)
    (hover : ∀ a < e, S < (members (startOf E ωs (runO E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a) a)).card) :
    Ctrue E θ R K arm ℓ B S lev ord ωs φ ω x e = 0 := by
  unfold Ctrue trueOn
  refine Finset.sum_eq_zero fun a ha => ?_
  have hlt : a < e := by simp at ha; omega
  have : x ∉ Lep E θ R K arm ℓ B S lev ord ωs φ (ext S ω) a := by
    unfold Lep obs
    rw [if_neg (by have := hover a hlt; omega)]
    simp
  rw [if_neg this]

```
Author (round 1): [concede] Same narrowing as A1. The title, the FO5 bullet ('a deterministic step toward FO5: a cover under Ctrue, not yet under cumL') and the 'What this gives' paragraph ('covers under Ctrue; under no overflow and persistence, both unproved, these are covers under the true losses') are reworded.
Author (round 2): [concede] Resolved in round 1. This revision also removes the remaining 'good event'/'true covers' phrases (see B6).
Reviewer A (round 1): resolved — Same narrowing as A1, verified in the title. PR.md is not in my copy, so the reworded FO5 and 'What this gives' sentences rest on the author's report, but the title, where the overclaim was, is fixed.
Reviewer B (round 1): resolved — Same narrowing: the title is scoped to Ctrue, and the revised Lean docstrings match. PR.md is not present in my review copy, so I could not read the reworded FO5 and 'What this gives' sentences. The author reports wording ('a cover under Ctrue, not yet under cumL'; 'under no overflow and persistence, both unproved') that would be accurate. The title, which is where the overclaim was, is verifiably fixed.
Reviewer C (round 1): resolved — Same narrowing: title scoped to Ctrue (verified in the gate header). The claim now matches what covered_true_of_good proves.
Reviewer A (round 2): resolved — Same narrowing; grep of the current Pool/P0097 finds no remaining 'true covers' or 'good event' phrase.
Reviewer B (round 2): resolved — Same narrowing, verified in the gate header title. grep -rni 'true covers|good event|true data' over Pool/P0097 returns nothing on the current revision. PR.md is not in my copy, so the body wording rests on the author's report, but the title, where the overclaim was, is fixed.
Reviewer C (round 2): resolved — Same narrowing; on the current revision a grep of the PR files finds no remaining 'true covers' or 'good event' phrase.

### Issue B1 (reviewer B, severity minor)
Location: Pool/P0097/SlotConc.lean: Ctrue / trueOn / covered_true_of_good (and the module docstring 'chain covers under the true losses Ctrue')
Problem: Ctrue is not the true cumulative loss. It is the true loss summed only over epochs where x is in the observation list Lep, i.e. x is a start-pool member AND the pool has ≤ S members (obs returns [] on overflow). So covered_true_of_good yields covers under this observed-epoch loss. Getting covers under the real losses (P0061's cumL, which certificates need) still requires (i) a persistence lemma (a copy in the merge input/filter at time t is present in every epoch of [E f, t)) and (ii) the no-overflow event on [E j, t). The probability of (ii) with estimate-driven merges is the open good-run bound, since P0063 assumes fixed C. trueOn_eq_of_present gives the bridge only under both, and neither is proved. The Ctrue docstring is accurate, but the module header and the theorem docstring call these 'the true losses'. Any description claim of 'estimated covers are true covers' must state this condition; if PR.md claims it unconditionally, this becomes major. Evidence: Definitions: trueOn sums `if x ∈ Lep … a then Σ_r ℓ(aB+r)(arm x) else 0`; Lep = obs S ord (members (startOf …)); P0088 obs = `if Q.card ≤ S then ord Q else []`. Example: two copies entering at epoch 0, both sampled, S = 1, ℓ ≡ 1. The epoch-0 pool has 2 > S members, so Lep = [] and Ctrue x 1 = 0, while x's true loss over epoch 0 is B (and Cfin x 1 = 0 too, so the sandwich is vacuously consistent there).
Author (round 1): [concede] Agreed. Docstrings no longer call Ctrue 'the true losses'. They say 'true losses counted only over the epochs in which the copy occupies a slot', with 0 on overflow (trueOn_eq_zero_of_overflow). Limitations name (i) persistence and (ii) no overflow as unproved, and (ii) as the open good-run bound with estimate-driven merges.
Author (round 2): [concede] Resolved in round 1; no further change.
Reviewer A (round 1): resolved — The module and theorem docstring bodies describe Ctrue as true losses over slot-occupied epochs (0 on overflow) and name the bridge conditions as not assumed; the residual headline wording is tracked as B6.
Reviewer B (round 1): resolved — The module docstring now says 'true losses counted only over the epochs in which the copy occupies a slot (0 on … overflow)'. covered_true_of_good's docstring names the bridge conditions as not assumed. trueOn_eq_zero_of_overflow makes the overflow behaviour explicit.
Reviewer C (round 1): resolved — The module docstring (SlotConc.lean lines 17-20) describes Ctrue as true losses counted only over slot-occupied epochs, 0 on overflow, and the theorem docstring states that trueOn_eq_of_present's hypotheses are NOT assumed.
Reviewer A (round 2): resolved — Docstrings describe Ctrue as true losses over slot-occupied epochs (0 on overflow) and name presence/no-overflow as not assumed.
Reviewer B (round 2): resolved — The docstrings describe Ctrue as true losses counted only over slot-occupied epochs (0 on overflow, trueOn_eq_zero_of_overflow). covered_true_of_good's docstring names presence and no-overflow as not assumed.
Reviewer C (round 2): resolved — Module and theorem docstrings describe Ctrue as true losses over slot-occupied epochs (0 on overflow) and name presence/no-overflow as not assumed.

### Issue B2 (reviewer B, severity minor)
Location: Pool/P0097/Tests.lean
Problem: The new process-specific definitions (Xerr, Lst, Lep, trueOn, errE, Ctrue) have no instance-level test and no negative control. For example, trueOn equals the true loss on a small non-overflow run, and is 0 on an overflow epoch. The tests exercise only the generic adSum lemmas and covered_of_close at w = 0. REVIEW_CHECKLIST asks for definition tests with a negative control. Evidence: Tests.lean contains pm/pm_mean, tail_abs_adSum on a ±1 walk, the constant-increment negative control, covered_of_close with C = C', and the GoodOrd instances; none mention Xerr/trueOn/errE/Ctrue.
Author (round 1): [fixed] Added instance-level tests on a concrete process: two copies entering at epoch 0, B = 3, losses arbitrary. (a) Positive control: with S = 2, trueOn over epoch 0 equals the copy's true loss Σ_{r<3} ℓ r x, via trueOn_eq_of_present. (b) Negative control: with S = 1 the pool overflows and trueOn = 0 whatever ℓ, via the new lemma trueOn_eq_zero_of_overflow. Also tail_err instantiated on this process (with S = 2).
Author (round 2): [fixed] Resolved in round 1 (concrete positive/negative controls and a tail_err instance).
Reviewer A (round 1): resolved — Tests.lean now has a concrete two-copy process (B = 3): a positive control (S = 2, trueOn = true loss via trueOn_eq_of_present/members_start0), a negative control (S = 1, trueOn = 0), and a tail_err instance; it builds per the gate.
Reviewer B (round 1): resolved — Tests.lean now has a concrete process: two copies entering at epoch 0, B = 3. Positive control: with S = 2, trueOn over epoch 0 equals Σ_{r<3} ℓ r x (via trueOn_eq_of_present and the proved members_start0). Negative control: with S = 1, trueOn = 0 for every ℓ. There is also a tail_err instance on the process. The gate builds them.
Reviewer C (round 1): resolved — Tests.lean now has a concrete process (two copies, B = 3). Positive control: S = 2, trueOn equals the true loss via trueOn_eq_of_present and members_start0. Negative control: S = 1, trueOn = 0. Plus a tail_err instance. All build per the gate.
Reviewer A (round 2): resolved — Concrete process tests: positive control (S = 2) via trueOn_eq_of_present, negative control (S = 1) trueOn = 0, plus a tail_err instance.
Reviewer B (round 2): resolved — Tests.lean has a concrete two-copy process (B = 3): a positive control (S = 2, trueOn equals the true loss via trueOn_eq_of_present and members_start0), a negative control (S = 1, trueOn = 0 for every ℓ), and a tail_err instance. The gate builds it.
Reviewer C (round 2): resolved — Concrete-process positive control (S = 2, trueOn = true loss) and negative control (S = 1, trueOn = 0), plus a tail_err instance, all built by the gate.

### Issue B3 (reviewer B, severity major)
Location: PR.md title ('on the good event estimated chain covers are true covers'), and the first limitation bullet ('the deterministic half of FO5 (an estimated cover implies a true cover)'); Lean: Pool.P0097.covered_true_of_good, Pool.P0097.Ctrue
Problem: The title and opening overclaim, which escalates my step-1 issue on Ctrue. The Lean conclusion is a cover under Ctrue = trueOn 0 e. That is the true loss counted only over epochs where the copy is in the observation list, so it is 0 on any epoch where the pool overflows the S slots or the copy is absent. Ctrue is the true loss only under trueOn_eq_of_present's hypotheses: presence in every epoch of the window and no overflow. Neither is proved for the copies and windows a cover uses. Limitation 3 frames the residual as only 'linking this to lifespans in certificates'. But the no-overflow condition is a probabilistic good-run event with estimate-driven merges, which the PR itself lists under 'remaining' (the good-run probability with adapted covers). The persistence part needs a separate lemma. So 'estimated covers are true covers on the good event' is not what is proved: the good event of the theorem is only the concentration event. Fix: retitle to e.g. '…estimated chain covers are chain covers under Ctrue (true loss over the epochs in which the copy occupies a slot)…'. Reword the FO5 bullet the same way. In the limitations, state that identifying Ctrue with the true losses on a cover's intervals needs (i) no pool overflow on [E j, t), an unproven good-run event, and (ii) persistence of pool members since entry, also unproven.
Author (round 1): [concede] Retitled ('...covers under Ctrue (true losses over slot-occupied epochs only)...'). The FO5 bullet is reworded as a step toward FO5. The Ctrue limitation now states that identifying Ctrue with the true losses on a cover's intervals needs (i) no overflow on [E j, t), an unproved good-run event with estimate-driven merges, and (ii) persistence of pool members since entry, also unproved. Neither is assumed by covered_true_of_good.
Author (round 2): [concede] Resolved in round 1; headline leftovers fixed now (B6).
Reviewer A (round 1): resolved — Title is scoped to Ctrue (verified); docstrings state presence and no-overflow are not assumed.
Reviewer B (round 1): resolved — The title is scoped to Ctrue (verified in the gate header). The Lean docstrings state that identifying Ctrue with the true losses needs presence and no overflow, both not assumed. The author reports that the limitations now name (i) no overflow (an unproved good-run event with estimate-driven merges) and (ii) persistence, also unproved, which is what I asked for. I could not read PR.md in my copy, so this rests on the verified title and docstrings plus the author's report.
Reviewer C (round 1): resolved — The title overclaim is fixed (gate header), and the docstrings name both missing conditions as not assumed. PR.md is not in my copy; the reported limitation wording, (i) no overflow as an unproved good-run event and (ii) persistence also unproved, would be accurate.
Reviewer A (round 2): resolved — Title and docstrings scoped to Ctrue; the missing conditions for true-loss covers are stated as unproved.
Reviewer B (round 2): resolved — The title is scoped to Ctrue (gate header), and the Lean docstrings state that identifying Ctrue with the true losses needs presence and no overflow, neither assumed. The author reports that the limitations name both as unproved. I can't read PR.md in my copy, but the verifiable parts are fixed.
Reviewer C (round 2): resolved — Title and headline scoped to Ctrue; docstrings state the two missing conditions (no overflow, persistence) as not assumed.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, prob_bad_le example bullet ('widths √(S·dB)·polylog')
Problem: With z(d) = max(√(4S·dB·L), 2S·L), the width is √(S·dB)·polylog only when dB ≳ S·L. For short windows the width is 2SL, i.e. S·polylog. For example, the widening (len+1)·z for young copies is at least (len+1)·2SL. Please state the max form, or the condition. Also note that the example and the δ arithmetic are not formalized.
Author (round 1): [fixed] The example now states the max form. The width is √(4S·dB·L) only when dB ≥ S·L, and 2S·L (S·polylog) for shorter windows, so young copies' widening is at least (len+1)·2SL. It also says that the example and the δ arithmetic are not formalized.
Author (round 2): [fixed] Resolved in round 1 (max form stated, not formalized).
Reviewer A (round 1): resolved — This is a description-only wording point, and the reported max-form statement (√(4S·dB·L) only for dB ≥ SL, 2SL otherwise, not formalized) is mathematically correct.
Reviewer B (round 1): resolved — The author reports the max form, the dB ≥ S·L condition, and the S·polylog width for short windows, together with a not-formalized note. This is a wording fix that does not touch the Lean. My Evidence/NonVacuous.lean confirms the max-form width satisfies prob_bad_le's hypothesis.
Reviewer C (round 1): resolved — This is a description-only wording point. I cannot read the revised PR.md in my copy, but the reported max-form statement (√(4S·dB·L) for dB ≥ SL, 2SL otherwise, not formalized) is correct.
Reviewer A (round 2): resolved — Description-only wording; the max-form width statement is correct and marked not formalized.
Reviewer B (round 2): resolved — A description-only wording point. The reported max-form statement (√(4S·dB·L) for dB ≥ SL, 2SL otherwise, not formalized) is correct, and my Evidence/NonVacuous.lean confirms that the width satisfies prob_bad_le's hypothesis.
Reviewer C (round 2): resolved — Description-only wording; the reported max-form width statement (not formalized) is correct.

### Issue B5 (reviewer B, severity minor)
Location: Pool/P0097/Tests.lean (step-1 issue, unchanged)
Problem: There is no instance-level test or negative control for Xerr, trueOn, errE or Ctrue. For example: trueOn equals the true loss on a small non-overflow run, and is 0 on an overflow epoch. The latter test would also document the meaning of Ctrue that the major issue is about.
Author (round 1): [fixed] Same as B2: the trueOn positive/negative controls on a concrete process, plus a tail_err instance.
Author (round 2): [fixed] Duplicate of B2, resolved in round 1.
Reviewer A (round 1): resolved — Duplicate of B2, fixed by the same tests.
Reviewer B (round 1): resolved — Duplicate of B2; resolved by the same added tests.
Reviewer C (round 1): resolved — Duplicate of B2, fixed by the same tests.
Reviewer A (round 2): resolved — Duplicate of B2, fixed by the same tests.
Reviewer B (round 2): resolved — Duplicate of B2, fixed by the same tests.
Reviewer C (round 2): resolved — Duplicate of B2, fixed by the same tests.

### Issue B6 (reviewer B, severity minor)
Location: Pool/P0097/SlotConc.lean, docstring of covered_true_of_good (first line, bold)
Problem: The bold headline still reads '**Estimated covers are true covers on the good event.**', the exact phrase the round-1 narrowing removed elsewhere. The docstring body two lines below correctly says 'under Ctrue … NOT assumed here', so this is a leftover wording inconsistency, not a false statement. Suggested: '**Estimated covers are covers under Ctrue on the concentration event.**'
Author (round 2): [fixed] Fixed every leftover. SlotConc.lean section header → '### Estimated covers are covers under `Ctrue` on the concentration event'. covered_true_of_good's bold headline → '**Estimated covers are covers under `Ctrue` on the concentration event.**'. CoverClose.lean module docstring → 'turns estimated covers into covers under `Ctrue` (true losses over slot-occupied epochs)'. PR.md bullet: 'On the good event' → 'On the concentration event'. A grep finds no remaining 'true covers' or 'good event' in the PR. Wording only; the Lean statements are unchanged.
Reviewer A (round 1): unresolved — Still present on the current revision: SlotConc.lean line 356 section header '### Estimated covers are true covers on the good event' and line 370 bold headline '**Estimated covers are true covers on the good event.**' (also CoverClose.lean line 9 'turns estimated covers into true covers'). The bodies are correct, so it is a minor wording inconsistency, not a false statement; it should read 'covers under Ctrue on the concentration event'.
Reviewer C (round 1): unresolved — Still present on the current revision: SlotConc.lean line 370 docstring headline '**Estimated covers are true covers on the good event.**' and the section header at line 356 '### Estimated covers are true covers on the good event'. The docstring body two lines below is correct, so this is a minor wording inconsistency only. Suggested: 'covers under Ctrue on the concentration event'.
Reviewer A (round 2): resolved — Verified on the current revision: grep -rn 'true covers\|good event' over Pool/P0097 returns nothing; the section header, the covered_true_of_good headline and the CoverClose module docstring now say 'covers under Ctrue'.
Reviewer B (round 2): resolved — Verified on the current revision: SlotConc.lean:356 reads '### Estimated covers are covers under `Ctrue` on the concentration event', :370 has the same headline, and CoverClose.lean:9 says 'covers under `Ctrue` (true losses over slot-occupied epochs)'. grep finds no 'true covers' / 'good event' left.
Reviewer C (round 2): resolved — Fixed on the current revision: SlotConc.lean line 356 header and line 370 headline now read 'Estimated covers are covers under `Ctrue` on the concentration event'; grep finds no 'true covers' / 'good event' in the PR files.

### Issue C1 (reviewer C, severity minor)
Location: SlotConc.lean / Pool.P0097.Ctrue, Pool.P0097.covered_true_of_good (docstring 'chain cover ... under the true losses Ctrue') and module docstring 'estimated chain covers are chain covers under the true losses'
Problem: Ctrue is not the cumulative true loss: it is the true loss restricted to epochs in which the copy is in the observation list, and the list is empty on every epoch whose start pool has more than S members (obs). So a 'true cover' here is a cover under ω-dependent truncated data; on overflow epochs all copies have Ctrue increment 0. Identifying Ctrue with the true cumulative losses needs trueOn_eq_of_present for the coveree and every chain arm on the relevant intervals (members present, pool ≤ S), which is not part of covered_true_of_good's statement. Downstream uses (certificates in true losses) must add that conjunction; the docstrings should say 'true losses on occupied epochs' or state the bridge condition explicitly.
Author (round 1): [concede] Docstrings of the module and of covered_true_of_good now say 'Ctrue: true losses over slot-occupied epochs only' and state the bridge conditions (trueOn_eq_of_present's presence and no-overflow hypotheses) explicitly, as not assumed. The overflow behaviour is a lemma (trueOn_eq_zero_of_overflow) with a test.
Author (round 2): [concede] Resolved in round 1; headline leftover fixed now (B6).
Reviewer A (round 1): resolved — The docstring bodies now describe Ctrue correctly and state the bridge conditions as not assumed; the leftover headline is B6.
Reviewer B (round 1): resolved — The module and theorem docstrings now describe Ctrue as true losses over slot-occupied epochs and state the bridge conditions as not assumed. The overflow lemma and its test document the meaning.
Reviewer C (round 1): resolved — The module docstring and covered_true_of_good's body now describe Ctrue as true losses over slot-occupied epochs only and state the bridge conditions as not assumed (apart from the leftover headline, tracked as B6).
Reviewer A (round 2): resolved — Docstrings state the Ctrue meaning and the bridge conditions; the headline leftover is fixed (B6).
Reviewer B (round 2): resolved — The docstrings, including the headline (B6), say covers under Ctrue with the bridge conditions not assumed. The overflow lemma and its test document the meaning.
Reviewer C (round 2): resolved — Docstrings, including the headline (B6), now say covers under Ctrue with the bridge conditions not assumed.

### Issue C2 (reviewer C, severity minor)
Location: Tests.lean
Problem: The tests instantiate only the generic adapted-sum tail (fair ±1 walk) and covered_of_close with w = 0. None of the process-level theorems (tail_estimate, tail_err, prob_bad_le, covered_true_of_good, trueOn_eq_of_present) is instantiated. I checked non-vacuity of tail_estimate myself on a small instance, so this is not a defect, but a test instantiating tail_estimate/prob_bad_le on a concrete process would document it.
Author (round 1): [fixed] Added an example instantiating tail_err on a concrete process (two copies, S = 2, B = 3, one epoch, window [0,1)). To stay under the 800-line limit I removed two Gaussian-range lemmas implied by the Bernstein ones: tail_estimate (implied by tail_err, whose minimum is the Gaussian term for z ≤ 2(e₂−e₁)B) and the generic tail_abs_adSum (implied by tail_abs_adSum_all). The ±1-walk test now uses tail_abs_adSum_all.
Author (round 2): [fixed] Resolved in round 1 (tail_err instantiated on a concrete process).
Reviewer A (round 1): resolved — tail_err is instantiated on a concrete process. Removing tail_estimate and tail_abs_adSum loses nothing: for 0 ≤ z ≤ 2dB, z²/(4S·dB) ≤ z/(2S), so the Bernstein minimum is the Gaussian term and the _all versions imply the removed ones.
Reviewer B (round 1): resolved — tail_err is now instantiated on a concrete process in Tests.lean. Dropping tail_estimate and the generic tail_abs_adSum loses nothing. For 0 ≤ z ≤ 2dB, z²/(4S·dB) ≤ z/(2S), so tail_err's minimum is the Gaussian term and tail_err implies the removed tail_estimate. Likewise tail_abs_adSum_all implies tail_abs_adSum. covered_true_of_good and prob_bad_le are not instantiated on the process; my step-1 evidence shows prob_bad_le's hypotheses are satisfiable.
Reviewer C (round 1): resolved — tail_err is instantiated on a concrete process in Tests.lean. Removing tail_estimate loses nothing: for 0 ≤ z ≤ 2dB we have z²/(4S·dB) ≤ z/(2S), so tail_err's minimum is the Gaussian term and tail_err implies the removed statement. The same holds for tail_abs_adSum_all ⇒ tail_abs_adSum.
Reviewer A (round 2): resolved — tail_err is instantiated on a concrete process; the removed Gaussian-range lemmas are implied by the Bernstein versions (z²/(4S·dB) ≤ z/(2S) for z ≤ 2dB).
Reviewer B (round 2): resolved — tail_err is instantiated on a concrete process. Removing tail_estimate and tail_abs_adSum loses nothing: for 0 ≤ z ≤ 2dB, z²/(4S·dB) ≤ z/(2S), so the Bernstein minimum is the Gaussian term and the _all versions imply them.
Reviewer C (round 2): resolved — tail_err is instantiated on a concrete process. The removed tail_estimate and tail_abs_adSum are implied by tail_err and tail_abs_adSum_all, because for z ≤ 2dB the minimum in the Bernstein bound is the Gaussian term.

### Issue C3 (reviewer C, severity minor)
Location: PR.md title ('estimated chain covers are true covers') and the covered_true_of_good bullet ('under the true data Ctrue')
Problem: Wording: 'true covers' and 'true data' refer to Ctrue, which is the true loss only on epochs where the copy occupies a slot (0 on epochs where the pool overflows S). The limitations paragraph states this correctly, so the claim is scoped in the first lines, but the title would be exact as '... are covers under the true losses on occupied epochs (Ctrue)'. Not a defect.
Author (round 1): [concede] Title and covered_true_of_good bullet reworded to 'covers under Ctrue (true losses over slot-occupied epochs only)'.
Author (round 2): [concede] Resolved in round 1 (title reworded).
Reviewer A (round 1): resolved — Title reworded and verified in the gate header.
Reviewer B (round 1): resolved — The title and the theorem's description are reworded to 'covers under Ctrue (true losses over slot-occupied epochs only)'.
Reviewer C (round 1): resolved — The title is reworded to 'covers under Ctrue (true losses over slot-occupied epochs only)', verified in the gate header.
Reviewer A (round 2): resolved — Title reworded, verified in the gate header.
Reviewer B (round 2): resolved — Title reworded to 'covers under Ctrue (true losses over slot-occupied epochs only)', verified in the gate header.
Reviewer C (round 2): resolved — Title reworded to 'covers under Ctrue (true losses over slot-occupied epochs only)', verified in the gate header.


## Panel 1 (first): final votes
- Reviewer A: accept — The Lean is correct and the statements are the intended mathematics: variance-sensitive Freedman/Bernstein tails for adapted coin sums, the slot-estimate identity and concentration with window-length widths, the union bound, and the cover sandwich. The one defect I found was the overclaim that estimated covers are 'true covers'. It is fixed: the title, the docstrings and the headlines now say 'covers under Ctrue (true losses over slot-occupied epochs only)'. The overflow behaviour my evidence exhibits is now a PR lemma (trueOn_eq_zero_of_overflow) with a negative-control test, and the missing bridge conditions are stated as unproved.
- Reviewer B: accept — The mathematics is kernel-checked and correct: the variance-sensitive adapted tails, the adapted identity for errE, the union bound with window-length widths, and the cover sandwich. The hypotheses are satisfiable (my Evidence/NonVacuous.lean). The only defect was an overclaim ('true covers'). It is fixed: the title and every docstring are scoped to Ctrue, the overflow behaviour is a lemma with a test, and the missing bridge conditions are stated as not assumed. A grep finds no 'true covers' or 'good event' left. One caveat: PR.md is not in my review copy, so the body wording rests on the author's report. The gate-printed title is verified.
- Reviewer C: accept — The Lean is correct and non-vacuous. The adapted-sum Freedman/Bernstein tails, the slot-estimate concentration (mean 0, variance ≤ S, range ≤ S), the union bound and the cover sandwich all prove what they state, and tail_err is instantiated on a concrete process. All overclaims about 'true covers' are fixed on the current revision: the title, docstrings and headlines say covers under Ctrue (true losses over slot-occupied epochs only), and the bridge conditions (no overflow, persistence) are stated as unproved.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands