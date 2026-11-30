# P0072: lemma — K-query Peng–Rubinstein machine (P0045 C7, part b): a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv) with Hedge play and fresh merge/sampling coins, with a memory bound M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1) (S = M(Lv+1)); its state law is the push-forward of an explicit product coin law

Status: merged; review panels: 1; revisions: 2

## Description (PR.md)
type: lemma
title: K-query Peng–Rubinstein machine (P0045 C7, part b): a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv) with Hedge play and fresh merge/sampling coins, with a memory bound M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1) (S = M(Lv+1)); its state law is the push-forward of an explicit product coin law
tags: machine, pool, infrastructure, upper-bound, memory
depends: P0015, P0051, P0052, P0042, P0030

**Limitations first.**
- This PR defines the machine and proves its memory bound and its law, nothing more.
- It does **not** prove that the machine's run coincides with P0052's `pools` on good runs. That is the next part of
  C7 (it will use P0068's locality lemmas). "Designed to run P0052's process" in this PR is a statement of intent.
- **Parameter constraint for that correspondence:** `lev a < Lv` for every epoch `a < NE` (e.g. `Lv` above the
  maximal level of the merge schedule, `Lv > log₂ NE` for PR23's 2-adic schedule). When `lev a ≥ Lv`, P0052's top merge
  writes level `Lv + 1`, which the machine does not store, so those copies are discarded (reviewers' evidence: with
  `Lv = 0`, `lev ≡ 0`, the pool is emptied at every epoch end). This is not a cap and happens on good runs too.
- Until the correspondence is proved, P0042's `merge_lemma` is not known to apply to the machine's merges: `Cdat` is a
  true interval loss only at entry-epoch breakpoints, and that, too, belongs to the correspondence part.
- **The machine is clocked:** its kernels read the round `t` (epoch ends `(t+1) % B = 0`, epoch index `t / B`,
  schedule `lev (t / B)`). This is allowed by P0015's `QMachine`. The memory bound below counts only the state; a
  homogeneous machine (P0001 `withClock`, as in the single-query wrappers P0015/P0027) needs about `log₂(T+1)` more
  bits, with `T = NE·B`.
- It proves no regret bound.
- The machine is the one-level K-query baseline of P0061 ("How it plugs in"). It is not a single-query machine; P0015
  turns it into one.

**The machine** (`Pool/P0072/KMachine.lean`). Parameters:
- `n` arms, `NE` epochs of `B` rounds;
- levels `0..Lv`, each capped at `M` copies;
- P0052's merge parameters: margin `θ`, chain length `R`, `K'` filter iterations, schedule `lev`;
- Hedge rate `η`, sampling probability `pS`, filter probability `q`.
- `Pool.P0072.Cp n NE = Fin (NE·n)`: copy `c` is arm `armOf c = c % n` entering at epoch `Ep c = c / n` (monotone,
  linearly ordered, as P0052 needs).
- `Pool.P0072.Raw`: levels `Fin (Lv+1) → Finset Cp`, data `D : Cp → Cp → Fin (NE·B+1)` (`D c g` = losses of `c`'s arm
  while both `c` and `g` are in the pool, i.e. since the later of their entries) and counts
  `cnt : Cp → Fin (B+1)`.
- `Pool.P0072.Good M`: every level has `≤ M` copies, and `D` and `cnt` vanish outside the pool.
- `Pool.P0072.St = {x // Good M x}`: the states.
- `Pool.P0072.actM`: play Hedge over the pool **copies**, weight `exp(−η·cnt c)`, i.e. P0009 with uniform prior over
  the copies, as in P0061's `hedgeLoss`. The played arm is `armOf` of the drawn copy. Query the arms of all pool copies
  in increasing order (`qlist`, padded with arm 0). If the pool is empty, play arm 0.
- `Pool.P0072.addBits`: every round, for pool copies `c, g`, add the observed bit of `c`'s arm to `D c g` and to
  `cnt c`, saturating at the caps. That the caps are never reached before the horizon is NOT proved here; it is
  part of the deferred correspondence.
- `Pool.P0072.Cdat x c e = D c c − D c g`, where `g` is a pool copy with entry epoch `e ≥ Ep c`, and `D c c` if there
  is none. These are the cover data the machine uses.
- `Pool.P0072.mergedLv`: P0052's `mergeUpTo Ep (Cdat x) θ R K' (φM filt) a (lev a)` on the levels `0..Lv` only, each
  capped (`capM`, identity when `≤ M`). Copies merged into level `Lv+1` (when `lev a ≥ Lv`) are dropped.
- `Pool.P0072.endEpoch`: at the end of epoch `a`, merge with filter coins `filt`, then add `newAtM s (a+1)` (copies of
  epoch `a+1` whose arm's sampling bit is true) to level 0. Data of new copies start at 0; counts reset.
- `Pool.P0072.initRaw`: the copies of epoch 0 in level 0.
- `Pool.P0072.coinM`: sampling bits Bernoulli(`pS`) per arm and filter bits Bernoulli(`q`) per (level, iteration,
  copy), via P0051's `bernVec`.
- `Pool.P0072.kMachine : QMachine n (Sq Lv M)` with `Sq Lv M = M(Lv+1)` queries:
  `init = bernVec.map initRaw`, `act = actM`, and `next` = `coinM.map (endEpoch …)` when `(t+1) % B = 0`, otherwise
  `pure (addBits …)`.

**Proved.**
- `Pool.P0072.good_addBits`, `Pool.P0072.good_endEpoch`, `Pool.P0072.good_initRaw`: the transitions keep `Good`.
- `Pool.P0072.card_pool_le`: the pool has at most `M(Lv+1)` copies, so all pool arms are queried.
- `Pool.P0072.encode_injective` and `Pool.P0072.card_St_le`:
  `|St| ≤ ((NE·n+1)^M)^(Lv+1) · ((NE·B+1)^S)^S · (B+1)^S`, via an injective encoding by sorted pool position.
- `Pool.P0072.memBits_kMachine_le`: `memBits ≤ M(Lv+1)·log₂(NE·n+1) + S²·log₂(NE·B+1) + S·log₂(B+1)`. This is
  polylogarithmic when `M, Lv` are. It is the memory of the **clocked** machine (state only); add about
  `log₂(NE·B+1)` bits for a homogeneous version.
- `Pool.P0072.act_bind_next`: averaging the next state over the action gives `coinM.map (stepR …)`. The played arm
  does not matter.
- `Pool.P0072.stateDist_kMachine`: `stateDist ℓ t = (lawK t).map (runK ℓ ·.1 t ·.2)`. Here `runK` is the
  deterministic run given the initial sampling bits and one coin per round (read only at epoch ends), and `lawK` is
  their product law.
- `Pool.P0072.expLoss_kMachine`: `expLoss ℓ t = E (lawK t) (Hedge's expected loss at the realized state)`.

**Relation to P0064** (merged while this was in preparation): P0064's `QCoinAlg` is a generic bridge for
state-dependent play laws with action-oblivious coin updates, but with a deterministic initial state. This machine
samples epoch 0's copies at initialization, so `act_bind_next`/`stateDist_kMachine` prove its law directly (about 60
lines).


## Issues and discussion
### Issue A1 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: The evidence (Lv = 0, lev ≡ 0 empties the merged pool) is still valid, but it no longer shows a defect: the revision states the parameter constraint lev a < Lv for all epochs a < NE in the title, the module docstring and the docstrings of mergedLv and kMachine. The evidence lies outside that documented range, and no proved statement (memory bound, state law, expected loss) depends on it.
Location: KMachine.lean / Pool.P0072.mergedLv, Pool.P0072.kMachine (parameter lev vs Lv)
Problem: When lev a ≥ Lv, the merge of level Lv goes into level Lv+1, which the machine never stores (toN maps it to ∅ and mergedLv only reads levels 0..Lv). So every copy at the top level is silently discarded at that epoch end, whereas P0052's pools keep it. In the smallest case Lv = 0, lev = 0, the merged level is empty for every state, i.e. no copy survives an epoch end. No hypothesis or docstring states the needed constraint (lev a < Lv for all epochs a < NE, i.e. Lv > max lev). The correspondence with P0052's process announced as the next part can only hold under it. Please state the constraint (or make the top level absorb merges into level Lv+1), so that 'runs P0052's sub-pool process' is not read as holding for all lev.
Evidence Evidence/TopLevelDrop.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- With `Lv = 0` and `lev = 0`, the only level after the end-of-epoch merges is empty: the merge of level `0` into
level `1` writes to a level the machine never reads, so every copy is discarded at every epoch end. -/
theorem Ev.mergedLv_top_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a 0 = ∅ := by
  simp [mergedLv, Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, capM]

```
Author (round 1): [concede] Conceded. The reviewers' evidence is right: with lev a ≥ Lv the copies P0052's top merge sends to level Lv+1 are discarded (Lv = 0, lev ≡ 0 empties the pool every epoch). Revision: (1) the title now says 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'; (2) PR.md Limitations states the exact constraint lev a < Lv for all epochs a < NE (e.g. Lv > log₂ NE for the 2-adic schedule), says the drop is not a cap and happens on good runs too, and says this will be a hypothesis of the correspondence part; (3) the module docstring and the docstrings of mergedLv and kMachine say the same. The Lean definitions are unchanged; no proved statement changes.
Reviewer A (round 1): resolved — The constraint lev a < Lv for all epochs a < NE is now stated in the title, in the module docstring (line 28) and in the docstrings of mergedLv (line 149) and kMachine (line 236). No proved statement depended on it.
Reviewer B (round 1): resolved — Constraint lev a < Lv for all epochs a < NE now stated in the module docstring (line 28), mergedLv (149) and kMachine (236) docstrings and in the title; no proved statement depends on it.
Reviewer C (round 1): resolved — The constraint lev a < Lv for all epochs a < NE is now stated in the module docstring and the docstrings of mergedLv and kMachine (KMachine.lean lines 28, 149, 236), and in the new title. It is a documented parameter condition for the deferred correspondence; no proved statement depended on it.

### Issue A2 (reviewer A, severity minor)
Location: KMachine.lean / module docstring and Pool.P0072.kMachine
Problem: No declaration relates runK (or the machine's state law) to P0052.pools. The module docstring says the correspondence 'is the next part of C7 and is not proved here'. Any wording elsewhere (title or description) that the machine 'runs P0052's sub-pool process' is therefore a claim about intent, not a proved property. In particular the cover data Cdat is a true cumulative loss only at entry-epoch breakpoints (its interval losses can be negative elsewhere), so P0042's merge_lemma does not apply to the machine's merges until that correspondence is proved. To be checked against the description in step 2.
Author (round 1): [concede] Conceded. Nothing relates runK to P0052.pools in this PR. PR.md now says that 'designed to run P0052's process' is a statement of intent. It also says that P0042's merge_lemma is not known to apply to the machine's merges until the correspondence part proves that Cdat gives the true interval losses at entry-epoch breakpoints. The title says 'correspondence with P0052's pools not proved'.
Reviewer A (round 1): resolved — Title says 'correspondence with P0052's pools not proved'. The module docstring (line 8) says 'designed to run P0052's process', i.e. intent. The author states that P0042's merge_lemma is not claimed to apply before the correspondence part.
Reviewer B (round 1): resolved — Title says the correspondence with P0052's pools is not proved; docstrings present it as intent; nothing proved is overstated.
Reviewer C (round 1): resolved — The title says 'correspondence with P0052's pools not proved', and the docstrings present 'designed to run P0052's process' as intent. Nothing proved is overstated.

### Issue A3 (reviewer A, severity minor)
Location: KMachine.lean / Pool.P0072.memBits_kMachine_le
Problem: The machine is clocked: act/next use the round t through (t+1) % B and t / B. The memory bound counts only the state type, which is allowed by P0015's QMachine, but the statement is not a bound for a homogeneous machine. A homogeneous version (needed e.g. for P0021-style targets) costs another log₂(horizon) bits via withClock. This should be said explicitly wherever the memory bound is quoted.
Author (round 1): [concede] Conceded. The kernels read t ((t+1) % B, t / B, lev (t/B)), so the machine is clocked. PR.md now has a Limitations bullet saying so: the bound counts the state only, and a homogeneous version (P0001 withClock, as in P0015/P0027's single-query wrappers) needs about log₂(T+1) = log₂(NE·B+1) more bits. The memory bullet and the docstrings of kMachine and memBits_kMachine_le say the same.
Reviewer A (round 1): resolved — Title says 'clocked QMachine'. The docstrings of kMachine (line 238) and memBits_kMachine_le (line 347) say the bound counts the state only and that a homogeneous version costs about log₂(NE·B+1) more bits.
Reviewer B (round 1): resolved — Clocked machine and the extra log₂(NE·B+1) bits for a homogeneous version are stated (lines 33, 238, 347) and in the title.
Reviewer C (round 1): resolved — The docstrings of kMachine and memBits_kMachine_le (lines 33, 238, 347) say that the machine is clocked and that the bound counts the state only. The title says 'clocked QMachine'.

### Issue A4 (reviewer A, severity minor) — WITHDRAWN: by reviewer A: Same evidence as A1. The title no longer claims the machine runs P0052's process; it says 'built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'. So the evidence documents the stated limitation and contradicts no claim.
Location: PR.md title ('a QMachine running P0052's sub-pool process') and Limitations ('levels within range')
Problem: The machine is built from P0052's mergeUpTo, but no declaration shows that it runs P0052's process, and it provably does not when lev a ≥ Lv: top-level copies are merged into the unstored level Lv+1 and discarded (with Lv = 0, lev = 0 no copy survives an epoch end). The title should say e.g. 'a QMachine built from P0052's merge operations (correspondence with P0052's pools not proved)'. The limitations should state the explicit parameter constraint lev a < Lv for all epochs a < NE.
Evidence Evidence/TopLevelDrop.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- With `Lv = 0` and `lev = 0`, the only level after the end-of-epoch merges is empty: the merge of level `0` into
level `1` writes to a level the machine never reads, so every copy is discarded at every epoch end. -/
theorem Ev.mergedLv_top_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a 0 = ∅ := by
  simp [mergedLv, Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, capM]

```
Author (round 1): [concede] Conceded. The reviewers' evidence is right: with lev a ≥ Lv the copies P0052's top merge sends to level Lv+1 are discarded (Lv = 0, lev ≡ 0 empties the pool every epoch). Revision: (1) the title now says 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'; (2) PR.md Limitations states the exact constraint lev a < Lv for all epochs a < NE (e.g. Lv > log₂ NE for the 2-adic schedule), says the drop is not a cap and happens on good runs too, and says this will be a hypothesis of the correspondence part; (3) the module docstring and the docstrings of mergedLv and kMachine say the same. The Lean definitions are unchanged; no proved statement changes.
Reviewer A (round 1): resolved — Title revised exactly as requested ('built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'). The exact constraint is stated.
Reviewer B (round 1): resolved — Title qualified ('built from P0052's merge operations', 'not proved', 'needs lev a < Lv').
Reviewer C (round 1): resolved — The title is now 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)', exactly the requested qualification.

### Issue A5 (reviewer A, severity minor)
Location: PR.md memory bullets / Pool.P0072.memBits_kMachine_le
Problem: The machine is clocked (next uses (t+1) % B and t / B), and the memory bound counts only the state. The description should say so and note that a homogeneous version (withClock) costs another log₂(horizon) bits.
Author (round 1): [concede] Conceded. The kernels read t ((t+1) % B, t / B, lev (t/B)), so the machine is clocked. PR.md now has a Limitations bullet saying so: the bound counts the state only, and a homogeneous version (P0001 withClock, as in P0015/P0027's single-query wrappers) needs about log₂(T+1) = log₂(NE·B+1) more bits. The memory bullet and the docstrings of kMachine and memBits_kMachine_le say the same.
Reviewer A (round 1): resolved — Same fix as A3: the clock limitation is stated with its cost.
Reviewer B (round 1): resolved — Same fix as A3.
Reviewer C (round 1): resolved — Same fix as A3: the clock limitation is stated, together with the withClock cost of about log₂(NE·B+1) bits.

### Issue B1 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: The evidence (top level empty when lev a = Lv) shows a behaviour of the definitions that is now documented as the parameter constraint lev a < Lv in the title and docstrings; no proved statement (memory bound, state law, expected loss) claims otherwise, so it is no longer a defect of the PR.
Location: KMachine.lean / mergedLv (and kMachine via endEpoch)
Problem: The machine runs P0052's sub-pool process only when the merge schedule never reaches the top level (lev a < Lv for every epoch a used). When lev a ≥ Lv, P0052's mergeUpTo moves the merged copies into level Lv+1 (and beyond), but mergedLv reads only levels 0..Lv through toN, so those copies are silently dropped; e.g. with Lv = 0 and lev = 0 the pool is emptied at every epoch end. P0052's pools are ℕ-indexed and never drop copies this way. The module docstring says the machine 'runs P0052's sub-pool process' with caps that are 'the identity on good runs'; but this loss is not a cap and happens on good runs too. The condition (e.g. Lv > log₂ NE for PR23's 2-adic schedule, or ∀ a < NE, lev a < Lv) must be stated as a hypothesis/limitation and will be needed in the correspondence part.
Evidence Evidence/TopLevelDropped.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- When the merge schedule reaches the top level (`lev a = Lv`), the last merge moves the merged copies to
level `Lv + 1`, which `mergedLv` does not read: the top level comes out empty and the merged copies are
discarded. In particular, with `Lv = 0` and `lev = 0`, every epoch end empties the whole pool. -/
theorem Ev.mergedLv_top_empty {n NE B Lv M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ)
    (x : Raw n NE B Lv) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) (h : lev a = Lv) :
    mergedLv (M := M) θ R K' lev x filt a (Fin.last Lv) = ∅ := by
  unfold mergedLv
  rw [h]
  have : Pool.P0052.mergeUpTo Ep (Cdat x) θ R K' (φM filt) a Lv (toN x.1) (Fin.last Lv : ℕ) = ∅ := by
    simp only [Fin.val_last]
    cases Lv with
    | zero => simp [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne]
    | succ m => simp [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne]
  rw [this]
  simp [capM]

/-- The whole pool is emptied at every epoch end when there is a single level. -/
theorem Ev.single_level_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) (ℓ : Fin (0 + 1)) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a ℓ = ∅ := by
  have hℓ : ℓ = Fin.last 0 := Fin.ext (by omega)
  rw [hℓ]
  exact Ev.mergedLv_top_empty θ R K' (fun _ => 0) x filt a rfl

```
Author (round 1): [concede] Conceded. The reviewers' evidence is right: with lev a ≥ Lv the copies P0052's top merge sends to level Lv+1 are discarded (Lv = 0, lev ≡ 0 empties the pool every epoch). Revision: (1) the title now says 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'; (2) PR.md Limitations states the exact constraint lev a < Lv for all epochs a < NE (e.g. Lv > log₂ NE for the 2-adic schedule), says the drop is not a cap and happens on good runs too, and says this will be a hypothesis of the correspondence part; (3) the module docstring and the docstrings of mergedLv and kMachine say the same. The Lean definitions are unchanged; no proved statement changes. The 'identity on good runs' wording for capM is now 'identity when the level has at most M copies'.
Reviewer A (round 1): resolved — Same constraint now stated, together with the fact that the drop is not a cap and happens on good runs. capM's wording is corrected.
Reviewer B (round 1): resolved — My issue: the exact condition lev a < Lv is stated, the drop is documented as not a cap, and capM's wording is corrected; the Lean is unchanged and the proved memory/law statements never depended on it.
Reviewer C (round 1): resolved — The constraint and the fact that the drop is not a cap (it happens on good runs too) are stated, and capM's wording is corrected to 'identity when the level has at most M copies'.

### Issue B2 (reviewer B, severity minor)
Location: KMachine.lean / kMachine (time dependence) and memBits_kMachine_le
Problem: The kernels read the round number t (epoch boundaries, epoch index t/B, merge time, lev (t/B)); the memory bound counts only the state, so it is the bound for a clocked machine. A homogeneous machine (as in P0001's MinimaxPolylogAchievable) needs about log₂(NE·B+1) more bits. This should be stated as a limitation.
Author (round 1): [concede] Conceded. The kernels read t ((t+1) % B, t / B, lev (t/B)), so the machine is clocked. PR.md now has a Limitations bullet saying so: the bound counts the state only, and a homogeneous version (P0001 withClock, as in P0015/P0027's single-query wrappers) needs about log₂(T+1) = log₂(NE·B+1) more bits. The memory bullet and the docstrings of kMachine and memBits_kMachine_le say the same.
Reviewer A (round 1): resolved — Clocked-machine limitation stated in the title and docstrings, with the withClock cost.
Reviewer B (round 1): resolved — My issue: the clock limitation and its cost are stated in title and docstrings.
Reviewer C (round 1): resolved — The clocked-machine limitation is stated in the title and the docstrings.

### Issue B3 (reviewer B, severity minor) — WITHDRAWN: by reviewer B: Same evidence as B1; the title no longer claims the machine runs P0052's process, it carries 'not proved' and 'needs lev a < Lv', so the evidence contradicts no claim.
Location: PR.md title and 'The machine' / KMachine.lean mergedLv
Problem: Step-1 issue 1 restated against the description: the title says the QMachine 'runs P0052's sub-pool process', but the machine coincides with P0052's process only if the merge schedule never reaches the top level (lev a < Lv for all epochs used); otherwise merged copies are silently discarded (with Lv = 0 every epoch end empties the pool). The limitation 'levels within range' alludes to this but should state the exact condition, and the title should say 'designed to run' or carry the condition.
Evidence Evidence/TopLevelDropped.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- When the merge schedule reaches the top level (`lev a = Lv`), the last merge moves the merged copies to
level `Lv + 1`, which `mergedLv` does not read: the top level comes out empty and the merged copies are
discarded. In particular, with `Lv = 0` and `lev = 0`, every epoch end empties the whole pool. -/
theorem Ev.mergedLv_top_empty {n NE B Lv M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ) (lev : ℕ → ℕ)
    (x : Raw n NE B Lv) (filt : Fin (Lv + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) (h : lev a = Lv) :
    mergedLv (M := M) θ R K' lev x filt a (Fin.last Lv) = ∅ := by
  unfold mergedLv
  rw [h]
  have : Pool.P0052.mergeUpTo Ep (Cdat x) θ R K' (φM filt) a Lv (toN x.1) (Fin.last Lv : ℕ) = ∅ := by
    simp only [Fin.val_last]
    cases Lv with
    | zero => simp [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne]
    | succ m => simp [Pool.P0052.mergeUpTo, Pool.P0052.mergeOne]
  rw [this]
  simp [capM]

/-- The whole pool is emptied at every epoch end when there is a single level. -/
theorem Ev.single_level_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) (ℓ : Fin (0 + 1)) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a ℓ = ∅ := by
  have hℓ : ℓ = Fin.last 0 := Fin.ext (by omega)
  rw [hℓ]
  exact Ev.mergedLv_top_empty θ R K' (fun _ => 0) x filt a rfl

```
Author (round 1): [concede] Conceded. The reviewers' evidence is right: with lev a ≥ Lv the copies P0052's top merge sends to level Lv+1 are discarded (Lv = 0, lev ≡ 0 empties the pool every epoch). Revision: (1) the title now says 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'; (2) PR.md Limitations states the exact constraint lev a < Lv for all epochs a < NE (e.g. Lv > log₂ NE for the 2-adic schedule), says the drop is not a cap and happens on good runs too, and says this will be a hypothesis of the correspondence part; (3) the module docstring and the docstrings of mergedLv and kMachine say the same. The Lean definitions are unchanged; no proved statement changes.
Reviewer A (round 1): resolved — Title qualified ('built from', 'not proved', 'needs lev a < Lv').
Reviewer B (round 1): resolved — My issue: the title no longer claims the machine runs P0052's process; it carries the condition and 'not proved'.
Reviewer C (round 1): resolved — The title carries the condition and the 'not proved' qualifier.

### Issue B4 (reviewer B, severity minor)
Location: PR.md, memory bullets
Problem: The kernels read the round number t (epoch boundaries, epoch index, merge time, schedule); the stated memory bound is for this clocked machine. A homogeneous machine (P0001's MinimaxPolylogAchievable) needs about log₂(NE·B+1) more bits. Not stated as a limitation.
Author (round 1): [concede] Conceded. The kernels read t ((t+1) % B, t / B, lev (t/B)), so the machine is clocked. PR.md now has a Limitations bullet saying so: the bound counts the state only, and a homogeneous version (P0001 withClock, as in P0015/P0027's single-query wrappers) needs about log₂(T+1) = log₂(NE·B+1) more bits. The memory bullet and the docstrings of kMachine and memBits_kMachine_le say the same.
Reviewer A (round 1): resolved — Clock limitation stated (same as B2).
Reviewer B (round 1): resolved — Same as B2.
Reviewer C (round 1): resolved — Same as B2.

### Issue B5 (reviewer B, severity minor)
Location: PR.md, addBits bullet
Problem: 'saturating at the caps, which are never reached before the horizon' is asserted without a declaration; mark it as part of the deferred correspondence.
Author (round 1): [concede] Conceded. The addBits bullet now says the counters saturate at the caps and that 'the caps are never reached before the horizon' is NOT proved here; it is part of the deferred correspondence.
Reviewer A (round 1): resolved — The author marks 'caps never reached before the horizon' as not proved and part of the deferred correspondence. No declaration relies on it.
Reviewer B (round 1): resolved — The 'caps never reached before the horizon' remark is now marked as not proved and deferred; no declaration relies on it.
Reviewer C (round 1): resolved — The author marks 'caps never reached before the horizon' as not proved and part of the deferred correspondence. It was only an informal remark; no declaration depends on it.

### Issue C1 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: The evidence (Lv = 0, lev ≡ 0 empties the merged pool) is still valid, but it now documents a stated limitation, not a defect: the title and the docstrings of the module, mergedLv and kMachine state the parameter condition lev a < Lv for all epochs a < NE. No proved statement (memory bound, state law, expected loss) claims anything about the case lev a ≥ Lv.
Location: KMachine.lean / Pool.P0072.mergedLv (and kMachine, endEpoch)
Problem: P0052's mergeUpTo … a (lev a) merges level lev a into level lev a + 1 and empties level lev a. mergedLv keeps only levels 0..Lv, so whenever lev a ≥ Lv the copies that the top merge sends to level Lv+1 are silently discarded. In the smallest case Lv = 0, lev ≡ 0, the merged pool is empty after every epoch end. The machine runs P0052's process only under the unstated condition lev a < Lv (for all epochs a that occur, e.g. lev a ≤ ⌊log₂ NE⌋ with Lv > that). The statements proved here (memory bound, state law) remain true, but the docstring's 'runs P0052's sub-pool process' and the planned correspondence (next part of C7) need this hypothesis. It should be stated, ideally in kMachine's parameters or the description.
Evidence Evidence/TopLevelDropped.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- With `Lv = 0` and `lev ≡ 0`, the merged level `0` is always empty: P0052's `mergeOne` moves level `0` into
level `1`, which `mergedLv` (levels `0..Lv` only) discards. So every pool copy is evicted at every epoch end. -/
theorem Ev.mergedLv_top_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a 0 = ∅ := by
  simp [mergedLv, Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, capM]

```
Author (round 1): [concede] Conceded. The reviewers' evidence is right: with lev a ≥ Lv the copies P0052's top merge sends to level Lv+1 are discarded (Lv = 0, lev ≡ 0 empties the pool every epoch). Revision: (1) the title now says 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'; (2) PR.md Limitations states the exact constraint lev a < Lv for all epochs a < NE (e.g. Lv > log₂ NE for the 2-adic schedule), says the drop is not a cap and happens on good runs too, and says this will be a hypothesis of the correspondence part; (3) the module docstring and the docstrings of mergedLv and kMachine say the same. The Lean definitions are unchanged; no proved statement changes.
Reviewer A (round 1): resolved — Constraint lev a < Lv stated in the title and docstrings. The Lean is unchanged, and the memory and law statements never depended on it.
Reviewer B (round 1): resolved — Same fix as A1/B1.
Reviewer C (round 1): resolved — My issue: the constraint lev a < Lv is now stated in the title and the docstrings. The Lean is unchanged, which is fine since the proved statements (memory, law) never depended on it.

### Issue C2 (reviewer C, severity minor)
Location: KMachine.lean / Raw docstring and addBits
Problem: The docstring says D c g is 'the losses of c's arm since g's entry'. addBits accumulates only while both c and g are in the pool, so D c g is the loss since max(entry c, entry g). It equals the docstring's quantity only when g entered no earlier than c, which is the only case Cdat uses. Wording only.
Author (round 1): [concede] Conceded (wording). The Raw docstring, the module docstring and PR.md now say that D c g is the loss of c's arm while both c and g are in the pool, i.e. since the later of their entries, and that Cdat uses only g entering no earlier than c.
Reviewer A (round 1): resolved — The Raw docstring (line 64) and the module docstring (line 17) now say D c g is the loss since the later of the two entries, and that Cdat uses only g entering no earlier than c. Matches addBits/endEpoch.
Reviewer B (round 1): resolved — Raw docstring (line 64) and module docstring (line 17) now say D c g is the loss since the later of the two entries, matching addBits/endEpoch.
Reviewer C (round 1): resolved — The Raw docstring (line 64) and the module docstring (line 17) now say that D c g is the loss since the later of the two entries, and that Cdat uses only g entering no earlier than c.

### Issue C3 (reviewer C, severity minor)
Location: KMachine.lean / kMachine, memBits_kMachine_le
Problem: The kernels read the round number t (epoch boundaries (t+1) % B and the epoch index t / B), so the machine is not homogeneous and the memory bound excludes the round counter. This is legitimate in P0015's QMachine model, and P0027/P0015's single-query wrappers add the clock via withClock. The description should say that the stated bit count excludes the clock (≈ log₂(T+1) more bits).
Author (round 1): [concede] Conceded. The kernels read t ((t+1) % B, t / B, lev (t/B)), so the machine is clocked. PR.md now has a Limitations bullet saying so: the bound counts the state only, and a homogeneous version (P0001 withClock, as in P0015/P0027's single-query wrappers) needs about log₂(T+1) = log₂(NE·B+1) more bits. The memory bullet and the docstrings of kMachine and memBits_kMachine_le say the same.
Reviewer A (round 1): resolved — Clock limitation stated in the title and docstrings (lines 33, 238, 347).
Reviewer B (round 1): resolved — Same fix as A3.
Reviewer C (round 1): resolved — The clock limitation is stated (lines 33, 238, 347) and in the title.

### Issue C4 (reviewer C, severity minor) — WITHDRAWN: by reviewer C: Same evidence as C1. The title no longer says the machine runs P0052's process; it says 'built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)', so the evidence contradicts no claim.
Location: PR.md title / Limitations; KMachine.lean mergedLv
Problem: Step-1 issue 1 stands in reduced form. 'Levels within range' should be spelled out as lev a < Lv for every epoch a: otherwise P0052's top merge writes level Lv+1, which mergedLv discards (Evidence/TopLevelDropped.lean: with Lv = 0, lev ≡ 0 the merged pool is always empty). The title's 'running P0052's sub-pool process' should be qualified, e.g. 'designed to run', since the correspondence is explicitly not proved.
Evidence Evidence/TopLevelDropped.lean: VALID: compiles, standard axioms only, mentions the PR's declarations
```lean
-- evidence: other Ev.mergedLv_top_empty
import Pool.P0072.KMachine

open Pool.P0072

/-- With `Lv = 0` and `lev ≡ 0`, the merged level `0` is always empty: P0052's `mergeOne` moves level `0` into
level `1`, which `mergedLv` (levels `0..Lv` only) discards. So every pool copy is evicted at every epoch end. -/
theorem Ev.mergedLv_top_empty {n NE B M : ℕ} [NeZero n] (θ : ℝ) (R K' : ℕ)
    (x : Raw n NE B 0) (filt : Fin (0 + 1) × Fin K' × Cp n NE → Bool) (a : ℕ) :
    mergedLv (M := M) θ R K' (fun _ => 0) x filt a 0 = ∅ := by
  simp [mergedLv, Pool.P0052.mergeUpTo, Pool.P0052.mergeOne, capM]

```
Author (round 1): [concede] Conceded. The reviewers' evidence is right: with lev a ≥ Lv the copies P0052's top merge sends to level Lv+1 are discarded (Lv = 0, lev ≡ 0 empties the pool every epoch). Revision: (1) the title now says 'a clocked QMachine built from P0052's merge operations (correspondence with P0052's pools not proved; needs lev a < Lv)'; (2) PR.md Limitations states the exact constraint lev a < Lv for all epochs a < NE (e.g. Lv > log₂ NE for the 2-adic schedule), says the drop is not a cap and happens on good runs too, and says this will be a hypothesis of the correspondence part; (3) the module docstring and the docstrings of mergedLv and kMachine say the same. The Lean definitions are unchanged; no proved statement changes.
Reviewer A (round 1): resolved — Title qualified and condition spelled out.
Reviewer B (round 1): resolved — Same fix as A4/B3.
Reviewer C (round 1): resolved — The title is qualified ('built from P0052's merge operations', 'not proved', 'needs lev a < Lv').

### Issue C5 (reviewer C, severity minor)
Location: PR.md memory bullet
Problem: The machine is not homogeneous (its kernels read t), so the stated bit bound excludes the round counter. Say so (the clock costs log₂(T+1) more bits via withClock in the single-query wrapper).
Author (round 1): [concede] Conceded. The kernels read t ((t+1) % B, t / B, lev (t/B)), so the machine is clocked. PR.md now has a Limitations bullet saying so: the bound counts the state only, and a homogeneous version (P0001 withClock, as in P0015/P0027's single-query wrappers) needs about log₂(T+1) = log₂(NE·B+1) more bits. The memory bullet and the docstrings of kMachine and memBits_kMachine_le say the same.
Reviewer A (round 1): resolved — The memory-bound docstring says it counts the state only and gives the clock cost.
Reviewer B (round 1): resolved — Same fix as A3.
Reviewer C (round 1): resolved — The memory-bound docstring says it counts the state only and that the clock costs extra bits.


## Panel 1 (first): final votes
- Reviewer A: accept — The proved statements (memory bound via an injective encoding, state law as a push-forward of an explicit product coin law, expected-loss formula) are correct and say exactly what the description claims. All issues were wording or limitations. The revision states them: the title and docstrings now say the machine is clocked, is built from P0052's merge operations with the correspondence not proved, and needs lev a < Lv. No defect remains in any proved statement.
- Reviewer B: accept — All statements are correct and the description now matches them: the top-level drop for lev a ≥ Lv is documented as a parameter constraint (lev a < Lv) in the title and docstrings, the correspondence with P0052's pools is explicitly not claimed, and the clocked-memory limitation is stated. The evidence shows documented behaviour of the definitions, not a defect in any proved statement.
- Reviewer C: accept — The definitions and the proved statements (Good invariants, injective encoding, memory bound for the clocked state, act_bind_next, push-forward law, expected-loss identity) are faithful. Every issue was about wording or an undocumented parameter range. The revision states lev a < Lv, that the machine is clocked and pays withClock's cost, that the correspondence with P0052's pools is not proved, and the D c g semantics, in the title and docstrings.
Panel decision: accepted

## Decision: merged — all reviewers voted accept; no valid evidence of a defect stands