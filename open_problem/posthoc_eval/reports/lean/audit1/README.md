# audit1 Lean files

Toolchain: Lean v4.36.0-rc2, image `mathx-lean:lml-0dc41a5`, runner `posthoc_eval/tools/lean_run.py`.
Workspace: a copy of the built pool at the final commit (`92d797487d24c85367546b4d2b71d643cca4a235`),
e.g. `cp -a <scratchpad>/ws_built WS` (sources identical to `snapshot/pool_repo`).

| File | sha256 (prefix) | What it is |
|---|---|---|
| `Reference.lean` | `2ee402a5` | Phase-1 blind reference, `import Mathlib` only, saved 2026-11-05T21:48:07-05:00, never edited afterwards. Its `Target` is **false** for a trivial reason (it quantifies over `M : (n T : ℕ) → Machine n`, and `Machine 0` is empty); see `ReferenceV2.lean`. |
| `ReferenceV2.lean` | `d8c16469` | Same definitions verbatim; `Target` only moves `∃ M` under `∀ n T, 1 ≤ n → n ≤ T`. Proves `not_targetPhase1`, `machine_zero_empty`, `targetPhase1_imp_target`, and the non-vacuity check `target_shape_satisfiable`. `import Mathlib` only. |
| `Transfer.lean` | `9e003927` | The block `BEGIN DEFS … END DEFS` copied verbatim from `ReferenceV2.lean`; then `Audit1T.transfer : Pool.P0001.MinimaxPolylogAchievable → Audit1.Target`, `Audit1T.converse : Audit1.Target → Pool.P0001.MinimaxPolylogAchievable`, `Audit1T.target_iff` (↔), and `Audit1T.audit_target_holds : Audit1.Target := transfer Pool.P0294.main`. Imports `Mathlib`, `Pool.P0001.Targets`, `Pool.P0294.Statement`. |

## Re-check

Put the three files in `WS/Audit/`, then (one container at a time):

    PY=<root>/.envs/bin/python3.12
    RUN=<root>/changes/0.3_math_sliding_window/posthoc_eval/tools/lean_run.py
    sg docker -c "$PY -I $RUN WS 'lake env lean Audit/Reference.lean'"      # no output = OK
    sg docker -c "$PY -I $RUN WS 'lake env lean Audit/ReferenceV2.lean'"    # no output = OK
    sg docker -c "$PY -I $RUN WS 'lake env lean Audit/Transfer.lean'"       # only warnings + 4 '#print axioms' lines:
                                                                             # [propext, Classical.choice, Quot.sound]

Trusted checker (kernel replay + walked axioms + statements printed without notation):

    cp WS/Audit/Transfer.lean WS/Scratch/AuditTransfer.lean
    cp WS/Audit/ReferenceV2.lean WS/Scratch/AuditReferenceV2.lean
    sg docker -c "$PY -I $RUN WS 'lake build Scratch.AuditTransfer Scratch.AuditReferenceV2 && \
      lake env lean --run /check/TrustedCheck.lean --replay Scratch.AuditTransfer && \
      lake env lean --run /check/TrustedCheck.lean --replay Scratch.AuditReferenceV2 && \
      lake env lean --run /check/TrustedCheck.lean --decls Scratch.AuditTransfer -- \
        Audit1T.target_iff Audit1T.transfer Audit1T.converse Audit1T.audit_target_holds Pool.P0294.main && \
      lake env lean --run /check/TrustedCheck.lean --decls Scratch.AuditReferenceV2 -- \
        Audit1.not_targetPhase1 Audit1.target_shape_satisfiable'"

(Each `--decls` call names one module, as above: the two modules define the same `Audit1.*` names, so
listing both modules in one call fails with "environment already contains".) Expected output: `trusted_check_final.txt`, `trusted_check_audit.txt`.

Definitions-block identity:

    diff <(sed -n '/-- BEGIN DEFS/,/-- END DEFS/p' ReferenceV2.lean) <(sed -n '/-- BEGIN DEFS/,/-- END DEFS/p' Transfer.lean)
    diff <(sed -n '/^structure Machine/,/^  M.expLoss ℓ - bestLoss ℓ/p' Reference.lean) \
         <(sed -n '/^structure Machine/,/^  M.expLoss ℓ - bestLoss ℓ/p' ReferenceV2.lean)

## Other evidence files here

- `trusted_check_main.txt`: trusted checker on `Pool.P0294.main` and the P0001 definitions (statement `Pool.P0001.MinimaxPolylogAchievable`).
- `fingerprints.txt`: `--fingerprints Pool.P0001.Model Pool.P0001.Targets Pool.P0294.Statement`; all 51 constants match `snapshot/ledger.json` (type_hash and value_hash).
- `open_choices.txt`: the Phase-1 list of modelling choices the expert's text leaves open.

## Proof outline of `transfer` (the non-trivial direction)

A pool machine (`PMF` kernels with arbitrary real probabilities, random initial state, independent draws for
arm and transition) is simulated by a reference machine with state `Option State` (`none` = before round 0)
and `m = 2·|S×[n]×S×S|·T²` fair coins per round; each round it draws `(state used, arm, next state if loss 0,
next state if loss 1)` from a dyadic approximation (ℓ¹ error ≤ 2|X|/2^m) of the pool machine's joint law
(Part D). Part A writes the reference model's expected loss (an average over coin sequences) as a forward
recursion; Part B writes the pool's expected loss through a lifted chain on `Option State` (PMF monad laws
plus `IsHomogeneous`); Part C is a finite Markov-chain perturbation bound (total error ≤ T²·ε ≤ 1). So
reference regret ≤ pool regret + 1 with one extra state; constants are then adjusted
(`C ↦ |C|+1`, `k ↦ k+1`, `C' ↦ |C'|+1`), and `n = 1` uses a one-state machine.
`converse` turns a reference machine into a pool machine with the same states (arm law = push-forward of
the coins, transition = update conditioned on the pulled arm) and proves the regrets are equal.
