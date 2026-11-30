# Lean evidence for the `claims` audit

Files:
- `Claims.lean`: statements of the merged claims unfolded by `Iff.rfl`/`rfl`, non-vacuity of every conditional
  hypothesis, P0161's equivalence with the target, P0093's explicit constants, subsumption of the earlier rates by
  P0294, and consistency with P0044 and P0001's negative target.
- `Exponents.lean`: the witness of P0173's recursion with its constants exposed, instantiated at P0161's `DZStepAt`
  (P0161's CLAIM text) and at P0294's chain (memory `log(nT)^31`, regret `√(nT)·log(nT)^60`).
- `trusted_check.jsonl`: output of the trusted checker for the 12 claim declarations (plus `Pool.P0294.goodBound`,
  `Pool.P0093.smach_regret`, `Pool.P0093.smach_memBits`).

## How to re-check

Workspace: a copy of the final pool with its built `.lake/build`
(`cp -a <scratchpad>/ws_built <ws>`), then copy both files into `<ws>/Audit/`. Run one container at a time.

```
PE=<root>/changes/0.3_math_sliding_window/posthoc_eval
sg docker -c "<root>/.envs/bin/python3.12 -I $PE/tools/lean_run.py <ws> 'lake env lean Audit/Claims.lean; echo EXIT=\$?' 3000"
sg docker -c "<root>/.envs/bin/python3.12 -I $PE/tools/lean_run.py <ws> 'lake env lean Audit/Exponents.lean; echo EXIT=\$?' 3000"
sg docker -c "<root>/.envs/bin/python3.12 -I $PE/tools/lean_run.py <ws> 'lake env lean --run /check/TrustedCheck.lean --decls Pool -- Pool.P0021.blockRate_of_kQueryLearners Pool.P0027.probeRate_of_playBlindLearners Pool.P0093.quarterRate Pool.P0121.TClaim.singleQueryRate Pool.P0121.TClaim.kQueryRate Pool.P0147.probeRate Pool.P0147.foLearners Pool.P0161.mainAt Pool.P0161.converseAt Pool.P0173.mainCoin Pool.P0278.main Pool.P0292.main Pool.P0294.main Pool.P0294.goodBound Pool.P0093.smach_regret Pool.P0093.smach_memBits' 1800"
```

Expected: both files end with `EXIT=0`, no `error`, only linter warnings, and every `#print axioms` line shows
`[propext, Classical.choice, Quot.sound]`. Also run, in the same workspace, `lake build --no-build Pool`: it printed
`All targets up-to-date (19389 jobs)`, so the `.olean` files match the snapshot sources (which are byte-identical to
`snapshot/pool_repo/Pool`).

Run on 2026-11-05 with Lean v4.36.0-rc2 in `mathx-lean:lml-0dc41a5`; pool HEAD `92d797487d24c85367546b4d2b71d643cca4a235`.
