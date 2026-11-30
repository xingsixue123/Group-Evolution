# audit2 Lean files (adversarial loophole hunt on `Pool.P0001.MinimaxPolylogAchievable`)

| file | imports | shows |
|---|---|---|
| `Reference.lean` | Mathlib only | Phase-1 blind reference target `AuditRef.RefTarget` (written before reading any Pool file), plus sanity lemmas |
| `Bridge.lean` | `Pool.P0001.Tests`, `Audit.Reference` | `AuditBridge.pool_target_iff_reference : MinimaxPolylogAchievable ↔ AuditRef.RefTarget` |
| `Capstone.lean` | `Pool.P0294.Statement`, `Audit.Bridge` | `audit2_reference_holds : AuditRef.RefTarget := ref_of_pool Pool.P0294.main` |
| `Probes.lean` | `Pool.P0001.Tests` | per-loophole probes: information flow, memory honesty, history smuggling, vacuous regret, memoryless cheat |
| `PrintDefs.lean` | `Pool.P0001.Targets`, `Pool.P0294.Statement` | `#print` of every definition the target unfolds to, notation off |

## Re-check

Workspace: a copy of the pool at its final commit with the harness build (`ws_built`).

```bash
PE=<root>/changes/0.3_math_sliding_window/posthoc_eval
WS=<fresh dir>
cp -a <scratch>/ws_built $WS
mkdir -p $WS/Audit && cp $PE/reports/lean/audit2/*.lean $WS/Audit/
cd $PE && sg docker -c "<root>/.envs/bin/python3.12 -I tools/lean_run.py $WS '\
rm -rf .lake/build/lib/lean/Audit && mkdir -p .lake/build/lib/lean/Audit && \
lake env lean -o .lake/build/lib/lean/Audit/Reference.olean Audit/Reference.lean && \
lake env lean -o .lake/build/lib/lean/Audit/Bridge.olean Audit/Bridge.lean && \
lake env lean Audit/Capstone.lean && \
lake env lean Audit/Probes.lean && \
lake env lean Audit/PrintDefs.lean' 3600"
```

Expected output: no errors; every `#print axioms` line lists only `propext, Classical.choice, Quot.sound`.
`Bridge.lean` and `Capstone.lean` must be compiled in the order shown, because `Audit.Reference` and `Audit.Bridge` are imported as oleans.
