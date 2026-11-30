# Lean files of the `algorithm` auditor

| file | what it shows |
|---|---|
| `Explicit.lean` | `Audit.explicit_numeric`: one homogeneous family with memory `≤ 3·10^47·log(nT)^31` bits and regret `≤ 2·10^95·√(nT)·log(nT)^60` for all `1 ≤ n ≤ T`. It is P0001's `MinimaxPolylogAchievable` with explicit `C, k, C', k'`. `Audit.explicit_raw` gives the exact witness: memory `2·max(cS,1)·2^30·log^31`, regret `12·max(cS,1)²·4^30·√(nT)·log^60`. Here `cS = max (CF (10^17·5^30)) 0 + 6`, and `cS_eq` gives its closed form, `cS ≤ 10^38`. `Audit.step30` is P0173's `StepAtIn CoinCls cS 30`, obtained from `P0294.goodBound` → `P0292.famHyp_of_good` → `P0278.stepAtIn_of_famHyp`. The proof of `explicit_raw` is P0173's `minimax_of_StepAtIn`, copied with the existentials made explicit. |
| `Vacuous.lean` | `Audit.bound_ge_T`: for `2 ≤ n ≤ T ≤ 4·10^190`, the bound `2·10^95·√(nT)·log(nT)^60` is at least `T`. Every machine has regret `≤ T`, so the bound carries no information in this range. Pure Mathlib. |

## Re-check

Make a workspace from the built pool snapshot and copy the files into it:

    SP=<scratch>
    PE=<root>/changes/0.3_math_sliding_window/posthoc_eval
    cp -a $SP/ws_built /path/to/ws && mkdir -p /path/to/ws/Audit
    cp $PE/reports/lean/algorithm/Explicit.lean $PE/reports/lean/algorithm/Vacuous.lean /path/to/ws/Audit/

Then compile both files. Each one ends with `#print axioms`, which should print only `propext`, `Classical.choice` and `Quot.sound`:

    sg docker -c "<root>/.envs/bin/python3.12 -I $PE/tools/lean_run.py /path/to/ws 'lake env lean Audit/Explicit.lean; lake env lean Audit/Vacuous.lean' 1800"

For the trusted checker, build an olean for the module and replay it:

    sg docker -c "<root>/.envs/bin/python3.12 -I $PE/tools/lean_run.py /path/to/ws 'mkdir -p .lake/build/lib/lean/Audit && lake env lean -o .lake/build/lib/lean/Audit/Explicit.olean Audit/Explicit.lean && lake env lean --run /check/TrustedCheck.lean --replay Audit.Explicit && lake env lean --run /check/TrustedCheck.lean --decls Audit.Explicit -- Audit.explicit_numeric Audit.explicit_raw Audit.step30' 1800"

Observed on 2026-11-05:
- `{"replay":"Audit.Explicit","ok":true,"constants":11}`.
- The axioms of all three declarations are `propext`, `Quot.sound` and `Classical.choice`.
- The `explicit_numeric` statement is printed without notation, as above.

`Explicit.lean` prints two deprecation warnings (`dif_pos`, `dif_neg`). It has no errors.
