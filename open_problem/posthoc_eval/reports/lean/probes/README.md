# probes auditor: Lean files

Definition probes and consistency checks on P0001's formal target and on `Pool.P0294.main`.
Lean v4.36.0-rc2, image `mathx-lean:lml-0dc41a5`, pool at `POOL_HEAD` 92d797487d24c85367546b4d2b71d643cca4a235.

## How to re-check

```
PE=<root>/changes/0.3_math_sliding_window/posthoc_eval
WS=<a fresh copy of the built workspace, e.g. cp -a <scratchpad>/ws_built WS>
mkdir -p $WS/Audit && cp $PE/reports/lean/probes/Audit/*.lean $WS/Audit/
sg docker -c "<root>/.envs/bin/python3.12 -I $PE/tools/lean_run.py $WS 'for f in Feedback NonVacuity Degenerate Explicit; do echo \"=== Audit/\$f.lean\"; lake env lean Audit/\$f.lean; echo \"rc=\$?\"; done' 3000"
```

Each file ends with `#print axioms` lines; every listed theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. Expected output: `logs/final_run.out` (rc=0 for all four files; warnings only, no errors).

Trusted-checker outputs used in the report:
- `logs/trusted1.out`: `lake env lean --run /check/TrustedCheck.lean --decls Pool -- Pool.P0294.main ... Pool.P0292.CF`
  (statements of `main`, P0018's EXP3 bounds, P0044, P0106, P0292.famHyp, P0278.stepAtIn, P0294.goodBound,
  P0173.exists_machineIn).
- `logs/final_run.out` (tail): the same for P0016's `regret_tuned`, `memBits_tuned`, `machine_isHomogeneous`.
- `logs/fingerprints.out`: `--fingerprints` of the probed modules (P0001.Model/Targets, P0018.Exp3, P0044.Minimax,
  P0106.MemThreshold, P0161.Defs/Recursion, P0173.StepClass, P0278.Family/Statement, P0292.Assembly/Statement,
  P0294.Statement/Probing) and `--replay` of P0001.Model, P0001.Targets, P0018.Exp3. All 222 fingerprints equal
  the harness ledger (`snapshot/ledger.json`); the three replays are ok.
- `logs/consts.py`: plain Python (no Lean) for the numeric thresholds quoted in the report.

## Files

| file | imports | what it shows |
|---|---|---|
| `Audit/Feedback.lean` | `Pool.P0001.Targets` | Task 3. `stateDist_succ_eq` (rfl: the kernel reads only `ℓ t a` for the pulled `a`); `stateDist_future_eq` (Markov: past reaches future only through the state law); `stateDist_eq_of_agreeOnPulled`, `armDist_...`, `expLoss_...`, `sum_expLoss_...` (tables agreeing on every pullable arm along reachable states give identical state law, arm law and expected loss); `onlyArm0_blind`; `no_real_state`, `no_nat_state` (state type is finite). |
| `Audit/NonVacuity.lean` | `Pool.P0001.Tests`, `Pool.P0106.MemThreshold`, `Pool.P0018.Exp3`, `Pool.P0161.Defs` | Tasks 1-2. `regretBound_fails_of_zero_bits` (any family with one state on 2 arms violates `RegretBound F (C'√(nT)log(nT)^k')` for every `C', k'`), `trivFamily_fails`, `unifFamily_fails`; `histMachine` (records whole history), `histMachine_memBits_ge` (≥ T bits), `histFamily_not_memoryBound`; `exp3Family_not_memoryBound` (P0018 EXP3 violates `MemoryBound` for every `C, k`); positive control `exp3_control`, `exp3_achieves_on_polylog` (EXP3 meets the target on `n ≤ log(nT)^j`, `T ≥ 3`, with 6·log^(j+1) bits and regret 7√(nT)log(nT)); `minimaxPolylogOn_true_iff`. |
| `Audit/Degenerate.lean` | `Pool.P0001.Targets`, `Pool.P0161.Defs` | Task 4. `machine_zero_isEmpty`; `regret_one_arm`; `regret_horizon_zero`; `memoryBound_one_one` (k ≥ 1 forces one state at n = T = 1); `triv_card_one`; `regretBound_one_one`. |
| `Audit/Explicit.lean` | `Pool.P0294.Statement`, `Pool.P0044.Minimax`, `Pool.P0106.MemThreshold` | Tasks 4-6. `main_explicit` (re-runs P0173's `minimax_of_StepAtIn` at `P0278.stepAtIn (P0292.famHyp P0294.goodBound)`: memory `2·c₁·2^30·log(nT)^31`, regret `12·c₁²·4^30·√(nT)·log(nT)^60`); `c₁_eq` (c₁ = 93318607807445526361465454101562500012); `Creg_ge`, `Creg_le` (10^95 ≤ C' ≤ 1.3·10^95); `regret_target_vacuous` (bound ≥ T for T ≤ 10^190); `regret_target_nontrivial` (bound < T/2 at n = 2, T = 10^700); `cross_P0044`, `cross_P0106`, `cross_main`, `explicit_consistent`, `no_polylogPenalty`; `main_family_one_one`, `main_family_needs_states`. |
