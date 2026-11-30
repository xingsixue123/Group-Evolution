# reverify: evidence and re-checking commands

Auditor `reverify`, 2026-11-05. This is an independent machine re-verification of the whole pool, outside the harness. The report is
`../../reverify.json`.

Layout:
- `Scratch/`: the auditor's Lean files;
- `scripts/`: Python and shell helpers;
- `outputs/`: everything the commands printed.

## Setup

Every Lean command runs in the posthoc image through the runner. The runner is offline and has a read-only root. It mounts the workspace at `/workspace` and the trusted checker at `/check`.

```sh
PE=<root>/changes/0.3_math_sliding_window/posthoc_eval
D=$PE/reports/lean/reverify
PY="<root>/.envs/bin/python3.12 -I"
RUN="$PY $PE/tools/lean_run.py"
WS=/some/new/dir/ws    # any new directory
```

### 0. Fresh workspace from the frozen snapshot

```sh
(cd $PE/snapshot/pool_repo && sha256sum -c --quiet ../pool_repo.sha256)   # snapshot integrity, rc 0
cp -a $PE/snapshot/pool_repo $WS && chmod -R u+w $WS
mkdir -p $WS/audit_rv $WS/Scratch
cp $D/scripts/replay_all.sh $D/scripts/image_packages.sh $D/outputs/all_modules.txt $D/outputs/claim_decls.txt $WS/audit_rv/
```

## 1. Clean build with a full log

The workspace starts with no `.lake`. The image entry point only links `.lake/packages`.

```sh
LEAN_RUN_CPUS=12 LEAN_RUN_MEM=40g sg docker -c "$RUN $WS 'lake build Pool > /workspace/build_full.log 2>&1; echo BUILD_EXIT=\$? >> /workspace/build_full.log' 5400"
grep -cE '^[^ ]+ \[[0-9]+/[0-9]+\] Built Pool(\.| |$)' $WS/build_full.log    # 495
grep -nE '(^|\s)error[: ]' $WS/build_full.log                                 # nothing
grep -niE 'sorry|declaration uses' $WS/build_full.log                        # nothing
tail -2 $WS/build_full.log                                                    # Build completed successfully / BUILD_EXIT=0
```

Recorded outputs: `outputs/build_full.log`, `outputs/build_times.txt` (02:50:05Z to 02:55:14Z) and `outputs/image_info.txt`.

The `.olean` files of this build, the coordinator's clean build and the harness's own build are byte-identical. See `outputs/olean_{mine,coord,harness}.sha256`.

## 2. Kernel replay of every module

The module list comes from `scripts/modules.py`. It is the closure of `Pool.lean`: `Pool` plus 494 modules, which are exactly the files under `Pool/`.

```sh
$PY $D/scripts/modules.py $PE/snapshot/pool_repo /tmp/modules.json          # = outputs/modules.json
LEAN_RUN_CPUS=10 LEAN_RUN_MEM=48g sg docker -c "$RUN $WS 'bash audit_rv/replay_all.sh audit_rv/all_modules.txt audit_rv/replay 8' 3600"
$PY $D/scripts/summarize_replay.py $D/outputs/all_modules.txt $WS/audit_rv/replay /tmp/replay_summary.json
# expected: modules 495  ok 495  failed 0  constants replayed 13905
```

Recorded outputs: `outputs/replay_raw.txt` (each module's own output) and `outputs/replay_summary.json`.

## 3. Axioms of the claims

```sh
sg docker -c "$RUN $WS 'lake env lean --run /check/TrustedCheck.lean --decls Pool -- \$(cat audit_rv/claim_decls.txt)'"
```

Recorded output: `outputs/claims_decls.jsonl`. All 12 claimed declarations are present, and each has axioms propext, Quot.sound and Classical.choice.

## 4. Statement integrity

```sh
cp $D/Scratch/*.lean $WS/Scratch/
sg docker -c "$RUN $WS 'lake env lean Scratch/AuditUnfold.lean'"
sg docker -c "$RUN $WS 'lake build Scratch.AuditBridge && lake env lean --run /check/TrustedCheck.lean --decls Scratch.AuditBridge -- AuditRV.achievable AuditRV.of_pool AuditRV.Achievable AuditRV.expRegret AuditRV.stLaw Pool.P0294.main && lake env lean --run /check/TrustedCheck.lean --replay Scratch.AuditBridge'"
sg docker -c "$RUN $WS 'lake env lean --run /check/TrustedCheck.lean --fingerprints \$(cat audit_rv/all_modules.txt)'" > /tmp/fp.jsonl
$PY $D/scripts/compare_fp.py $PE/snapshot/ledger.json /tmp/fp.jsonl /tmp/fingerprint_compare.json
```

`AuditUnfold.lean` compiles with exit code 0. It prints the following, recorded in `outputs/unfold.out`:
- the type of `main`;
- `pp.all` prints of the P0001 definitions;
- the statement closure, with each constant's module of origin;
- the delta-unfolded statement;
- a scan of every Pool constant;
- the union of the axioms of the whole pool.

The other outputs:
- `AuditRestate.lean` and `AuditBridge.lean` compile; see `outputs/bridge_decls.jsonl` and `outputs/bridge_build.log`.
- `outputs/fingerprints.jsonl` and `outputs/fingerprint_compare.json` hold the fingerprint comparison.

Git checks:
- P0001 is unchanged since its merge;
- every commit only adds files in its own directory;
- the toolchain files are unchanged since the first commit.

```sh
git clone -q $PE/snapshot/pool_history.bundle /tmp/hist
bash $D/scripts/git_checks.sh /tmp/hist $PE/snapshot/pool_repo                # = outputs/git_checks.txt
```

## 5. Trust escapes in the sources

```sh
$PY $D/scripts/scan.py $PE/snapshot/pool_repo /tmp/scan.json                  # = outputs/scan_summary.txt, outputs/scan.json
$PY $D/scripts/nonascii_code.py $PE/snapshot/pool_repo                        # = outputs/nonascii_code.txt
```

## 6. Toolchain

```sh
sg docker -c "$RUN $WS 'bash audit_rv/image_packages.sh'"                     # = outputs/image_packages.txt
git ls-remote https://github.com/leanprover/lean4 refs/tags/v4.36.0-rc2       # b35cb10cf2ce...
git ls-remote https://github.com/leanprover-community/mathlib4 refs/tags/v4.36.0-rc2   # 9d581dfff2e4...
```

## Positive controls for the checker

`Scratch/AuditForge.lean` is never imported by the pool. It adds `AuditRV.forgedFalse : False` without kernel checking and declares `AuditRV.usesSorry`.

```sh
sg docker -c "$RUN $WS 'lake build Scratch.AuditForge; lake env lean --run /check/TrustedCheck.lean --replay Scratch.AuditForge; lake env lean --run /check/TrustedCheck.lean --decls Scratch.AuditForge -- AuditRV.forgedFalse AuditRV.usesSorry'"
```

Recorded output: `outputs/forge_control.out`. The build succeeds. Replay answers `ok: false`, with a kernel type mismatch on `forgedFalse`. The axiom walk reports `[]` for `forgedFalse` and `[sorryAx]` for `usesSorry`.
