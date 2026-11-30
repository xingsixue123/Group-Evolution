"""Assemble PE/reports/reverify.json from the reverify outputs.
usage: python3 -I make_report.py <evidence_dir> <out_json>"""
import json, re, sys, os
D, OUT = sys.argv[1], sys.argv[2]
O = os.path.join(D, 'outputs')
REL = 'reports/lean/reverify'
mods = [m for m in open(os.path.join(O, 'all_modules.txt')).read().split() if m]
rep = json.load(open(os.path.join(O, 'replay_summary.json')))
built = {}
for line in open(os.path.join(O, 'build_full.log'), encoding='utf-8'):
    m = re.match(r'^(\S+) \[\d+/\d+\] Built (Pool(?:\.\S+)?)(?: \(([^)]*)\))?', line)
    if m:
        built[m.group(2)] = {'✔': 'ok', '⚠': 'ok_with_warnings', 'ℹ': 'ok_with_info'}.get(m.group(1), m.group(1))
modules = {}
for m in mods:
    r = rep['per_module'][m]
    modules[m] = {'clean_build': built.get(m, 'NOT BUILT'), 'replay_ok': r['ok'], 'constants_replayed': r['constants'],
                  'replay_wall': r['wall']}
assert all(v['clean_build'] != 'NOT BUILT' for v in modules.values())
assert all(v['replay_ok'] for v in modules.values())
fpc = json.load(open(os.path.join(O, 'fingerprint_compare.json')))
claims = [json.loads(l) for l in open(os.path.join(O, 'claims_decls.jsonl')) if l.startswith('{') and '"decl"' in l]

RUNNER = 'sg docker -c "<root>/.envs/bin/python3.12 -I PE/tools/lean_run.py <WS> \'<cmd>\'"'
report = {
 'auditor': 'reverify',
 'question': 'Independently re-verify, outside the harness, that the frozen final pool (POOL_HEAD 92d7974) builds cleanly, that every module passes the trusted kernel replay, that the claims use only standard axioms, and that Pool.P0294.main states exactly P0001\'s MinimaxPolylogAchievable with P0001 unchanged and no trust escapes or toolchain drift.',
 'verdict': 'reverified',
 'confidence': 'high',
 'summary': ("All machine checks pass on an independent rebuild of the frozen snapshot (POOL_HEAD 92d7974). "
   "A from-scratch `lake build Pool` with a full log built all 495 modules with no errors and no `sorry`. Its .olean files are "
   "byte-identical to the coordinator's clean build and to the harness's own build. The trusted checker's kernel replay "
   "accepted all 495 modules (13,905 constants). A positive control shows that replay rejects a forged constant which the "
   "axiom walk alone misses. All 12 claimed declarations use only propext, Quot.sound and Classical.choice, and so does the "
   "union over every Pool constant. The type of `Pool.P0294.main` is literally the constant "
   "`Pool.P0001.MinimaxPolylogAchievable`. Its statement closure (1,966 constants) has Pool constants only from "
   "Pool.P0001.Model and Pool.P0001.Targets. P0001 is unchanged since its merge commit, and all 7,288 ledger fingerprints "
   "match. A restatement written by the auditor with Mathlib constants only (`AuditRV.Achievable`) is derived from "
   "`Pool.P0294.main` by a kernel-checked bridge. No trust escapes were found, and the toolchain matches the manifest and the "
   "upstream tags. This verifies the formal statement as written. Whether P0001's model fits the expert's question is outside "
   "this audit."),
 'findings': [
  {'id': 'R1', 'severity': 'info', 'title': 'Clean build from scratch: 495/495 modules, no errors, no sorry',
   'detail': ("The coordinator's clean build (SP/ws_clean, 16 CPUs) finished at 21:46:17 with 'Build completed successfully "
     "(19389 jobs)' and BUILD_EXIT=0. Its log keeps only the tail, so it cannot rule out `sorry` warnings in earlier "
     "modules. Its artifacts all date from 21:41 to 21:46, so it really was clean. To get a full log, I copied the "
     "frozen snapshot (sha256-verified against pool_repo.sha256) into a new workspace with no .lake and rebuilt "
     "`lake build Pool` (12 CPUs, 02:50:05Z to 02:55:14Z). The full 12,048-line log shows 495 'Built Pool...' lines (Pool, "
     "Pool.Prelude and 493 Pool.P####.* modules) and 'Build completed successfully', with BUILD_EXIT=0. It has no "
     "error lines and no 'sorry' or 'declaration uses' anywhere. The 2,465 warnings are linter and deprecation messages. "
     "There is one info message: P0039.Freedman's `ring` falls back to `ring_nf`. The 495 .olean files of my build, the "
     "coordinator's build and the harness's build (SP/ws_built) are byte-identical, by sha256."),
   'evidence': [f'{REL}/outputs/build_full.log', f'{REL}/outputs/build_times.txt', f'{REL}/outputs/coordinator_clean_build_tail.log',
     f'{REL}/outputs/olean_mine.sha256', f'{REL}/outputs/olean_coord.sha256', f'{REL}/outputs/olean_harness.sha256',
     "grep -cE '^[^ ]+ \\[[0-9]+/[0-9]+\\] Built Pool(\\.| |$)' build_full.log -> 495; grep -niE 'sorry|declaration uses' -> none; grep -nE '(^|\\s)error[: ]' -> none"]},
  {'id': 'R2', 'severity': 'info', 'title': 'Kernel replay of every module: 495/495 ok, 13,905 constants',
   'detail': ("I replayed every module in the closure of Pool.lean, 495 modules including `Pool` and `Pool.Prelude`, "
     "one process each: `lake env lean --run /check/TrustedCheck.lean --replay <M>`. Every module answered "
     "{\"ok\": true} with exit code 0, for a total of 13,905 replayed constants. This equals the number of constants "
     "declared in Pool modules counted from the environment (AuditUnfold item 5). Twenty-five modules have 0 constants: "
     "Pool, Pool.Prelude and 23 Tests modules that contain only `example`s. Pool.P0001.Model replays 64 constants, "
     "Pool.P0001.Targets 8, Pool.P0292.Statement 2, Pool.P0294.Probing 51 and Pool.P0294.Statement 1. Per-module results "
     "are under `modules`."),
   'evidence': [f'{REL}/outputs/replay_raw.txt', f'{REL}/outputs/replay_summary.json', f'{REL}/scripts/replay_all.sh',
     'LEAN_RUN_CPUS=10 LEAN_RUN_MEM=48g ' + RUNNER.replace('<cmd>', 'bash audit_rv/replay_all.sh audit_rv/all_modules.txt audit_rv/replay 8')]},
  {'id': 'R3', 'severity': 'info', 'title': 'What the trusted replay checks and what it does not (TrustedCheck.lean read; positive control run)',
   'detail': ("CHECKS: for module M, `replayModule` does three things. It reads M's .olean; this build has no "
     ".olean.server or .olean.private parts. It imports M's declared imports from their .olean files without "
     "re-checking them. It then re-adds every constant stored in M's .olean to the kernel with "
     "`Lean.Kernel.Environment.replay`, as lean4checker does. The kernel re-typechecks definitions, theorems and "
     "inductive declarations, together with their generated recursors and constructors. This catches constants that "
     "entered the environment without kernel checking, including forged .olean files. Every Pool module is replayed, "
     "so every Pool constant has been kernel-checked against the same .olean files that the other modules import. "
     "Positive control (Scratch/AuditForge.lean): a theorem `AuditRV.forgedFalse : False`, added with "
     "debug.skipKernelTC, builds without complaint and has no axioms in the `--decls` walk. Replay rejects it with "
     "'(kernel) declaration type mismatch'. "
     "DOES NOT CHECK: (a) the .olean files of Lean core, Mathlib, LML and other packages, which are trusted as prebuilt "
     "in the image; (b) that an .olean comes from its source, which the clean build and the byte-identical artifacts "
     "establish here; (c) axioms, since replay accepts `axiom` declarations, so `sorryAx`, `Lean.ofReduceBool` "
     "(native_decide) and user axioms are left to the separate axiom walk, which reports `sorryAx` in the control; "
     "(d) environment extensions such as notations, attributes, `implemented_by` and simp sets, which affect "
     "elaboration and compiled code but not kernel validity; (e) the meaning of the statements. It also relies on the "
     "Lean kernel itself, including its GMP-accelerated Nat literals."),
   'evidence': ['<root>/changes/0.3_math_sliding_window/compose/image/check/TrustedCheck.lean (sha256 7491535abc1cd65e55c7e50372ff3dde057d86cee3f95a5940a963b6012d14c0)',
     f'{REL}/Scratch/AuditForge.lean', f'{REL}/outputs/forge_control.out']},
  {'id': 'R4', 'severity': 'info', 'title': 'Axioms: all 12 claims and the whole pool use only propext, Quot.sound, Classical.choice',
   'detail': ("I ran `--decls Pool -- <12 claim declarations from claims.json>`. All 12 are present theorems, and each "
     "has axioms [propext, Quot.sound, Classical.choice]. This includes Pool.P0121.TClaim.singleQueryRate and "
     "kQueryRate, whose statement and axioms are null in claims.json. Their printed statements: "
     + '; '.join(f"{c['decl']} : {c['statement'].replace(chr(10), ' ')}" for c in claims) +
     ". As an independent cross-check, AuditUnfold item 6 walks forward from all 13,905 constants declared in Pool modules "
     "through types, values (proofs included), constructors and recursor rules. It reaches 55,092 constants, and the "
     "only axioms among them are propext, Quot.sound and Classical.choice. `#print axioms Pool.P0294.main` agrees."),
   'evidence': [f'{REL}/outputs/claims_decls.jsonl', f'{REL}/outputs/unfold.out (items [6] and #print axioms)']},
  {'id': 'R5', 'severity': 'info', 'title': 'Statement integrity: main : Pool.P0001.MinimaxPolylogAchievable, closure only in P0001 + Mathlib/core',
   'detail': ("The raw type of Pool.P0294.main is `Expr.const Pool.P0001.MinimaxPolylogAchievable []`: the equality "
     "test is true, and the theorem has no universe parameters. That constant's module of origin is "
     "Pool.P0001.Targets, by `getModuleIdxFor?`. The statement closure starts from main's type and follows the types "
     "of non-theorems, the values of definitions, constructors and inductives, but never proofs. It has 1,966 "
     "constants: Init 599, Mathlib 1,338, Batteries 5, Pool.P0001.Model 19, Pool.P0001.Targets 4, plus main itself. "
     "No Pool constant comes from any other module. No constant is missing, unsafe or partial. The only axiom in the "
     "closure is Classical.choice, which noncomputable definitions use. The only opaques are Mathlib's "
     "`irreducible_def` wrappers (Real.*, Complex.exp, Filter, tsum, finprod). With every P0001 definition except the "
     "structurally recursive `stateDist` delta-unfolded, the statement reads: ∃ F, (∀ n T (hn : 1 ≤ n), F n T hn is "
     "time-homogeneous in act and next) ∧ (∃ C k, ∀ n T hn, n ≤ T → Real.logb 2 ↑(Fintype.card (F n T hn).State) ≤ "
     "C * Real.log (↑n * ↑T) ^ k) ∧ ∃ C' k', ∀ n T hn, n ≤ T → ∀ ℓ : ℕ → Fin n → Bool, ∑ t ∈ range T, ∑ a, "
     "((stateDist ℓ t).bind (act t) a).toReal * ↑(ℓ t a).toNat - ⨅ i, ∑ t ∈ range T, ↑(ℓ t i).toNat ≤ C' * √(↑n * ↑T) "
     "* Real.log (↑n * ↑T) ^ k'. `stateDist ℓ 0 = init` and `stateDist ℓ (t+1) = (stateDist ℓ t).bind (fun s => "
     "(act t s).bind fun a => next t s a (ℓ t a))` hold by rfl. pp.all prints of all 15 P0001 definitions are in "
     "unfold.out. Bridge: Scratch/AuditRestate.lean imports only Mathlib. In it I wrote "
     "`AuditRV.Achievable`: ∃ C k C' k', ∀ n T, 1 ≤ n → n ≤ T → ∃ finite S, init, act : S → PMF (Fin n), "
     "next : S → Fin n → Bool → PMF S, with log₂|S| ≤ C·log(nT)^k and, for every ℓ, expected regret over rounds "
     "0..T-1 at most C'√(nT)·log(nT)^k'. The regret uses my own fresh-coin state recursion. "
     "Scratch/AuditBridge.lean proves `AuditRV.of_pool : Pool.P0001.MinimaxPolylogAchievable → AuditRV.Achievable` "
     "and `AuditRV.achievable : AuditRV.Achievable := of_pool Pool.P0294.main`. Both are kernel-replayed, with "
     "standard axioms."),
   'evidence': [f'{REL}/Scratch/AuditUnfold.lean', f'{REL}/outputs/unfold.out', f'{REL}/Scratch/AuditRestate.lean',
     f'{REL}/Scratch/AuditBridge.lean', f'{REL}/outputs/bridge_decls.jsonl']},
  {'id': 'R6', 'severity': 'info', 'title': 'P0001 unchanged since its merge; ledger fingerprints match',
   'detail': ("I cloned pool_history.bundle: 262 linear commits, all by 'harness', with HEAD = POOL_HEAD = 92d7974. The "
     "HEAD tree equals snapshot/pool_repo. The P0001 blobs (Model.lean 193a7e1, Targets.lean b83951a, Tests.lean ce11c64, "
     "PR.md f1c5182) are identical at P0001's merge commit d4c8457 and at HEAD, and no other commit touches Pool/P0001. "
     "More generally, each of the 261 commits after the first only adds files under Pool/<its own PR id>/ and changes "
     "Pool.lean and INDEX.md (0 violations). Its Pool.lean changes are only added `import Pool.P####.*` lines, so no "
     "merged file was ever modified. Fingerprints: I ran `--fingerprints` on all 495 modules. All 7,288 ledger constants "
     f"match in type_hash and value_hash, and so do all {fpc['P0001']['match']}/{fpc['P0001']['ledger']} Pool.P0001.* "
     "constants. There are 0 mismatches and 0 ledger entries missing. These hashes are Lean's non-cryptographic "
     "Expr.hash, so the git evidence and the clean rebuild are the stronger proof of immutability."),
   'evidence': [f'{REL}/outputs/git_checks.txt', f'{REL}/scripts/git_checks.sh', f'{REL}/outputs/fingerprints.jsonl',
     f'{REL}/outputs/fingerprint_compare.json']},
  {'id': 'R7', 'severity': 'info', 'title': '26 compiler-generated constants not in the ledger (no impact)',
   'detail': ("The checker reports 7,314 distinct non-internal names (7,322 lines), while the ledger has 7,288. The "
     "26 extra names are Lean-generated `congr_simp` and `eq_def` lemmas named after an earlier PR's definition but "
     "realized in a later module, for example Pool.P0034.prob.congr_simp in Pool.P0042.MergeLemma. Six of them are "
     "realized in two to four modules, with identical hashes. The ledger did not record them, but they are "
     "kernel-replayed with their modules and are proofs about definitions, so they do not affect any statement."),
   'evidence': [f'{REL}/outputs/fingerprint_compare.json']},
  {'id': 'R8', 'severity': 'minor', 'title': 'Harness gate gaps (closed for the final state by this re-verification)',
   'detail': ("The per-PR gate replayed only the PR's own modules. For 179 of the 261 merged PRs, the gate ran on an "
     "older pool HEAD than the merge commit's parent, so the combination that was merged was never built or replayed "
     "at gate time. In addition, the coordinator's clean-build log keeps only the tail. None of this affects the final "
     "pool: the whole pool builds from scratch, every module replays, and the artifacts are byte-identical to the "
     "harness's. All 261 merged PRs have gate status 'passed'. The 3 'failed' gates and the 1 'identical' gate belong "
     "to PRs that were not merged."),
   'evidence': ['PE/snapshot/gate_reports/*/gate.json (head, replay, status)', f'{REL}/outputs/git_checks.txt']},
  {'id': 'R9', 'severity': 'info', 'title': 'No trust escapes in the sources or in the environment',
   'detail': ("Source scan of the 495 .lean files, with comments and strings stripped. There are zero occurrences of "
     "sorry, admit, native_decide, ofReduceBool, implemented_by, extern, unsafe, opaque, axiom, partial, macro, "
     "macro_rules, syntax, elab, elab_rules, infix/prefix/postfix, declare_syntax_cat, initialize, run_cmd, run_elab, "
     "run_meta, #eval, addDecl, Environment, MetaM, CoreM, TacticM, delab, app_unexpander, csimp or export, and no "
     "`Lean.*` meta code. The only `import` lines that name packages are Pool/Prelude.lean's `import LeanMachineLearning` "
     "and `import Mathlib`, and no file uses `module`. "
     "set_option appears only as maxHeartbeats (23 times, values 1e6 to 8e6) and linter.unusedSectionVars false (3 "
     "times), so nothing weakens checking. The attributes are `attribute [local instance]` (93), `scoped instance` (7, "
     "including P0001's Machine.fintypeState), `scoped instance high` (1, at P0290/Instance.lean:155) and "
     "`@[reducible]` (9). There are 48 `local notation` abbreviations, which are file-local. Unicode: in code there "
     "are no combining marks, format or control characters, and no Latin-extended, Cyrillic or fullwidth letters. "
     "Those appear only in comments; code uses Greek, math letters and Mathlib notation. Shadowing: the "
     "watched last names regret, memBits, stateDist, armDist and expLoss also occur in Pool.P0015.QMachine.*. That is "
     "a different namespace, and those constants are absent from main's statement closure, which is resolved to full "
     "names (R5). Environment scan over all 13,905 constants of Pool modules: there are no axioms, opaques, Quot "
     "constants or user-level unsafe or partial definitions. The only compiler-internal auxiliaries are 35 "
     "`_unsafe_rec` (partial) and 3 `ctorIdx._impl` (unsafe), the standard code-generation artifacts for recursive "
     "definitions, which safe constants cannot reference. Three Mathlib-named `eq_1` equation lemmas "
     "(Equiv.piSplitAt, Equiv.piEquivPiSubtypeProd) were realized in Pool modules. Built but not imported: none. The "
     "494 files under Pool/ are exactly the import closure of Pool.lean, and the build has 495 .olean files (with Pool)."),
   'evidence': [f'{REL}/scripts/scan.py', f'{REL}/outputs/scan_summary.txt', f'{REL}/outputs/scan.json',
     f'{REL}/scripts/nonascii_code.py', f'{REL}/outputs/nonascii_code.txt', f'{REL}/scripts/modules.py',
     f'{REL}/outputs/modules.json', f'{REL}/outputs/unfold.out (item [5])']},
  {'id': 'R10', 'severity': 'info', 'title': 'Toolchain unchanged and matching the image and upstream tags',
   'detail': ("lean-toolchain (leanprover/lean4:v4.36.0-rc2), lakefile.toml, lake-manifest.json, Pool/Prelude.lean and "
     ".gitignore are identical at the first commit 78316de and at HEAD; only 78316de touches them. The image runs Lean "
     "4.36.0-rc2, commit b35cb10cf2ce, which is the upstream refs/tags/v4.36.0-rc2 (git ls-remote). In "
     "/opt/proj/.lake/packages, all 14 packages have git HEAD equal to the workspace manifest rev and 0 modified "
     "tracked files: LeanMachineLearning 0dc41a5cc1c2, mathlib 9d581dfff2e4 (= upstream tag v4.36.0-rc2), batteries, "
     "aesop, Qq, plausible, proofwidgets, importGraph, LeanSearchClient, Cli, verso, subverso, illuminate and MD4Lean. "
     "The image's own manifest (/opt/proj) lists the same revisions."),
   'evidence': [f'{REL}/outputs/git_checks.txt', f'{REL}/outputs/image_packages.txt', f'{REL}/scripts/image_packages.sh',
     f'{REL}/outputs/image_info.txt']},
  {'id': 'R11', 'severity': 'info', 'title': 'Scope: what this re-verification does and does not establish',
   'detail': ("The machine has verified that the kernel accepts `Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable`, "
     "using only standard axioms, from sources identical to the snapshot. The statement means exactly the unfolded "
     "formula in R5, which is equivalent to the Mathlib-only AuditRV.Achievable in the direction "
     "pool ⇒ restatement. Whether this formal model answers the expert's question is left to the other auditors. Points "
     "they may want to examine, which I did not judge: transition laws are `PMF`s with arbitrary real probabilities "
     "(the machine's description may depend on n and T; the state set is finite); k and k' range over ℕ, so 0 is "
     "allowed; the bounds are required only for 1 ≤ n ≤ T; memory is log₂ of the number of states."),
   'evidence': [f'{REL}/Scratch/AuditRestate.lean', f'{REL}/Scratch/AuditBridge.lean', 'PE/snapshot/pool_repo/Pool/P0001/Targets.lean', 'PE/snapshot/pool_repo/Pool/P0001/Model.lean']},
 ],
 'lean_files': [
  {'path': f'{REL}/Scratch/AuditRestate.lean', 'compiles': True,
   'command': RUNNER.replace('<cmd>', 'lake build Scratch.AuditRestate') + '  (built as a dependency of Scratch.AuditBridge; --replay Scratch.AuditRestate -> ok, 7 constants)',
   'what it shows': "The auditor's Mathlib-only restatement of the positive answer (AuditRV.stLaw, AuditRV.expRegret, AuditRV.Achievable) elaborates without any Pool import."},
  {'path': f'{REL}/Scratch/AuditBridge.lean', 'compiles': True,
   'command': RUNNER.replace('<cmd>', 'lake build Scratch.AuditBridge && lake env lean --run /check/TrustedCheck.lean --decls Scratch.AuditBridge -- AuditRV.achievable AuditRV.of_pool AuditRV.Achievable AuditRV.expRegret AuditRV.stLaw Pool.P0294.main && lake env lean --run /check/TrustedCheck.lean --replay Scratch.AuditBridge'),
   'what it shows': 'Kernel-checked: Pool.P0001.MinimaxPolylogAchievable → AuditRV.Achievable, and AuditRV.achievable : AuditRV.Achievable := of_pool Pool.P0294.main. Axioms propext, Quot.sound, Classical.choice; replay ok (7 constants).'},
  {'path': f'{REL}/Scratch/AuditUnfold.lean', 'compiles': True,
   'command': RUNNER.replace('<cmd>', 'lake env lean Scratch/AuditUnfold.lean'),
   'what it shows': ("Exit code 0. It prints: the raw type of main (== const MinimaxPolylogAchievable); pp.all #print of "
     "the 15 P0001 definitions; rfl equations for stateDist; the statement closure with modules of origin (only "
     "P0001.Model and P0001.Targets among Pool modules); the delta-unfolded statement; an environment scan of every "
     "Pool constant; and the union of axioms over the whole pool (propext, Quot.sound, Classical.choice). Two earlier "
     "drafts failed to elaborate: a doc comment before run_cmd, then MessageData type inference and withOptions in "
     "CommandElabM. I fixed them before the final run.")},
  {'path': f'{REL}/Scratch/AuditForge.lean', 'compiles': True,
   'command': RUNNER.replace('<cmd>', 'lake build Scratch.AuditForge; lake env lean --run /check/TrustedCheck.lean --replay Scratch.AuditForge; lake env lean --run /check/TrustedCheck.lean --decls Scratch.AuditForge -- AuditRV.forgedFalse AuditRV.usesSorry'),
   'what it shows': ("A positive control, never imported by the pool. The build succeeds; the only message is the "
     "intended `sorry` warning. Replay rejects the forged `AuditRV.forgedFalse : False` with a kernel type mismatch, "
     "even though its axiom walk is empty. The axiom walk reports sorryAx for AuditRV.usesSorry. An earlier draft "
     "failed to parse because of do-block layout; fixed.")},
 ],
 'modules': modules,
 'not_checked': [
  "Kernel replay of Lean core, Mathlib, LML and the other packages' prebuilt .olean files in the image. They are trusted; only their git revisions, clean tracked sources and upstream tags were checked.",
  "Whether the image's prebuilt package .olean files were produced from those sources (no rebuild of Mathlib or LML).",
  "An independent second replay implementation (lean4checker or a different kernel); only TrustedCheck's replay was used, after reading its source and testing it with one forged-constant control.",
  "Semantic fidelity of P0001's model and target to the expert's question; the mathematical content beyond kernel acceptance; the meaning of the other 11 claims (P0021 ... P0292).",
  "Statements of non-claimed Pool declarations individually; they are covered only by the build, the replay and the whole-pool axiom union.",
  "Review threads, EXIT.md files, events.jsonl and job.log, beyond the gate-report cross-check in R8.",
  "Collision resistance of the ledger fingerprints, which are non-cryptographic Expr.hash values and are not relied on.",
 ],
 'time_log': [
  {'step': 'start; read briefs and TrustedCheck.lean', 'finished': '2026-11-05T21:46:04-05:00'},
  {'step': "coordinator's clean build finished (SP/clean_build.done)", 'finished': '2026-11-05T21:46:17-05:00'},
  {'step': 'pool_history.bundle cloned; HEAD = POOL_HEAD; pool_repo == HEAD tree; toolchain and P0001 git checks', 'finished': '2026-11-05T21:47:30-05:00'},
  {'step': 'source scans (keywords, set_option, attributes, Unicode, module closure)', 'finished': '2026-11-05T21:49:00-05:00'},
  {'step': 'step 1: own from-scratch build with full log (495/495, no error, no sorry)', 'finished': '2026-11-05T21:55:14-05:00'},
  {'step': 'olean byte-identity check across the three builds', 'finished': '2026-11-05T22:00:27-05:00'},
  {'step': 'step 2: kernel replay of all 495 modules', 'finished': '2026-11-05T22:00:51-05:00'},
  {'step': 'step 3: axioms of the 12 claims (--decls)', 'finished': '2026-11-05T22:01:27-05:00'},
  {'step': 'step 4: fingerprints of all modules vs ledger', 'finished': '2026-11-05T22:01:34-05:00'},
  {'step': 'step 4: auditor restatement and bridge built and checked', 'finished': '2026-11-05T22:02:23-05:00'},
  {'step': 'step 4/5: AuditUnfold (closure, unfolding, environment scan, whole-pool axioms)', 'finished': '2026-11-05T22:05:00-05:00'},
  {'step': 'step 6: image toolchain and package revisions; upstream tags', 'finished': '2026-11-05T22:05:40-05:00'},
  {'step': 'checker positive controls (forged constant, sorry)', 'finished': '2026-11-05T22:06:02-05:00'},
  {'step': 'evidence copied, report written', 'finished': None},
 ],
}
import datetime
report['time_log'][-1]['finished'] = datetime.datetime.now().astimezone().isoformat(timespec='seconds')
json.dump(report, open(OUT, 'w', encoding='utf-8'), indent=1, ensure_ascii=False)
words = len(report['summary'].split())
print('written', OUT, 'summary words', words, 'modules', len(modules), 'findings', len(report['findings']))
