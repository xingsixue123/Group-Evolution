# Third-party notices

The harness reuses code and text from other projects under their licenses. Every harness directory (`open_problem/harness/`, `tcsexam_lite/<task>/`) carries:
- `third_party_licenses/`: the license and notice files of the projects whose code or text it reuses (Archon, Choir, CORAL, einstein-arena, formal-conjectures, HOA, Humanize, LeanMarathon, mini-lean-agent, SafeVerify, Station; and TCSExam in `tcsexam_lite/`);
- `materials/THIRD_PARTY_NOTICES.md`: which passages of the agents' materials are quoted, and from where.

TCSExam (https://github.com/MoonshotAI/TCSExam, commit `2195a1c`): `tcsexam_lite/<task>/materials/INSTRUCTION.md` and `materials/Task_Basic.lean` are copied, or adapted to the run's protocol, from the benchmark's task files. Task statements are under CC BY 4.0 and code under the Apache License 2.0, as stated by the benchmark. `tools/benchmarks.lock.json` lists the benchmark's files with their checksums.

`open_problem/harness/materials/BRIEF.md` quotes definitions and results from arXiv:2601.03533, with attribution. The paper itself is not included.

The submissions in `tcsexam_lite/<task>/submission/` contain the benchmark's task statements (CC BY 4.0) in `Task/Basic.lean`. The `qbf-qbfeval` submission modifies the benchmark's copy of Qute (`submission/qute/`, its license file kept as `qute/LICENSE`) and includes MiniSat under its MIT license (`submission/q2qbf/minisat/LICENSE.txt`).

The Lean image (`open_problem/base_image/`) and the TCSExam images download Lean, Mathlib and LML at build time; they keep their own licenses.

CORAL (https://github.com/Human-Agent-Society/CORAL, commit `0123dfb`, Apache License 2.0): `txn_scheduling/evaluation/txn_eval/frozen/` holds unmodified copies of `txn_simulator.py`, `workloads.py` and the starting program `initial_program.py` of `examples/ADRS/txn_scheduling`; `txn_scheduling/evaluation/txn_eval/TASK.md` and `txn_scheduling/harness/materials/INSTRUCTION.md` copy the task's description from its `task.yaml`; the programs in `txn_scheduling/result/` and `txn_scheduling/run_r1/` keep the starting program's code outside the EVOLVE block. `tools/benchmarks.lock.json` lists the CORAL checkout's files with their checksums. CORAL's license is in `txn_scheduling/harness/third_party_licenses/`.

`txn_scheduling/harness/materials/BRIEF.md` summarises published results and methods on transaction scheduling, with attribution. The public programs rerun in `txn_scheduling/evaluation/baselines/` are not included; `fetch.sh` downloads them from the ADRS Leaderboard repository.
