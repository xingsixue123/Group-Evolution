# Harness for transaction scheduling

This is the group-evolution harness as configured and run on the transaction-scheduling task (`../README.md`). The orchestrator, gate, review and library work as in `../../open_problem/harness/` (see its README); this file lists what is specific to this task. `CHANGES.md` lists the changes relative to the harness the configuration was generated from.

## What a result is, and how it is checked

- **Claim.** A pull request whose only file is `Pool/<id>/app/initial_program.py`: a complete program that differs from the task's starting program only inside its EVOLVE block. A **note** pull request is Markdown only.
- **Gate** (`scripts/solver_gate.py`). Checks the files and the EVOLVE-block rule.
- **Check queue.** Runs the program 3 times on the official workloads and once on a fresh random relabeling of them, each run in a fresh offline container on one physical core with the task's 600 s limit; a separate container recomputes every makespan with the frozen simulator and checks that each schedule covers every transaction (the program's own reported makespan is ignored). Score = worst total over the 3 official runs; the relabeled run must be within 1.10 times the score. The report is sent to the author and added to the pull request.
- **Merge rule.** A claim merges when its reviewers accept it, every run is valid, it passes the generality rule, and its score is no worse than the library's best (ties merge). Scores and the rule are disclosed to the agents.
- **Tools** (`agent_tools/`). `cand-test` runs the same evaluator in the agent's own container, as often as the agent likes; `selftest-check` runs the full check on a draft before submission; `pr`, `pool-update` and `review-submit` as in the other harnesses.
- **Final selection and judging.** `scripts/final_submission.py` picks the library's best merged claim (ties: the latest); `scripts/final_judge.py` re-judges it (10 official runs, 10 new relabelings, the task's own evaluator, frozen-file checks).

## Configuration of the run reported in the paper

- 10 agents, Claude Opus 5.5, effort high; 24 hours of running time (pauses of the whole run do not count). The run was stopped after 1 h 52 min.
- Offline: the agents' proxy allows the model API only; WebSearch and WebFetch are disabled; evaluated programs run with no network.
- CPU (`scripts/cpulayout.py`, `cpusets.whole_cores`): 2 check slots of 4 physical cores each, every run on one hardware thread of its own core with the other thread left idle; the agents, the gate and merges share the remaining physical cores.
- Context: Claude Code compacts a session at 600k tokens; at 900k the harness renews the session after a handoff turn.
- What the agents read: `materials/BRIEF.md` (the task, how the run maps it, and "What is known about this problem", a summary of published results and methods without code), `materials/INSTRUCTION.md` (the task's own text), `materials/GROUP_PROTOCOL.md`, `materials/PUBLIC_RULES.md` and `materials/REVIEW_CHECKLIST.md`.

## Running it

From the repository root, after the setup in `../../README.md`:

```bash
git clone https://github.com/Human-Agent-Society/CORAL benchmarks/CORAL
git -C benchmarks/CORAL checkout 0123dfb939b35228cf2c1fde224cd0561e727408
bash txn_scheduling/harness/scripts/build_images.sh        # builds txn-pool:0123dfb and runs the evaluator tests
bash txn_scheduling/harness/scripts/launch.sh 1            # run 1; stop with: touch txn_scheduling/harness/runs/r1/STOP
bash txn_scheduling/harness/scripts/py.sh final_submission.py 1
bash txn_scheduling/harness/scripts/py.sh final_judge.py 1
```

`final_judge.py` also runs `tools/benchmark_freeze.py verify`, which checks every benchmark listed in `tools/benchmarks.lock.json` (CORAL and TCSExam); its result is recorded in the judging report. The records of our run are in `../run_r1/`.
