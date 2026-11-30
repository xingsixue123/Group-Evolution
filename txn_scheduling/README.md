# Transaction scheduling

Group evolution on the transaction-scheduling task of the ADRS benchmark suite, in the version packaged by CORAL (https://github.com/Human-Agent-Society/CORAL, commit `0123dfb`, `examples/ADRS/txn_scheduling`). A program orders the transactions of three fixed workloads (100 transactions each); the task's simulator executes them in that order under read and write lock conflicts. The score is 1,000,000 / (1 + M), where M is the total makespan over the three workloads; one evaluation may take at most 600 seconds. Only the code between `# EVOLVE-BLOCK-START` and `# EVOLVE-BLOCK-END` of the starting program may change.

## Result

| | Makespan ↓ | Score ↑ |
|---|---|---|
| Final program, as scored in the run (worst of 3 runs on the official workloads) | **210** | **4,739** |
| Final judging after the run: 10 runs on the official workloads | mean 209.7, range 208–213 | |
| Final judging after the run: 10 runs on new relabelings of the workloads | mean 209.3, range 207–211 | |
| The task's own evaluator (CORAL's `evaluator.py`), one run | 209 (valid) | 4,762 |
| Best published result (CORAL, 4 agents, Claude Opus 4.6) | 212 | 4,694 |

The run used 10 Claude Opus 5.5 agents (effort high), offline (model API only). It was stopped after 1 h 52 min of its 24 h budget. The first version of the final program scored 210 when it was submitted, 1 h 03 min after launch; the final version only adds a guard for workloads of three transactions and runs the same search on the task's workloads. Cost at API list prices: $33.86 up to that first submission, and $54.95 for the whole run (`tables/COST.md`). Published results and how they compare: `tables/MAIN_TABLE.md` and `tables/FRONTIER.md`.

## Contents

| Path | What it is |
|---|---|
| `result/` | The final program (`initial_program.py`, pull request P0009, version 2), its first version (the first submission that scored 210) and the other program that scored 210 (P0006); `final_judge.json` and `final_judge.txt`, the final judging run by `harness/scripts/final_judge.py`. |
| `evaluation/` | The evaluator (`txn_eval/`) with its tests and its frozen copies of the task files; the image (`image/`); `reproduce.sh`, which rebuilds the image and re-judges the final program; `ENVIRONMENT.md`, the machine and the limits of every run. |
| `evaluation/baselines/` | Public programs rerun on the same machine under the same conditions as our final program, with all outputs, and the scripts that fetch and prepare them. |
| `harness/` | The harness as run: configuration, orchestrator, gate, check queue, agent tools, prompts and the materials the agents read, including the summary of published methods they were given (`materials/BRIEF.md`). `harness/README.md` describes what is specific to this task. |
| `run_r1/` | Records of the run: events, state, logs, every pull request with all its revisions and their gate and check reports, the review threads, the draft checks, the library's git history, and every agent's session transcripts and workspace. |
| `tables/` | The table of the paper and the full table with sources (`MAIN_TABLE.md`), how each published number was checked (`FRONTIER.md`), and the cost over time (`COST.md`). |

## How the result was scored

- **In the run (the score in the tables).** Every submitted program is run 3 times on the official workloads and once on a fresh random relabeling of them (transactions shuffled and renamed, keys renamed by a random one-to-one map; the same problem with the same optimum). Each run is a fresh offline container on one physical core, with a 600 s limit. A separate container recomputes every makespan with a frozen copy of the simulator and checks that each schedule is a permutation of all transactions; the makespan a program reports is ignored. Score = the worst total makespan over the 3 official runs. Generality rule: the relabeled run must be within 1.10 times the score. A program is merged only if its reviewers accept it and its score is no worse than the library's best.
- **After the run.** `harness/scripts/final_judge.py` re-judges the final program with 10 runs on the official workloads and 10 on new relabelings, runs the task's own evaluator once, and checks the frozen files against the benchmark.
- **Same conditions for others.** `evaluation/baselines/` reruns public programs with the same evaluator, machine and limits.

## Reproduce

```bash
bash evaluation/reproduce.sh 0,1,2,3     # four logical CPUs on four different physical cores
```

It builds the image, runs the evaluator's tests, and judges `result/initial_program.py` (3 official runs and 1 relabeled run, about 10 minutes). See `evaluation/ENVIRONMENT.md` for the machine our numbers come from.
