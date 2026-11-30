# Same-condition reruns of public programs

To check that our machine and evaluator agree with what others report, we reran every public program for this task whose code we could obtain, with the same evaluator, machine and limits as our final program (`../ENVIRONMENT.md`): 10 runs on the official workloads each, one physical core per run, 600 s per run. The runs took place on 2026-11-26, after our run had stopped, at the same time as the final judging of our final program.

| Program | Reported by its authors (makespan) | Ours: worst / mean / best of 10 runs | Note |
|---|---|---|---|
| Our final program (P0009, `../../result/`) | — | 213 / 209.7 / 208 | final judging (`../../result/final_judge.json`) |
| Our P0006 (the other program that scored 210) | — | 211 / 210.0 / 209 | |
| LEVI | 223 (paper; leaderboard 71.06) | 228 / 226.1 / 224 | consistent: our best run is 1 above the reported value |
| GEPA (leaderboard) | 237.8 (67.7) | 251 / 241.6 / 235 | consistent: reported value within our range |
| OpenEvolve (leaderboard) | 227.7 (70.0) | 239 / 234.2 / 231 | not consistent: the reported value is below all 10 of our runs; the program stops after fixed iteration counts, so CPU speed does not explain it, and the leaderboard does not say how its number is aggregated |
| ShinkaEvolve (leaderboard) | 235.6 (68.2) | none of the 10 runs finished within 600 s on one core | not comparable under the task's time limit on one core |
| SMF starting program (human SOTA) | 366 (score 2,724.8 in several papers; leaderboard 41.9) | 389 / 365.4 / 345 | consistent with the papers |

Leaderboard scores are on its 0–100 scale; makespan = 537 − 4.419 × score (its own formula, `problems/txn_scheduling/evaluator.py`). The leaderboard's `human_SOTA` entry is a wrapper that writes the starting program and has no `get_best_schedule`, so we ran the task's starting program itself.

## Files

| File | What it is |
|---|---|
| `outputs/public.txt` | Full evaluator output for LEVI, OpenEvolve, GEPA, human SOTA (the wrapper, which fails as explained above) and ShinkaEvolve: every run's per-workload makespans and time |
| `outputs/ours_P0006.txt` | The same for our P0006 |
| `outputs/seed.txt` | The same for the task's starting program |
| `fetch.sh` | Downloads the public programs from the ADRS Leaderboard repository at the commit we used, checks their SHA-256, and builds the files we ran with `wrap.py` (and checks their SHA-256 too) |
| `wrap.py` | Puts a leaderboard solution into the EVOLVE block of the starting program: drops EVOLVE markers inside the solution, disables its `__main__` block, adds a shim for the `get_best_schedule(workload, num_seqs)` signature |
| `run_panel.sh` | Runs the panel (after `fetch.sh`); edit the CPU sets for your machine |

The public programs themselves are not included: the ADRS Leaderboard repository (https://github.com/UCB-ADRS/ADRS-Leaderboard, commit `f856497ded0c34c97323730f2012a2767b1caa92`) has no license file.
