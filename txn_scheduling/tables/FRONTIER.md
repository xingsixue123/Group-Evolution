# Published results on transaction scheduling: how each number was checked

All results below are on the same task: the three 100-transaction workloads of the ADRS transaction-scheduling task with the task's simulator (the copies in CORAL, UCB-ADRS, SkyDiscover, the ADRS Leaderboard and LEVI have the same workloads). Numbers are total makespans (lower is better) with the reported score 10^6 / (1 + makespan) in brackets. Checked on 2026-11-25 and 2026-11-26 against the papers' text and tables, the leaderboard pages and the public repositories.

## Graders differ

| Grader | Checks that every transaction is scheduled | Recomputes the makespan |
|---|---|---|
| UCB-ADRS / OpenEvolve example, SkyDiscover (used by EvoX, AdaEvolve, SeaEvo) | no: a schedule passes if it is a permutation of the indices it contains, so `[0]` passes | no: takes the makespan the program reports |
| CORAL | no (same check); since 2026-03-29 the score is zeroed when that check fails | no |
| ADRS Leaderboard | yes | no |
| LEVI's scorer | yes | yes |
| This run (`../evaluation/txn_eval/`) | yes | yes, with a frozen copy of the simulator in a separate container; plus a relabeled copy of the workloads |

## The best results

| Makespan | Who | Statistic | Checked |
|---|---|---|---|
| 212 (4,694) | CORAL, 4 agents, Claude Code + Opus 4.6 | per run, the best evaluation within the budget ("Final score: the best score achieved within the evaluation budget", Sec. 4.1); Sec. 4.1 also states "All results are averaged over 4 independent trials" | CORAL Table 3. No program is public. Two independent reruns of CORAL's 4-agent setup reached 228 (Coral Discovery, best of 3) and 237 (SwarmResearch, 1 run) |
| 215 (4,629) | CORAL, best of 4 single-agent runs | best of 4 | CORAL Table 3 |
| 216 (4,608) | CORAL single agent, rerun by Coral Discovery (simulated annealing) | best of 3 | Coral Discovery Table 2 |
| 217 (4,587) | EvoTrias and CORAL-4, Opus-5 (November 2026) | best of 3 (means 4,573 and 4,532) | EvoTrias Table 1, Appendix C.1 |
| 218 (4,566) | CORAL single agent (3 hours); Coral Discovery (4 agents, adaptive large neighbourhood search) | CORAL: averaged over 4 runs (as stated, Sec. 4.1 and Appendix); Coral Discovery: best of 3 | CORAL Table 1; Coral Discovery Table 2 |
| 223 (4,464.29) | LEVI | number of runs not stated (the public snapshot is one run); public program, coverage-checking scorer that recomputes the cost | LEVI p. 7; public result snapshot (best elite: makespan 223) |
| 225–250 | AutoEvolve (leaderboard), FrugalEvo, EvoX, OpenEvolve, AdaEvolve, ShinkaEvolve, ReASearch, AIR (in ScientistOne's reruns, 4,311), GEPA | mostly best of 3 | the respective papers and the leaderboard |

No program behind any result between 212 and 218 is public.

## Reported numbers that are not counted (four below 212, one that breaks the task's rule)

| Reported (makespan) | Who, where | Statistic | Grader checks coverage | Program public | Rerun by us | Status |
|---|---|---|---|---|---|---|
| 21,277 (46) | AdaEvolve, gpt-5-mini (IBM study 2609.19799, Tables 2 and 4) | best of 40 seeds | no (UCB-ADRS grader) | no | no | **shown invalid by its authors**: the program schedules 1 of 100 transactions per workload (3/300) |
| 4,973 (about 200) | OpenEvolve, gpt-5-mini (IBM study, Tables 2 and 4) | best of 40 seeds | no | no | no | **shown invalid by its authors**: it drops about 45 transactions of one workload (about 255/300) |
| 4,766 (208.8) | AdaEvolve, gpt-5-mini (IBM study, Table 2) | expected best at one seed (mean over seeds of each seed's best) | no | no | no | **includes the invalid program above**: 2 of the 40 seeds produced it; the study writes that the column "looks like our strongest result, but part of it is an artifact of the evaluator" |
| 5,076 (196) | SeaEvo with the AdaEvolve backbone, model not stated (the paper uses MiMo-V2-Pro and Gemini-3-Flash) (SeaEvo 2604.24372, Table 5) | best of 3 runs; mean 4,238 ± 598 | no (SkyDiscover grader, which also takes the makespan the program reports) | no | no | **cannot be checked**: the paper reports no coverage check and releases no program; the other two runs average 3,819 (makespan about 261); the value is below every result whose grader checks coverage (best 223) |
| 4,184 (238) | Sakana AI Scientist v2 (in ScientistOne's reruns, 2605.26340, Tables 3 and 11) | best of 3 seeds | rerun with the canonical evaluator | no | no | **breaks the task's rule**: all three runs modify `get_random_costs()`, which the task forbids |

The IBM study audited its own best programs at forty seeds (its Table 4): only EvoX's (4,386, makespan 227) schedules all 300 transactions, and that one is counted above. We could rerun only public programs; none of the programs in this table is public, so we cannot rerun them.

## Our run

| Statistic | Makespan |
|---|---|
| Worst of 3 runs on the official workloads (the run's score of the final program) | 210 |
| Best single evaluation (CORAL's per-run statistic, the best evaluation within the budget): final judging | 208 (official workloads), 207 (relabeled) |
| Mean of 10 runs on the official workloads (final judging) | 209.7 (range 208–213) |
| The task's own evaluator, one run | 209 |

Public programs rerun with our evaluator on the same machine are consistent with their reported numbers (LEVI: reported 223, our 10 runs 224–228): `../evaluation/baselines/README.md`.

## Sources checked for newer results (2026-11-26)

ADRS Leaderboard (ucbskyadrs.github.io/leaderboard): unchanged since 2025-12-06 (best 70.6, makespan 225). sota2.com TXN page: best 4,348 (AdaEvolve). Papers found by search and read: EvoTrias (arXiv 2611.15309), ReASearch (2608.06714), ScientistOne (2605.26340). No result below 212 with a valid schedule was found.
