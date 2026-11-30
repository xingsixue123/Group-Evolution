# Transaction scheduling: results table

Score = 1,000,000 / (1 + total makespan) over the three workloads; higher is better. Other systems' numbers are copied from their own reports; their makespans are converted from the reported score (10^6 / score − 1). How each number was checked: `FRONTIER.md`.

## Table in the paper

| System | Score ↑ | Makespan ↓ |
|---|---|---|
| **Group Evolution** (Opus 5.5, 10 agents) | **4,739** | **210** |
| CORAL, 4 agents (Opus 4.6) | 4,694 | 212 |
| LEVI | 4,464.29 | 223 |
| AdaEvolve (GPT-5) | 4,348 | 229 |
| ReASearch (GPT-5) | 4,237 | 235 |
| GEPA (Gemini-3-Pro) | 4,167 | 239 |
| SMF starting point (human SOTA) | 2,724.8 | 366 |

Others as reported; their statistics differ (best of 3 runs, the best evaluation within a run averaged over runs, or a mean of runs; see the full table). Ours is the worst of 3 runs.

Rows: ours; the best published result (CORAL, 4 agents); the best published result whose code is public and whose grader recomputes the cost (LEVI); two widely used evolution frameworks (AdaEvolve, GEPA); a recent agent-search system (ReASearch); the starting program. SeaEvo's reported 5,076 is left out of this table (see the footnote of the full table).

## Full table

| System | Model | Agents | Budget | Internet | Score ↑ | Makespan ↓ | Statistic |
|---|---|---|---|---|---|---|---|
| SMF starting point (human SOTA) | — | — | — | — | 2,724.8 | 366 | cited in several papers |
| GEPA | Gemini-3-Pro | 1 | 100 iterations | not stated | 4,167 | 239 | best of 3 (AdaEvolve paper) |
| ReASearch | GPT-5 | 1 | 500 evaluations | not stated | 4,237 | 235 | mean of 3 runs |
| OpenEvolve / ShinkaEvolve | GPT-5 | 1 | 100 iterations | not stated | 4,329 / 4,329 | 230 | best of 3 |
| EvoX / AdaEvolve | GPT-5 | 1 | 100 iterations | not stated | 4,347.83 / 4,348 | 229 | best of 3 |
| SwarmResearch | Opus 4.6 | not stated | $50 | no | 4,366.8 | 228 | 1 run |
| FrugalEvo | GPT-5.6 Terra/Luna | 1 | $1 | not stated | 4,405.29 | 226 | best of 3 |
| LEVI | MiMo-v2-Flash + Qwen3-30B + Gemini 3 Flash | 1 | $12.5 | not stated | 4,464.29 | 223 | not stated (public snapshot of one run) |
| CORAL, 1 agent | Opus 4.6 | 1 | 3 hours | no | 4,566 | 218 | best evaluation in a run, averaged over 4 runs (as stated) |
| Coral Discovery | Opus 4.6 (medium) | 4 | 100 evaluations | no | 4,566 | 218 | best of 3 |
| EvoTrias | Opus-5 | 1 (4 executor slots) | 50 proposals | no | 4,587 | 217 | best of 3 (mean 4,573) |
| CORAL, 4 agents | Opus 4.6 | 4 | matched wall clock | no | 4,694 | 212 | best evaluation in a run; results averaged over 4 trials (as stated paper-wide) |
| SeaEvo (AdaEvolve backbone) | not stated | 1 | 100 generations | not stated | 5,076 ‡ | 196 | best of 3 (mean 4,238 ± 598) |
| **Group Evolution** | **Opus 5.5 (high)** | **10** | **24 hours (1 h 52 min used)** | **no** | **4,739** | **210** | **worst of 3 runs on the official workloads** |

‡ SeaEvo's grader (SkyDiscover) does not check that every transaction is scheduled and takes the makespan the program reports; the result was not audited or reproduced. The same backbone (AdaEvolve) was found scheduling one transaction per workload in a later study (arXiv 2609.19799), which reports that program as a validator exploit; it is not listed here.

**Group Evolution.** The score the run's own evaluator recorded for the final program (P0009): the worst of 3 runs on the official workloads, with every makespan recomputed by the frozen simulator, every transaction checked to be scheduled, and one run on a relabeled copy of the workloads within 1.10 times the score. Final judging after the run: mean 209.7 over 10 runs on the official workloads (range 208–213); the task's own evaluator: makespan 209 (score 4,762), valid. The agents were given a short summary of published methods, without code (`../harness/materials/BRIEF.md`). Cost at API list prices: $33.86 when 210 was first submitted, 1 h 03 min after launch; $54.95 for the whole run.

**Sources.** CORAL (arXiv 2604.01658), Tables 1 and 3; Coral Discovery (2610.33281), Table 2; EvoX (2602.23413), Table 3; AdaEvolve (2602.20133), Table 2; FrugalEvo (2610.03675), Table 2; LEVI (2605.09764), p. 7; SwarmResearch (2607.02807), Table 1; SeaEvo (2604.24372), Table 5; EvoTrias (2611.15309), Table 1 and Appendix C.1; ReASearch (2608.06714), Table 4 and Section 3; IBM study (2609.19799), Tables 2 and 4; GEPA with Gemini-3-Pro as listed on sota2.com for the AdaEvolve paper.
