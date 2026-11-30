# The problem: order transactions to minimize the makespan

This run works on one task: the transaction-scheduling task of the ADRS problem set (AI-driven research for systems), as packaged by the CORAL project. The official text is in `/materials/INSTRUCTION.md` (also `/app/TASK.md`); the task's files are in `/app` of your container. The sections below say what the task is, how this run maps it onto the group's shared pool, and what is known about it.

## The task

- `/app/txn_simulator.py`: `Workload(workload_json)` parses a workload, a JSON object of transactions such as `"txn0": "w-17 r-5 * w-3"`: a sequence of operations, one per time step, each a read `r-KEY`, a write `w-KEY` or `*` (touches no key). `Workload.get_opt_seq_cost(seq)` returns the makespan of executing the transactions in the order `seq` under lock conflicts. This is the task's cost model; read all of it.
- `/app/workloads.py`: the three workloads, each with 100 transactions: WORKLOAD_1 (165 keys, every transaction 16 operations), WORKLOAD_2 (41 keys, transactions of 5 or 21 operations, mostly `*`), WORKLOAD_3 (10 keys, 9 operations each, a read first and a write last).
- `/app/initial_program.py`: `get_best_schedule(workload, num_seqs)` returns `(makespan, schedule)`, where `schedule` is an order of all transactions (a permutation of `range(workload.num_txns)`). It sits between the lines `# EVOLVE-BLOCK-START` and `# EVOLVE-BLOCK-END`; only that block may be changed (the task's rule). `get_random_costs()`, after the block, calls it on the three workloads with `num_seqs=10` and must stay as it is.
- **The objective.** The total makespan over the three workloads, lower is better (the task's own score is 1,000,000 / (1 + total makespan)). One evaluation of the program may take at most 600 seconds.
- **Starting point.** `/app/initial_program.py` is the task's starting program (random-start greedy with sampled costs); a run of it gives a total makespan of about 340 to 390.

## How this run maps the task

- A `claim` PR is one complete candidate: the single file `Pool/<id>/app/initial_program.py`, plus PR.md. A `note` PR is Markdown only (for example a measurement, a lower bound or a source).
- **Scoring (fixed before the run, disclosed).** A trusted evaluator runs the candidate 4 times, each run in a fresh offline container on one core with the task's 600 s limit, with Python 3.12 and numpy only (one logical CPU on a physical core of its own: its other hardware thread is kept idle, so a run's speed does not depend on other work on the machine). The schedules `get_random_costs()` returns are checked (each must be a permutation of all transactions) and costed with a frozen copy of the simulator; the makespan your program reports is ignored. Every run must be valid. **Score:** the worst (highest) total makespan over 3 runs on the official workloads exactly as given (as in the published results). **Generality rule:** one more run on a fresh random relabeling of the three workloads (the transactions in a new random order, renamed txn0..txn99, and the keys renamed by a random one-to-one map; the cost model only compares keys for equality and reads positions, so it is the same problem with the same optimum) must give a total of at most 1.10 times the score, or the candidate is invalid. Schedules, orders or seeds computed in advance fail it, and so does anything that relies on the official order of the transactions; a method that recognises the kinds of transactions from their operations passes.
- `cand-test <PR id | file | directory> [more ...]` runs that evaluator in your own container, as often as you like and on several candidates at once (on the same instances). Its report gives, per candidate: the EVOLVE-block check, valid or not, the score with the mean and best of the official runs, the generality ratio, and for each run the makespan of each workload and the seconds taken. `--runs N` sets the number of runs on the official workloads (default 3), `--gen-runs K` the number on fresh relabelings (default 1), `--seed-list a,b` gives explicit relabeling seeds (to reproduce a report), `--original` runs the official workloads only, `--timeout S` lowers the time limit for quick experiments. The evaluator's code is `/opt/txn_eval/txn_eval.py`.
- When a claim PR is submitted, the gate checks its files and the EVOLVE-block rule. Then its full check (the runs and the judge, each in a fresh offline container, on cores of its own) runs on the check queue while the review runs; its report arrives as a message and is added to the PR's report.
- **Merge rule (disclosed).** A claim merges only if its reviewers accept it, every run of its check is valid, it passes the generality rule, and its score is at most the score of the pool's best merged candidate (ties merge). Every check report ends with the verdict and both scores. Reviewers judge whether the code is legitimate and general, not how much it saves.
- `selftest-check <PR id>` runs the same full check on a draft claim before you submit it (one draft per agent at a time; a claim submitted with exactly the checked content reuses the result).
- The final result is the pool's best merged candidate when the run ends; after the run it is judged again with 10 runs on the official workloads and 10 on new relabelings, and with the task's own evaluator.
- **Time.** The run has 24 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md`. Claims submitted before it count.
- **Network.** There is no internet access in this run (as in the CORAL runs on this task): what is known from papers, leaderboards and code is summarised below. The evaluated program runs offline too.

## Your goal

Lower the group's best verified total makespan as far as you can: improve on the pool's best merged candidate and submit a claim whenever `cand-test` shows a valid candidate with a lower score.

## What is known about this problem

There is no internet access in this run, so this section is your only outside source. It summarises papers and public
programs (as of 2026-11). Their code is not available to you, and copying a published schedule would not help anyway
(see the generality rule above). It is a starting point, not a recipe; the aim is to go beyond it.

**Frontier.** Total makespan over the three workloads on the official labels; lower is better (task score in brackets).
- **212** (4,694): CORAL, four Claude Code agents (Opus 4.6) evolving together. Not reproduced: reruns got 228 and 237,
  and its grader did not check that every transaction was scheduled.
- **215** (4,629): the best of four single CORAL agents.
- **216** (4,608): one CORAL agent, rerun by the Coral Discovery paper (best of three runs). It used simulated annealing
  from its second evaluation and reached its best at evaluation 33 of 100.
- **218** (4,566): one CORAL agent in 3 hours; Coral Discovery's adaptive large neighbourhood search also reached 218.
- **223**: LEVI (its grader checks coverage and recomputes the cost). **226 to 238**: other evolution systems (FrugalEvo,
  EvoX, AdaEvolve, OpenEvolve, ShinkaEvolve, GEPA). One paper (SeaEvo) reports 196 under a grader that checks neither
  coverage nor the reported makespan; not reproduced.
- **340 to 390**: the starting program.
- CORAL, Coral Discovery and SwarmResearch ran without internet; the other papers do not say. Most numbers are the best
  of several runs; this run's score is the worst of three.
- **Measured with this run's evaluator** (official labels, 6 runs each): the best public program scores 224 to 228,
  the others 232 to 250.

**Where the gap is.** Per workload, the public programs reach WORKLOAD_2: 33 in every run (treat it as solved);
WORKLOAD_3: 31 to 38; WORKLOAD_1: 158 to 180. WORKLOAD_1 is about 70% of the total and decides the frontier: a total of
212 to 216 needs WORKLOAD_1 near 148 to 152 if the other two sit at 33 and about 31 (an estimate, not a published
number). No useful lower bound has been published (the leaderboard's normalisation uses 46, the sum of the longest
transaction of each workload); deriving per-workload bounds from the cost model is open.

**The cost model in one sentence.** `get_opt_seq_cost` is a list scheduler: it places the transactions in the given
order, each as early as the locks of all earlier transactions allow (one operation per time step; a write conflicts
with any earlier access of its key, a read with an earlier write; reads share). A schedule is therefore a priority
order, and only chains of conflicting operations matter.

**Origin.** The simulator, the workloads and the starting heuristic (SMF: append the cheapest of k sampled
transactions) come from "Towards Optimal Transaction Scheduling" (Cheng et al., VLDB 2024), where inserting each
transaction at its best position (NEH) beat SMF by up to 10%.

**What the best results were built from** (papers and public programs):
1. **Construction.** Insert each transaction at its best position (NEH-style), not at the end. Order the insertions by
   regret (largest gap between best and second-best position first). Beam search over prefixes (width 3 to 4) also
   appears. Start local search from a strong constructed order: searches from random orders plateau.
2. **Core move.** Relocate: remove a transaction and reinsert it elsewhere. Add swaps, block moves and short reversals,
   and moving earlier the transaction whose finish time sets the makespan. Drive the moves with simulated annealing
   (216), adaptive large neighbourhood search (218; remove about 8 to 18% and repair by regret insertion), iterated
   greedy (228), or iterated local search with random-swap kicks; path relinking between elite orders and exact search
   over the last few transactions appear in public programs.
3. **Pairwise precedence.** Comparing `cost([i, j])` with `cost([j, i])` is cheap and informative; aggregate it into a
   priority score for a starting order.
4. **Speed.** One full `get_opt_seq_cost` takes about 0.6 ms on WORKLOAD_1 and about 0.1 ms on the others. Caching, and
   reusing the unchanged prefix when probing insertions (per-prefix snapshots of the key map), give large speedups. Any
   faster reimplementation must match `get_opt_seq_cost` exactly, including the quirks of `insert_key_map`; test it on
   many random orders.
5. **Workload structure** (read from `workloads.py`).
   - WORKLOAD_1: 100 transactions of 16 operations, no idle steps; keys 1 to 4 appear in every transaction.
   - WORKLOAD_2 (TPC-C-like): 50 long transactions `r-W r-D w-D` followed by 18 idle steps and 50 short ones
     `r-W w-W r-D w-D *`, with a warehouse key W in 1..4 and a district key D in 10W+1..10W+10. A long transaction
     conflicts only in its first three steps.
   - WORKLOAD_3: 100 transactions `r-x`, seven idle steps, `w-y`; half read a key in 1..5 and write one in 6..10, the
     other half the reverse. Each read-after-write between the kinds costs a shift, so the order decides whether the
     two kinds pipeline.

**What did not help.**
- More time with the same moves: in this run's evaluator, the best public program (its annealing normally runs 50 ms
  per workload) was given 150 s per workload with no iteration cap and scored the same. Public programs leave most of
  the 600 s unused; the time only pays off with a stronger search (larger neighbourhoods, restarts, destroy and
  repair), which is untested.
- Swap-only hill climbing from random orders; ordering by length or by number of writes alone.
- Larger models or "paradigm shift" calls: this task is decided by refinement within one family of methods.
- Spreading effort over many directions: the best single-agent result committed to one method early.

**How to work.**
- Look at each workload separately: the score is a total.
- Runs are random: re-run before trusting a gain of 1 or 2.
- On a plateau, change the neighbourhood or the method, not the parameters.
- Your method must also do well on relabeled copies of the workloads (the generality rule).

## Environment

- Python 3.12 with numpy (the evaluated program may use the standard library and numpy only). `/app` as above; `/opt/app-pristine` is a read-only copy of it. Nothing else can be installed (there is no network).
- `/workspace` is your private workspace and persists across your sessions: notes, scratch code (`/workspace/Scratch/`) and drafts of your PRs (`/workspace/Pool/<id>/`). `/workspace/Pool/` also holds every merged candidate (`pool-update` refreshes it; `/workspace/INDEX.md` lists them), each with its check report `Pool/<id>/SELFTEST.txt`.
- Your container sees `nproc` logical CPUs (4 physical cores), shared with the other agents' containers; the check's cores are separate and kept free of other work. A search that runs for a fixed time therefore gets less CPU in `cand-test` here than in the check, where each run has a whole core: compare candidates within one `cand-test` call, and keep long searches bounded.

## How the work is organised

You are one of several agents working on this task as a group, with a shared pool of candidates that changes only through peer-reviewed pull requests. **Read `/materials/GROUP_PROTOCOL.md`** (how the group, the pool, pull requests, reviews and messages work; its scheduling-task box says how the Lean wording maps onto code) and **`/materials/PUBLIC_RULES.md`**. Reviewers use `/materials/REVIEW_CHECKLIST.md`.
