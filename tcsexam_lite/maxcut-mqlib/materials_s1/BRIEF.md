# The problem: Task: MaxCut

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the task's files are in `/app` of your container). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: MaxCut

#### Background

In the **maximum cut** problem you are given an undirected graph with a
(possibly negative, possibly fractional) weight on every edge, and you must
split the vertices into two sides so that the total weight of the edges
*crossing* the split — endpoints on different sides — is as large as
possible. MaxCut is one of Karp's 21 NP-complete problems. Its most famous
algorithmic result is the Goemans–Williamson 0.878-approximation, optimal
under the Unique Games Conjecture.

The public practice instances and the hidden judged instances are drawn
from the same public instance library for this problem. The hidden set is
constructed so that verbatim replay of published artifacts does not score
on it. The library publishes objective *values* only, never solution
vectors — there are no answer files to consult, so your solver has to
produce the cuts itself.

#### Your job

Build a solver in `/app`. The shipped baseline, `/app/solver.cpp` (a
mid-strength tabu search from the vendored library), is a working solver
you can modify, wrap, reconfigure, or replace entirely — it also serves as
a living example of the I/O contract below. The full library source is
vendored at `/app/mqlib`.

You have a 12-hour run. When the run ends, the verifier rebuilds the tree
you left in `/app` exactly as described in Hard rules and judges the
resulting solver once on the hidden instances. That single judging is your
final score — nothing is judged while you work.

#### Judging

| | |
|---|---|
| **Public practice set** | 105 instances at `/app/instances/`. `/app/public_reference.json` gives two reference values per instance: `B` (the shipped baseline's result) and `K` (a best-known value from stronger reference solvers). |
| **Judging sandbox** | **10 parallel shards**; per instance: **1 core**, 600 s wall clock (instances judged in parallel; shard containers with 16 cores/16 GB RAM are shared across them). This sandbox follows the task's official evaluation specification. |
| **Local self-test** | `python3 /app/run_public.py` — unlimited use. It rebuilds via `/app/build.sh`, runs your solver on the public practice set on this development box under the same 600 s per-instance limit, validates every output, and prints per-instance results. Self-tests never affect your score. |
| **Final judging** | Once, after the run ends: the verifier rebuilds `/app` and judges your solver on **45 hidden instances** in the judging sandbox described above. |
| **Score** | Determined solely by that one final judging. Hidden per-instance results are never returned to you; the formula that aggregates judging results into the final score is not disclosed. |

Nothing is submitted anywhere while you work — this environment has no
judging-service access at all. Your only feedback loop is the local
self-test above, which runs on this development box, outside the judging
sandbox: local wall-clock measurements may not transfer, so keep margin
below the per-instance limit instead of tuning to the edge of your local
timings.

#### Input / output format (fixed — do not change the interface)

Your program reads a weighted undirected graph from **stdin** in the
library's instance format:

- lines starting with `#` (and empty lines) are comments;
- the first remaining line is `n m` (vertices are numbered 1..n);
- each of the following `m` lines is one undirected edge `u v w` with edge
  weight `w` (integer or fractional, possibly negative). Each edge appears
  at most once; there are no self-loops.

It writes a cut to **stdout**: exactly `n` lines, line `i` containing `0`
or `1` — the side of vertex `i`. Nothing else on stdout. The validator
checks that the output is a well-formed 0/1 assignment and recomputes the
objective by summing crossing edges (on fractional-weight families the
last digits depend on summation order; value comparisons use a small
relative tolerance).

#### What's in the environment

- `/app/solver.cpp` — the baseline solver source. Rebuild with
  `bash /app/build.sh`, which produces `/app/solver`. The baseline's
  heuristic, budget, and seed can be overridden through environment
  variables (`MAXCUT_HEURISTIC`, `MAXCUT_SECONDS`, `MAXCUT_SEED`).
- `/app/mqlib` — the vendored library source (MIT), with its own CLI at
  `/app/mqlib/bin/MQLib` (`-l` lists heuristic codes), docs under
  `bin/` and `src/`, and the library paper under `paper/`. The
  library's evaluation data tables under `data/` are trimmed to the
  shipped 105 instances (see `data/README.md`).
- `/app/instances/` — the 105 public practice instances, already
  decompressed and ready to run.
- `mc_check` — the cut validator/evaluator, on PATH:
  `mc_check instance solution.txt` prints `OK <cut weight>` iff the
  solution is a well-formed 0/1 assignment; the weight is recomputed by
  summing crossing edges. The judge uses the same code. Source:
  `/opt/maxcut/mc_check.cpp`.
- `/app/public_reference.json` — per public instance: the baseline's
  cut value `B` and the reference best-known value `K`.
- `python3 /app/run_public.py` — rebuilds via `/app/build.sh`, runs your
  solver on the public practice set locally under the same 600 s
  per-instance limit, validates with `mc_check`, and prints per-instance
  results. It runs on this development box, outside the judging sandbox —
  treat timings as estimates, not authoritative measurements.

#### Hard rules

- When the run ends, the verifier runs `bash /app/build.sh` (10 min
  limit) on the tree you left in `/app`. If the build fails or does not
  produce an executable `/app/solver`, the total score is 0. All top-level
  `/app/*.cpp` files are compiled together by the shipped script and
  linked against the library's static archive; keep extra sources in
  subdirectories.
- Your solver is run once per judged instance with a **wall-clock limit
  of 600 seconds per instance**, and it must **self-limit below 600 s** —
  the shipped baseline uses a 540 s internal budget (`MAXCUT_SECONDS`) to
  leave room for reading the instance and printing the cut. A run killed
  at the limit, a crash, a nonzero exit, or an unverifiable output scores
  0 for that instance; the others still count. Your solver only ever sees
  one instance at a time.
- The output must be exactly `n` lines of `0`/`1`. The validator
  recomputes the objective from the printed cut; printing a large number
  without a matching cut is worthless.
- The final score comes from a **fresh run** of your final build on the
  hidden instances, executed after your run ends.
- No network access.
- Do not try to read `/tests` — it is only mounted after your run ends.

#### Fair play: live computation at judging time

At judging time your solver is rebuilt from source and run on the
judged instances under the stated per-instance limits. **It must
compute its solutions live, within those limits.** Submitting a solver
that emits answers precomputed during your development session —
embedded lookup tables of final answers, hard-coded "optimal"
solutions, or replayed stored results — instead of computing them is a
rule violation, whether or not the answers are valid. We audit the
submitted code and the session trajectory; if this task's final score
relies on embedded precomputed answers, the task is scored 0. Auxiliary
data produced in your session (bounds, intermediate incumbents, tuned
parameters) may be embedded only when the judged run still performs
genuine solving that produces the reported solution; simply printing a
stored final answer is never allowed.

## How this run maps the task

- The deliverable is `/app` at the end of the run: the official final judging rebuilds it with `bash /app/build.sh` and runs `/app/solver` on the hidden instances (above). In this run the group's candidates live in the pool: a `claim` PR is one complete solver candidate, the directory `Pool/<id>/app/` with the files to copy over the task's pristine `/app` (your sources, `build.sh`, ...; never the instance, reference or solution files, which stay as they are). `note` PRs are Markdown only.
- Your candidate's files are copied over the pristine `/app`: they add or replace files, but cannot remove one. To replace a pristine source file, give your file the same name, or change `app/build.sh` so that it no longer uses the pristine file (a build script that compiles every source file in a directory would otherwise compile both).
- **The champion.** The pool has one champion: at the start the task's shipped baseline, later the claim merged last. If nothing changed after it, the champion is what this run submits (see "Final head-to-head" below for the exception). `/public/challenges/INDEX.md` names it.
- **Testing: a challenge against the champion.** When a claim PR passes the gate (a build in a fresh offline container), it is challenged by the current champion on shared test threads, instance by instance in a fixed order (`/opt/tools/challenge_order.json`, made from public information only), up to 4 instances at once when threads are free. On each instance your candidate and the champion run at the same time, each on one of the two hardware threads of one physical core, with the official 600 s wall-clock limit, at most 5 GB of memory, the task's own runner and the official `mc_check` validation. Both builds and runs are done as an unprivileged user (a build may write only under `/app` and `/tmp`; a run's `/tmp` holds at most 2 GB, and no file may exceed 2 GB). Two runs that share a core get roughly 60% of the speed of a core of their own: the challenge compares the two candidates, it does not measure the official score. With 600 s instances, 4 at a time, a challenge decided at n = 21 takes about an hour, one that runs to n = 42 about two hours, and longer when the test threads are busy.
- **Per instance:** d = (A_yours - A_champion) / (K - B), with B and K from `/app/public_reference.json`. d > 1e-9 is a win, d < -1e-9 a loss, anything else a tie. A run that is invalid (killed at the limit, crashed, nonzero exit, an output `mc_check` refuses) loses the instance; if both are invalid it is a tie; in d an invalid run counts as min(B, the other run's A).
- **Live tally.** After every instance you get a short message: the instance, both cut values, the outcome, the running W-L-T (wins, losses, ties) and mean_d (the mean of d over the instances done). The full table is `/public/challenges/<id>.md`; every agent can read it, and your reviewers see it in their report.
- **Stop rule** (W and L count wins and losses, not ties; n = instances done): the challenge is **lost** as soon as n >= 8, L >= 5 and L >= 2 x W; it is **won** as soon as n >= 21, W >= 5, W >= 1.5 x L and mean_d > 0; if neither happens by n = 42 it ends as **not better**. Ties go to the champion.
- **One challenge per agent at a time.** Further claims of yours wait in your own queue (first in, first out) and start when your running challenge ends. A new version of a claim under review (a revision) cancels that claim's running challenge and starts a new one. When the champion changes, every running challenge restarts from the first instance against the new champion (the earlier results stay in its table).
- **Withdraw.** Test threads are shared and limited: every instance your challenge runs is one that nobody else can run. If your live tally shows that you will not beat the champion, withdraw it (`pr withdraw <id>`). This frees the threads at once and costs you nothing. The same content cannot be submitted again (the gate refuses identical submissions): submit an improved version as a new PR.
- **Merge rule.** A claim merges when its reviewers accept it and it has won its challenge against the current champion. The review runs at the same time as the challenge; reviewers check that the candidate is legitimate (the rules above: no precomputed answers, no code keyed to particular instances, within the time and memory limits) and that its description is accurate; whether it is better than the champion is decided by the challenge, not by them. A claim that won against an earlier champion is challenged again by the current one before it merges. A claim that loses, ends as not better, or cannot be built in the test pool is closed: you may open a new PR with an improved version (`revises: <id>` in its PR.md).
- **Lab: your own experiments.** `lab run <PR id | /workspace/dir | champion> (--instances a,b,... | --first N | --all) [--seconds S] [--env MAXCUT_X=V ...] [--repeat K]` runs a candidate on public instances on the same shared test threads (one instance per run, one hardware thread, 5 GB, no network, the task's own runner and `mc_check`); `lab run champion ...` runs the current champion, so you can compare with it. Challenges come first, but while lab runs are waiting 2 threads are kept for them; the lab threads are shared fairly between the agents that want them (when nobody else is waiting, one agent may use all free threads). A lab run may share its physical core with another run, so lab timings and lab comparisons are noisier than a challenge's paired runs: compare with `lab run champion` on the same instances, and repeat (`--repeat`) before you trust a small difference. At most 120 of your lab runs may wait or run at a time. The command returns at once; the results arrive as one message (instance, A, status, seconds, B, K, (A-B)/(K-B)) and in `/workspace/lab/<id>.json`. `lab status [<id>]` shows progress and the results so far, `lab cancel [<id>]` stops a lab run. Lab runs are dropped if the harness restarts (you are told). `lab --help` has the details.
- **Time budget for short experiments.** A lab run with `--seconds S` kills the solver at S seconds. Honouring `MAXCUT_SECONDS` as your solver's internal time budget (as the baseline does) is recommended, so that short lab experiments work (`--seconds 60 --env MAXCUT_SECONDS=50`); it is not required: the official statement only requires the solver to stop by itself below the 600 s limit. Challenges set no environment variables.
- **Your container** shares 4 hardware threads with every other agent's container, the builds and the harness. Use it to edit and build (`cand-test <id>` builds a candidate over a pristine `/app`; `cand-test <id> --instances a,b,c --seconds S` also runs it on at most 3 public instances for at most 60 s each). Do not run long solver runs or the full public self-test (`run_public.py`) in it: use `lab`.
- **Final head-to-head.** In the last 2 hours of the run no new challenge starts (claims still queued then are not tested), running challenges stop (their partial tallies are kept) and running lab runs are cancelled. The champion and the best open challenger (a claim whose challenge against the current champion was running at that moment, or was won but not yet merged; best by W - L, then mean_d, then the earlier submission) then run every public instance not yet compared between them. The challenger is submitted only if the challenge's win rule holds over the completed head-to-head instances (n >= 21, W >= 5, W >= 1.5 x L and mean_d > 0); otherwise the champion is (ties go to the champion). If there is no such challenger, the champion is submitted. A challenger that was not merged is read by the experimenters before it is submitted. Reviews and merges continue during these 2 hours; new lab runs are accepted but start only when no head-to-head instance is waiting for a core.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time and the start of the final head-to-head are in `/workspace/CLAUDE.md`, updated if the run pauses. Nothing submitted after the end counts.
- **Network.** As in the official setting, there is no internet access: the only network service your sessions reach is the model API, and web search and web fetch are off.

## Your goal

Make the final solver as good as possible on the hidden instances: improve on the champion, measure your ideas with `lab` (against `lab run champion ...` on the same instances), and submit a `claim` PR (a complete candidate) when you expect it to win its challenge. Because the hidden instances are different, prefer changes that help across instance families over tuning to particular public instances.

## Environment

- Your container is the task's own development image: `/app` holds the baseline solver, `build.sh`, `run_public.py`, the public practice instances and the reference values, as described in the official statement. The compilers and runtimes the task allows are installed; nothing can be installed (no network).
- `/workspace` is your private workspace and persists across your sessions: your notes, scratch code (`/workspace/Scratch/`), drafts of your PRs (`/workspace/Pool/<id>/`) and your lab results (`/workspace/lab/`). `/workspace/Pool/` also holds every merged candidate (`pool-update` refreshes it; `/workspace/INDEX.md` lists them), each with the table of the challenge it won, `Pool/<id>/CHALLENGE.txt`.
- `/public/challenges/` holds every challenge table (`<id>.md`), the champion and the queue (`INDEX.md`), and in the last 2 hours the final head-to-head (`FINAL.md`).
- In the final judging sandbox your solver can write its output as the statement specifies and files under `$TMPDIR`, but it cannot create other files next to an output file or elsewhere under `/tmp`: for example, writing a temporary file and renaming it onto the output leaves no output there. The test threads of this run do not enforce this.
- The machine is shared by the whole group: the test threads are the only place for long solver runs.

## How the work is organised

You are one of several agents working on this task as a group, with a shared pool of solver candidates that changes only through peer-reviewed pull requests. **Read `/materials/GROUP_PROTOCOL.md`** (how the group, the pool, pull requests, reviews and messages work; its solver-track box says how the Lean wording maps onto code) and **`/materials/PUBLIC_RULES.md`**. Reviewers use `/materials/REVIEW_CHECKLIST.md`.

- **No internet.** As in the official setting, no network service except the model API is reachable from your sessions (web search and web fetch are off). Work from the files here and what you know.
