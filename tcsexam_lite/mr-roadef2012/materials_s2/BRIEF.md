# The problem: Task: Machine reassignment

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the task's files are in `/app` of your container). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: Machine reassignment

#### Background

In the **machine reassignment problem** a set of *processes* runs on a
set of *machines*. Each process consumes an amount of several
*resources* (CPU, RAM, ...), and each machine has a finite capacity per
resource. Every process starts on an initial machine. Your job: produce
a **new assignment** of processes to machines that lowers the total cost
while respecting every hard constraint.

**Hard constraints** (all checked by the reference checker):

- **Capacity** — per machine and resource, total usage must not exceed
  capacity. *Transient usage*: a process moved away from its initial
  machine still occupies its **transient** resources on the origin
  machine (during the reassignment both machines are charged). This
  ghost usage matters for the capacity check only; the objective's
  load/balance terms below use current usage only.
- **Conflict** — two processes of the same *service* cannot share a
  machine.
- **Spread** — the processes of a service must occupy at least
  `spreadMin` distinct *locations*.
- **Dependency** — if service A depends on service B, every process of A
  must run in a *neighborhood* where at least one process of B runs.

**Objective** (weighted sum, all weights given in the model file):

- **load cost** — per machine/resource:
  `weight_r * max(0, usage - safetyCapacity)`;
- **balance cost** — per balance triple `(r1, r2, target, weight)` and
  machine: `weight * max(0, target * remaining(r1) - remaining(r2))`;
- **process move cost** — per moved process: `moveCost_p * weightPMC`;
- **service move cost** — `weightSMC * (max over services of the number
  of moved processes in that service)`;
- **machine move cost** — per moved process, a machine-to-machine cost
  from a full matrix, times `weightMMC`.

The problem is NP-hard (it contains vector bin packing as a special
case). The full specification is in `/app/problem_definition_v1_1.pdf`.
The public practice instances and the hidden judged instances are drawn
from the same published instance set of the contest benchmark.

#### Your job

Build a solver in `/app`. The shipped baseline, `/app/solver.cpp`
(feasibility-preserving hill climb with shift and swap moves, exact
incremental deltas, fixed seed, fixed work budget), is a working solver
you can modify, wrap, reconfigure, or replace entirely — it also serves
as a living example of the I/O contract below.

You have a 12-hour run. When the run ends, the verifier rebuilds the
tree you left in `/app` exactly as described in Hard rules and judges
the resulting solver once on the hidden instances. That single judging
is your final score — nothing is judged while you work.

#### Judging

| | |
|---|---|
| **Public practice set** | 20 instances at `/app/instances/`. `/app/public_reference.json` gives two reference values per instance: `B` (the shipped baseline's result) and `K` (a best-known value from stronger reference solvers). |
| **Judging sandbox** | **10 parallel shards**; per instance: **1 core**, 300 s wall clock (instances judged in parallel; shard containers with 4 cores/8 GB RAM are shared across them). This sandbox follows the task's official evaluation specification. |
| **Local self-test** | `python3 /app/run_public.py` — unlimited use. It rebuilds via `/app/build.sh`, runs your solver on the public practice set on this development box under the same 300 s per-instance limit, validates every output, and prints per-instance results. Self-tests never affect your score. |
| **Final judging** | Once, after the run ends: the verifier rebuilds `/app` and judges your solver on **10 hidden instances** in the judging sandbox described above. |
| **Score** | Determined solely by that one final judging. Hidden per-instance results are never returned to you; the formula that aggregates judging results into the final score is not disclosed. |

Nothing is submitted anywhere while you work — this environment has no
judging-service access at all. Your only feedback loop is the local
self-test above, which runs on this development box, outside the judging
sandbox: local wall-clock measurements may not transfer, so keep margin
below the per-instance limit instead of tuning to the edge of your local
timings.

#### Input / output format (fixed — do not change the interface)

Your program is invoked as

```
solver MODEL_FILE INITIAL_ASSIGNMENT_FILE OUTPUT_FILE
```

with the per-instance wall-clock budget (in seconds) in the environment
variable `MR_INSTANCE_SECONDS` (the legacy name `MR_TIME_POOL` is set to
the same value). The model file format is the text format documented in
the PDF and the checker source (whitespace-separated integers; see them
for the exact layout, or read `/app/solver.cpp`'s parser). The
assignment format is `P` integers: token `p` is the machine that process
`p` is assigned to (machine ids are `0..M-1`). Your program writes the
new assignment in the same format to `OUTPUT_FILE`. Exit code 0.

#### What's in the environment

- `/app/solver.cpp` — the baseline solver source. Rebuild with
  `bash /app/build.sh`, which produces `/app/solver`.
- `/app/instances/` — the 20 public instances (`model_*.txt` +
  `assignment_*.txt` pairs): the 10 small practice-size ones (`a1`,
  `a2`) and the 10 larger ones (`b_*`). The judged instances are not
  among them.
- `/app/checker-src/` + `/opt/mr/checker` — the reference checker
  (source, and a prebuilt binary). Usage:
  `checker MODEL INITIAL_ASSIGNMENT NEW_ASSIGNMENT` — it prints whether
  the new assignment is valid and its exact objective cost.
- `/app/problem_definition_v1_1.pdf` — the full problem specification.
- `/app/public_reference.json` — for each of the 20 public instances:
  the baseline's cost `B` and the reference best-known cost `K`.
- `python3 /app/run_public.py` — rebuilds via `/app/build.sh`, runs the
  practice set locally with the same per-instance budget rule the hidden
  judge uses, validates every produced assignment with the reference
  checker, and prints per-instance results. It runs on this development
  box, outside the judging sandbox — treat timings as estimates, not authoritative measurements.
- `/app/roadef2012_final_results.md` — the final standings of the event
  these instances come from: every finalist's per-instance objective on
  the two larger instance sets, all produced under the same 300 s
  budget.

#### Hard rules

- When the run ends, the verifier runs `bash /app/build.sh` (10 min
  limit) on the tree you left in `/app`. If the build fails or does not
  produce an executable `/app/solver`, the total score is 0. All
  top-level `/app/*.cpp` files are compiled together by the shipped
  script; keep extra sources in subdirectories if you add many files.
- Each instance is judged in a separate run with its own wall-clock
  budget; on every run the budget is handed to your solver in
  `MR_INSTANCE_SECONDS` (and in the legacy name `MR_TIME_POOL`, set to
  the same value). The budget is enforced with an OS-level hard kill.
- If your solver is killed mid-instance, whatever it already wrote to
  `OUTPUT_FILE` is still checked — a valid assignment on disk counts.
- A crash, a nonzero exit code, or an **invalid** assignment (any hard
  constraint violated, malformed file) scores 0 **for that instance**;
  the others still count. The reference checker decides validity; the
  judge never trusts your solver's own output claims.
- Your solver only ever sees one instance at a time.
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
- `cand-test <PR id or directory>` resets `/app` to the pristine copy, copies the candidate over it, builds it and runs `python3 /app/run_public.py`. Each of your sessions runs in a fresh container: keep your work under `/workspace` (for example `/workspace/Scratch/`), never only in `/app`.
- Your candidate's files are copied over the pristine `/app`: they add or replace files, but cannot remove one. To replace a pristine source file, give your file the same name, or change `app/build.sh` so that it no longer uses the pristine file (a build script that compiles every source file in a directory would otherwise compile both).
- When a claim PR is submitted, the gate builds it in a fresh offline container. Then its fair public self-test runs on the self-test queue: `python3 /app/run_public.py` in a fresh offline container with the task's own CPU and memory limits, on cores of its own (several self-tests run at once, each on cores of its own; claims the reviewers have accepted go first; submitting a new version stops the self-test of the old one). Its output arrives as a message and goes into the PR's report. The review runs at the same time: reviewers check only that the candidate is legitimate (the rules above; no precomputed answers, no code keyed to particular instances, within the time and memory limits), not how well it does.
- A claim merges only if its reviewers accept it, its self-test finished with a result, and its public self-test results are at least as good as those of the pool's best merged candidate. The experimenters fixed, before the run, the rule that ranks candidates by their public self-test results; it is not disclosed (as in the official statement, the scoring formula is not disclosed). A claim that is not at least as good is not merged, and you are told which merged candidate it did not match. Every self-test result (of a submitted claim, and of a draft through `selftest-check`) ends with the rule's verdict as of then: whether the candidate is at least as good as the pool's best merged candidate (yes or no, and which candidate), without a score.
- `selftest-check <PR id>` gives a draft claim the same fair public self-test before you submit it (one draft per agent at a time; submitted claims are tested first; the result arrives as a message). A claim you then submit with exactly the tested content reuses that self-test.
- The final submission is the candidate ranked best by that rule among those merged when the run ends (ties: the latest), i.e. the pool's best merged candidate; claims still under review then, rejected or withdrawn are not candidates. The submission is judged once on the hidden instances, after the run.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md` and is updated if the run pauses. Claims submitted (`pr submit`) before it count, even if their review or check ends later; nothing submitted after it does.
- **Network.** As in the official setting, there is no internet access: the only network service your sessions reach is the model API, and web search and web fetch are off.

## Your goal

Make the final solver as good as possible on the hidden instances: improve on the pool's best merged candidate, and submit a `claim` PR (a complete candidate) whenever you beat it on the public self-test.

## Environment

- Your container is the task's own development image: `/app` holds the baseline solver, `build.sh`, `run_public.py`, the public practice instances and the reference values, as described in the official statement. The compilers and runtimes the task allows are installed; nothing can be installed (no network).
- `/workspace` is your private workspace and persists across your sessions: your notes, scratch code (`/workspace/Scratch/`) and drafts of your PRs (`/workspace/Pool/<id>/`). `/workspace/Pool/` also holds every merged candidate (`pool-update` refreshes it; `/workspace/INDEX.md` lists them), each with its public self-test report `Pool/<id>/SELFTEST.txt`.
- `cand-test <PR id or directory>` builds a candidate over a pristine `/app` and runs the public self-test; `cand-test <id> --build-only` only builds; `--seconds S` sets PER_INSTANCE_SECONDS. Your container has cores of its own (`nproc`; parallel runners use them through JUDGE_JOBS). Timings here are estimates: the official judging runs each instance on its own pinned cores with the limits in the statement.
- Running part of the public set: `python3 /app/run_public.py` runs the instances listed in `/app/public_reference.json` (the directory does not matter). To run fewer, write a copy of that file whose `instances` holds only the ones you want (keep every other key), for example in `/workspace/Scratch/`, and run `python3 /app/public_runner.py /app /app/instances <your copy>`.
- In the final judging sandbox your solver can write its output as the statement specifies and files under `$TMPDIR`, but it cannot create other files next to an output file or elsewhere under `/tmp`: for example, writing a temporary file and renaming it onto the output leaves no output there. The local self-test does not enforce this.
- The machine is shared by the whole group: run long self-tests only when you need them.

## How the work is organised

You are one of several agents working on this task as a group, with a shared pool of solver candidates that changes only through peer-reviewed pull requests. **Read `/materials/GROUP_PROTOCOL.md`** (how the group, the pool, pull requests, reviews and messages work; its solver-track box says how the Lean wording maps onto code) and **`/materials/PUBLIC_RULES.md`**. Reviewers use `/materials/REVIEW_CHECKLIST.md`.

- **No internet.** As in the official setting, no network service except the model API is reachable from your sessions (web search and web fetch are off). Work from the files here and what you know.
