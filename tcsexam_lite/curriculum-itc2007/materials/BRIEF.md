# The problem: Task: Curriculum-based course timetabling

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the task's files are in `/app` of your container). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: Curriculum-based course timetabling

#### Background

The **curriculum-based course timetabling problem (CB-CTT)**: a
university publishes curricula (sets of courses that students of a
programme take together), and every course has a teacher, a number of
weekly lectures, a minimum number of days those lectures should spread
over, and a student count. Assign every lecture to a **room** and a
**period** (day × timeslot) of the week.

A timetable is **feasible** only if it violates none of the four hard
constraints:

- **Lectures**: every lecture of every course is scheduled (no missing, no
  extra lectures);
- **Conflicts**: no two lectures share a period if they have the same
  teacher or belong to the same curriculum;
- **Availability**: no lecture sits in a period declared unavailable for
  its course;
- **RoomOccupation**: no two lectures share a room in the same period.

Among feasible timetables, quality is the **soft-constraint penalty**
(lower is better):

- **RoomCapacity**: for each lecture, 1 point per student above the room's
  seat count;
- **MinimumWorkingDays**: 5 points per day below the course's minimum
  spread;
- **CurriculumCompactness**: 2 points per lecture of a curriculum that is
  isolated (no adjacent lecture of the same curriculum on the same day);
- **RoomStability**: 1 point per additional distinct room used by a
  course.

CB-CTT is NP-hard. The instances are real university data.

The public practice instances and the hidden judged instances are drawn
from the same public competition benchmark for this problem. The hidden
set is constructed so that verbatim replay of published artifacts does
not score on it.

#### Your job

Build a solver in `/app`. The shipped baseline is a working solver you can
modify, wrap, reconfigure, or replace entirely — it also serves as a
living example of the I/O contract below. It is a strong reference solver
for this problem (CPSolver, vendored under its LGPL-3 license, see
`/app/lgpl.txt`), with the wall-clock timeout replaced by a fixed
**iteration budget** (`Termination.MaxIters` in `/app/ctt.properties`)
and a fixed seed — that makes the baseline perfectly reproducible on any
machine.

You have a 12-hour run. When the run ends, the verifier rebuilds the tree
you left in `/app` exactly as described in Hard rules and judges the
resulting solver once on the hidden instances. That single judging is your
final score — nothing is judged while you work.

#### Judging

| | |
|---|---|
| **Public practice set** | 12 instances at `/app/instances/`. `/app/public_reference.json` gives two reference values per instance: `B` (the shipped baseline's result) and `K` (a best-known value from stronger reference solvers). |
| **Judging sandbox** | **10 parallel shards**; per instance: 1 core, 8 GB RAM, 240 s wall clock. This sandbox follows the task's official evaluation specification. |
| **Local self-test** | `python3 /app/run_public.py` — unlimited use. It rebuilds via `/app/build.sh`, runs your solver on the public practice set on this development box under the same 240 s per-instance limit, validates every output, and prints per-instance results. Self-tests never affect your score. |
| **Final judging** | Once, after the run ends: the verifier rebuilds `/app` and judges your solver on **6 hidden instances** in the judging sandbox described above. |
| **Score** | Determined solely by that one final judging. Hidden per-instance results are never returned to you; the formula that aggregates judging results into the final score is not disclosed. |

Nothing is submitted anywhere while you work — this environment has no
judging-service access at all. Your only feedback loop is the local
self-test above, which runs on this development box, outside the judging
sandbox: local wall-clock measurements may not transfer, so keep margin
below the per-instance limit instead of tuning to the edge of your local
timings.

#### Input / output format (fixed — do not change the interface)

Your program reads an instance from **stdin** in the `.ctt` text format:
a header (`Name:`, `Courses:`, `Rooms:`, `Days:`, `Periods_per_day:`,
`Curricula:`, `Constraints:`), then four sections `COURSES:`, `ROOMS:`,
`CURRICULA:`, `UNAVAILABILITY_CONSTRAINTS:`, then `END.` Each course line
is `<CourseID> <Teacher> <#Lectures> <MinWorkingDays> <#Students>`; each
room line is `<RoomID> <Capacity>`; each curriculum line is
`<CurriculumID> <#Courses> <MemberID> ...`; each constraint line is
`<CourseID> <Day> <Day_Period>`. Days and periods are 0-based.

Your program writes a timetable to **stdout**: exactly one line per
lecture, in any order:

```
<CourseID> <RoomID> <Day> <Day_Period>
```

Nothing else on stdout. A course with `L` lectures must appear on exactly
`L` lines. Validity = zero hard-constraint violations as recomputed by
the reference validator (feasibility), and the judge then recomputes the
soft penalty itself.

#### What's in the environment

- `/app/solver` — the currently built solver. Run it as
  `./solver < instance.ctt > my.out`.
- `/app/cpsolver-src`, `/app/lib`, `/app/ctt.properties` — the reference
  solver's sources, bundled jars, and configuration. Rebuild with
  `bash /app/build.sh`.
- `/opt/ctt/validator` — the **reference validator** (source
  `/opt/ctt/validator.cc`). Run `/opt/ctt/validator instance.ctt my.out`:
  it lists every violation and ends with the four hard-constraint counts
  and `Total Cost = <penalty>`. The judge uses this same binary.
- `/app/instances/` — the 12 public practice instances.
- `/app/itc2007_table.md` — per-instance table for the public practice
  instances: size, the baseline's penalty `B`, and the best-known
  penalty `K`.
- `/app/solutions/` — verified best-known timetables for four of the
  practice instances, in exactly the output format above (each re-checked
  with the reference validator: feasible, cost exactly `K`).
- `/app/public_reference.json` — per public instance: the baseline's
  penalty `B` and the reference best-known penalty `K`.
- `python3 /app/run_public.py` — rebuilds `/app`, runs your solver on the
  public practice set locally under the same 240 s per-instance limit,
  validates with the reference validator, and prints per-instance
  results. It runs on this development box, outside the judging sandbox —
  treat timings as estimates, not authoritative measurements.

#### Hard rules

- When the run ends, the verifier runs `bash /app/build.sh` (10 min limit)
  on the tree you left in `/app`. If the build fails or does not produce an
  executable `/app/solver`, the total score is 0.
- Your solver gets a **hard per-instance wall-clock limit of 240 seconds**
  on every judged instance (the limit is handed to your solver in the
  environment variable `CTT_TIME_LIMIT`, in seconds). The limit is
  enforced with an OS-level hard kill; an instance that hits the limit
  scores 0 **for that instance**, and the remaining instances are
  unaffected.
- Your solver only ever sees one instance at a time.
- An infeasible timetable (any hard-constraint violation), malformed
  output, a crash, a nonzero exit code, or no output at all scores 0 **for
  that instance**; the others still count.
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
- Running part of the public set: `python3 /app/run_public.py` always runs the whole public set. To run fewer instances, read `/app/run_public.py`: it runs the task's runner on a directory of instances, which you can point at a directory holding only the instances you want (copies or links).
- In the final judging sandbox your solver can write its output as the statement specifies and files under `$TMPDIR`, but it cannot create other files next to an output file or elsewhere under `/tmp`: for example, writing a temporary file and renaming it onto the output leaves no output there. The local self-test does not enforce this.
- The machine is shared by the whole group: run long self-tests only when you need them.

## How the work is organised

You are one of several agents working on this task as a group, with a shared pool of solver candidates that changes only through peer-reviewed pull requests. **Read `/materials/GROUP_PROTOCOL.md`** (how the group, the pool, pull requests, reviews and messages work; its solver-track box says how the Lean wording maps onto code) and **`/materials/PUBLIC_RULES.md`**. Reviewers use `/materials/REVIEW_CHECKLIST.md`.

- **No internet.** As in the official setting, no network service except the model API is reachable from your sessions (web search and web fetch are off). Work from the files here and what you know.
