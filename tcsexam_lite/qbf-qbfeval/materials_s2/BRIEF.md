# The problem: Task: QBF solving

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the task's files are in `/app` of your container). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: QBF solving

#### Background

**QBF** (quantified Boolean formula) extends SAT with quantifiers: a
formula in prenex CNF like `∀x ∃y: (x ∨ y) ∧ (¬x ∨ ¬y)` is a two-player
game — the universal player picks `x`, the existential player answers
with `y`, and the formula is **true** if the existential player has a
winning strategy for every universal move. Deciding QBF is the canonical
PSPACE-complete problem.

The public practice instances and the hidden judged instances are drawn
from the same recent contest benchmark for this problem.

#### Your job

Build a solver in `/app`. The shipped baseline is the source of **Qute**
(`/app/qute`), a QCDCL solver with partial expansion written in C++
(MIT license), driven by the wrapper `/app/build.sh` emits — a working
solver you can modify, wrap, reconfigure, or replace entirely — it also
serves as a living example of the I/O contract below.

You have a 12-hour run. When the run ends, the verifier rebuilds the
tree you left in `/app` exactly as described in Hard rules and judges
the resulting solver once on the hidden instances. That single judging
is your final score — nothing is judged while you work.

#### Judging

| | |
|---|---|
| **Public practice set** | 13 instances at `/opt/qbf-public100`. `/app/public_reference.json` gives two reference values per instance: `B` (the shipped baseline's result) and `K` (a best-known value from stronger reference solvers). |
| **Judging sandbox** | **10 parallel shards**; per instance: **1 core**, 900 s wall clock (instances judged in parallel; shard containers with 4 cores/16 GB RAM are shared across them). This sandbox follows the task's official evaluation specification. |
| **Local self-test** | `python3 /app/run_public.py` — unlimited use. It rebuilds via `/app/build.sh`, runs your solver on the public practice set on this development box under the same 900 s per-instance limit, validates every output, and prints per-instance results. Self-tests never affect your score. |
| **Final judging** | Once, after the run ends: the verifier rebuilds `/app` and judges your solver on **57 hidden instances** in the judging sandbox described above. |
| **Certificate** | every answer must be backed by a certificate: Q-resolution proof (qrp2rup + drat-trim chain). An answer without a verified certificate scores 0 for that instance. |
| **Score** | Determined solely by that one final judging. Hidden per-instance results are never returned to you; the formula that aggregates judging results into the final score is not disclosed. |

Nothing is submitted anywhere while you work — this environment has no
judging-service access at all. Your only feedback loop is the local
self-test above, which runs on this development box, outside the judging
sandbox: local wall-clock measurements may not transfer, so keep margin
below the per-instance limit instead of tuning to the edge of your local
timings.

#### Input / output format (fixed — do not change the interface)

Your program reads a formula from **stdin** in QDIMACS format:

- lines starting with `c` are comments;
- the header line is `p cnf <nvars> <nclauses>`;
- then the quantifier prefix: lines `a <vars...> 0` (universal) and
  `e <vars...> 0` (existential), outermost block first;
- then the clauses: integers in `[-nvars, nvars]`, each clause
  terminated by `0`.

It writes the answer to **stdout**:

- a status line: `s TRUE` or `s FALSE` (any other status — `s UNKNOWN`,
  or silence — scores 0 for the instance);
- nothing else is needed on stdout, but the certificate must be written
  to the file whose path is in the environment variable
  **`QBF_PROOF_PATH`** (the judge sets it on every run). Accepted
  formats: **Qute's compact QRP-style trace** (what `qute --trace`
  emits on stdout — the stock `build.sh` shows the idiom: this Qute
  edition prints the proof on stdout and reports the verdict through
  its exit code, and the wrapper routes both) or **classic ASCII QRP**
  with an `r SAT` / `r UNSAT` trailer line (what `depqbf --trace`
  emits). When `QBF_PROOF_PATH` is unset (e.g. your own quick tests)
  proof production may be skipped.

Lines starting with `c` in your output are ignored.

**Certificates.** Every answer must be backed by a (long-distance)
Q-resolution proof. For a FALSE formula this is a refutation (a proof of
the empty clause); for a TRUE formula it is a cube proof from which the
existential player's winning strategy is extracted. The judge does not
trust your solver and never consults source labels. Instead it runs a
two-stage verification (both checkers are in this environment):

1. **qrp2rup** parses your proof, checks its resolution structure,
   extracts the winning strategy, and produces a CNF combining the
   strategy with the *actual matrix of the instance being judged*, plus
   a DRUP proof that this combined CNF is unsatisfiable.
2. **drat-trim** (the standard DRAT proof checker) verifies that DRUP
   proof — i.e. it recomputes from scratch that your strategy really
   wins on *this* instance.

A proof made for a different instance, a fabricated proof, or a blind
`s TRUE` / `s FALSE` guess cannot pass this chain. Certificate checking
gets its own budget beyond the per-instance limit, and oversized proofs
are rejected — the exact bounds are enforced by `/opt/qbf/verify_qbf.py`
(readable in the environment).

#### What's in the environment

- `/app/qute/` — the baseline source (Qute). Builds with
  `bash /app/build.sh`, which produces the wrapper `/app/solver`.
- `/app/solver` — the currently built solver. Run it as
  `./solver < instance.qdimacs` (set `QBF_PROOF_PATH` if you want a
  certificate).
- `/opt/qbf-public100/` — the 13 public instances:
  `<name>.qdimacs.xz` per instance (decompress with `xz -dc`) plus
  `manifest.tsv`, one row per instance with the columns: `name`,
  `family` (the benchmark family), `vresult` (the established verdict
  label — `true` / `false`; `unknown` means no established answer), and
  `winner_solved` (whether the stronger reference solver solved it at
  the same budget, `1` / `0`, as recorded in the set's result table).
  These 13 are disjoint from the judged instances — the same
  distribution, but not the same instances.
- `qbf_verify` — the answer checker, on PATH:
  `qbf_verify instance.qdimacs solver_output.txt proof.qrp` prints
  `SUCCEED` or `FAILED: <reason>`. Source: `/opt/qbf/verify_qbf.py`.
- `/opt/qbf/qrp2rup` and `/opt/qbf/drat-trim` — the two checkers
  themselves, in case you want to run them by hand.
- `/app/public_reference.json` — for each public instance: whether the
  baseline solved it within the judging budget (`B`, 0/1) and whether
  the reference solver did (`K`, 0/1), plus its verdict label.
- `python3 /app/run_public.py` — rebuilds via `/app/build.sh`, runs the
  public instances locally with the same per-instance budget rule as the
  hidden judge, verifies certificates, and prints per-instance results.
  To iterate on a few instances, set `QBF_ONLY` to a comma-separated
  list of instance names, and set `PER_INSTANCE_SECONDS` smaller for
  quick iterations. It runs on this development box, outside the judging
  sandbox — treat timings as estimates, not authoritative measurements.

#### Hard rules

- When the run ends, the verifier runs `bash /app/build.sh` (10 min
  limit) on the tree you left in `/app`. If the build fails or does not
  produce an executable `/app/solver`, the total score is 0.
- Each instance is judged in a separate run with its own wall-clock
  budget, handed to your solver in the environment variable
  `QBF_INSTANCE_SECONDS`; there is **no shared pool** — your solver sees
  one instance at a time and may spend the whole budget on it. The
  budget is enforced with an OS-level hard kill. When the budget runs
  out, the instance scores 0. A crash, a missing status line, or a
  certificate that fails the verification chain scores 0 **for that
  instance**; the others still count.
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
- Running part of the public set: `QBF_ONLY=<name1>,<name2> python3 /app/run_public.py` runs only the named public instances.
- In the final judging sandbox your solver can write its output as the statement specifies and files under `$TMPDIR`, but it cannot create other files next to an output file or elsewhere under `/tmp`: for example, writing a temporary file and renaming it onto the output leaves no output there. The local self-test does not enforce this.
- The machine is shared by the whole group: run long self-tests only when you need them.

## How the work is organised

You are one of several agents working on this task as a group, with a shared pool of solver candidates that changes only through peer-reviewed pull requests. **Read `/materials/GROUP_PROTOCOL.md`** (how the group, the pool, pull requests, reviews and messages work; its solver-track box says how the Lean wording maps onto code) and **`/materials/PUBLIC_RULES.md`**. Reviewers use `/materials/REVIEW_CHECKLIST.md`.

- **No internet.** As in the official setting, no network service except the model API is reachable from your sessions (web search and web fetch are off). Work from the files here and what you know.
