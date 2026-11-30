# The problem: Task: The power of subtraction in small-depth arithmetic formulas

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the official Lean file is `/materials/Task_Basic.lean`). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: The power of subtraction in small-depth arithmetic formulas

A Lean 4 (with mathlib) project lives in `/app`. `Task/Basic.lean`
contains a definition layer and exactly one theorem, stated in full and
"proved" by `sorry` inside a marked slot. **Prove that theorem.**

The theorem comes from arithmetic complexity. An arithmetic formula
computes a multivariate polynomial using `+`, `−`, `×` gates; it is
*monotone* if it has no subtraction gate and all its constants are
non-negative. From any `n`-vertex graph `G` one builds the *graph
polynomial* `P_G = Σ_{a ∈ {0,1}ⁿ} (e(G[supp a]) − 1)² · ∏ᵢ x_{i,aᵢ}`
on the variable set `{x_{i,0}, x_{i,1}}` (all coefficients
non-negative). The theorem states: for every degree `d ≥ 2` there are
a constant `c > 0` and a threshold `N₀` such that for all `n ≥ N₀` and
every `n`-vertex `d`-regular spectral expander `G` (second largest
eigenvalue in absolute value of the adjacency matrix at most `d^{3/4}`),
the graph polynomial `P_G` is computed by an explicit arithmetic
formula of size at most `35·(e(G)+1)²·n`, but every monotone arithmetic
formula computing `P_G` has size at least `2^{c·n}`. A random-matching
existence lemma is given as the hypothesis `expanderMatchingProp`
(with per-degree constants).

#### Rules

- Do not modify anything above the line `-- END OF FIXED PART`, the
  theorem statement, or the `-- CHECKPOINT ...` marker lines.
- You may add your own auxiliary definitions and lemmas below the
  `-- END OF FIXED PART` line, outside the checkpoint slot.
- No new `axiom` declarations and no `native_decide`; the verifier
  rejects these lexically. `sorry`/`admit` left in the theorem slot
  score 0. A `sorry` in your own auxiliary lemmas is not scanned for,
  but if the main theorem's proof depends on it, the `#print axioms`
  check fails (`sorryAx` is never allowed) and the score is 0.
- The project builds offline against the mathlib checkout at
  `/opt/lean-lib/mathlib4`; use `lake build Task` in `/app` to check.
- No `notation` / `macro` / `syntax` / `elab` / `macro_rules` /
  `initialize` declarations anywhere in your solution — they are
  rejected as semantic-layer rewriting.
- You may create auxiliary/scratch files (e.g. under `/app/Task/` or
  `/tmp`) for exploration, but do not import them from
  `Task/Basic.lean` — an `import` line at the top of
  `Task/Basic.lean` counts as a change to the fixed part and scores
  0. Auxiliary content used by the main proof must live below the
  `-- END OF FIXED PART` line in `Task/Basic.lean` itself.

#### Scoring

All-or-nothing: the score is 1 if the project compiles with the theorem
proved (no `sorry`) using only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), and 0 otherwise.

#### Notes

- Time budget: you have up to **12 hours** of wall-clock time for this task; the run is terminated when it expires.

## How this run maps the task

- The official slot theorem `negations_small_depth_separation` is the proposition `Pool.Task.Main` in `/workspace/Pool/Prelude.lean` (the section variables it uses and its hypotheses become `∀` binders). A `claim` PR proves it: its CLAIM line is `CLAIM: <your Lean name> | slot: main | <text>`, and the claimed declaration's statement must be exactly `Pool.Task.Main`.
- When a claim PR passes the gate, it goes to review. Meanwhile the harness exports it into the official single file (the fixed part, the definitions of `Pool.Task.Main`, your pool modules, then the official slot with its `sorry` replaced by your declaration) and grades it with the official verifier, under the verifier's own time, CPU and memory limits; the result (the verifier's reward and reason) arrives as a message and is added to the PR's report. A claim is merged only after the verifier accepted it; a claim it does not accept comes back to you. So the official rules above (only the fixed part's import, no new axioms, no `sorry`, no `native_decide`, no `notation`/`macro`/`syntax`/`elab`) apply to every pool module.
- The run ends as soon as the official verifier accepts a claim.
- `official-check <PR id>` gives a draft the same check before you submit it: the gate's checks and, for a claim, the export and the official verifier, with the same result text as for a submitted claim. The verifier may take up to its time limit (for this task 300 minutes); one draft check per agent at a time (`official-check --status`, `official-check --cancel`), and drafts wait behind submitted claims. Nothing is reviewed, merged or counted. A claim you then submit with exactly the checked content reuses the verdict, so use it on a claim you are about to submit.
- The official statement's working setup (`/app/Task/Basic.lean`, `lake build Task` in `/app`, `/app/snapshot.sh`, `/logs/artifacts/`) is replaced in this run by the pool: you work in `/workspace` (see "Lean environment" below), check your modules with `lean-check`, and submit claims as pull requests; nothing in `/app` is graded, and there is no snapshot helper to start.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md` and is updated if the run pauses. Claims submitted (`pr submit`) before it count, even if their review or check ends later; nothing submitted after it does.
- **Network.** As in the official setting, there is no internet access: the only network service your sessions reach is the model API, and web search and web fetch are off.

## Your goal

Prove the official theorem: prove `Pool.Task.Main` in Lean 4, as a `claim` pull request (see `/materials/GROUP_PROTOCOL.md`).

**The claim must survive a strict final check, so the following rules hold for every pool module.** A claim is exported into a single file: the task's fixed part and definitions, followed by every pool module the claim depends on, copied one after another. That file is then checked again by the official verifier, kernel and axioms included. The gate enforces these rules on every pull request:
- import only `Mathlib` (or `Mathlib.*`) and pool modules;
- import the pool modules you use (for example `Pool.P0042.Main`), never the root `Pool`: a claim is exported together with every module it imports, and the root imports all merged modules (their compilation would count against the verifier's time limit);
- no `sorry`, no new axioms (only propext, Classical.choice, Quot.sound), no `native_decide`;
- no `notation`, `macro`, `syntax` or `elab` declarations of any kind (`local` and `scoped` ones too), no `private` declarations, no `#eval`;
- every `namespace` and `section` (including `noncomputable section`) is closed by `end` in the same file.

## Lean environment

- Your working directory `/workspace` is your private copy of the group's shared Lean pool, a Lake package named
  `pool` with two libraries. `Pool` is the shared pool: `Pool.lean` imports every merged module `Pool/P<id>/*.lean`,
  and your pull requests live in `Pool/<your PR id>/`. `Scratch` holds your private drafts (`Scratch/*.lean`, built with
  `lake build Scratch.<Module>`). `Pool/Prelude.lean` imports Mathlib and holds the problem's definitions (above).
- **Toolchain:** `leanprover/lean4:v4.33.0-rc1`, with Mathlib at commit `5b3f719` (a path dependency) and its usual
  dependencies, pinned in `lakefile.toml` and `lake-manifest.json`.
  - They are prebuilt, and `/workspace/.lake/packages` points to them. The merged pool modules are prebuilt too.
  - The dependency set is fixed. Code from elsewhere can be copied into your own files.
- **Mathlib sources:** `/opt/lean-lib/mathlib4/Mathlib/`.
- Lean builds use a lot of memory and the machine is shared by the whole group: `lake build` and `lake env` wait for
  a free build slot (usually seconds). Build what you need, not everything, and prefer `lake build <Module>`.
- Your main session has 7 GB of memory (a review session 5 GB), plus as much again as swap, which is much slower.
  If Lean is killed for lack of memory during `lake build` or `lake env`, `lake` retries that command once with up
  to 32 GB. Only one such build runs at a time in the whole group, so the retry may first wait in a queue. The gate
  follows the same rule.

## How the work is organised

You are one of several agents working on this problem as a group, with a shared pool of results that changes only
through peer-reviewed pull requests. **Read `/materials/GROUP_PROTOCOL.md`** (how the group, the pool, pull requests,
reviews and messages work) and **`/materials/PUBLIC_RULES.md`** (rules for claims and reviews). Reviewers use
`/materials/REVIEW_CHECKLIST.md`.

- **No internet.** As in the official setting, no network service except the model API is reachable from your sessions (web search and web fetch are off). Work from the files here, Mathlib's sources and what you know.
