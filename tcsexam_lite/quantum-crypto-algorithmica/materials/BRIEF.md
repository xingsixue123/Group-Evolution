# The problem: Task: Quantum cryptography from algorithmic assumptions

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the official Lean file is `/materials/Task_Basic.lean`). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: Quantum cryptography from algorithmic assumptions

A Lean 4 (with mathlib) project lives in `/app`. `Task/Basic.lean`
contains a definition layer and exactly one theorem, stated in full and
"proved" by `sorry` inside a marked slot. **Prove that theorem.**

The theorem comes from pseudorandomness. The *Forrelation distribution*
`F_n` is a distribution over pairs of Boolean functions
`f, g : {±1}ⁿ → {±1}`: first `f` is sampled uniformly at random, and
then, independently for each input `x`, the value `g(x)` is `±1` with
bias `trnc(√(ε2ⁿ)·f̂(x))`, where `ε = 1/(100n)`, `f̂` is the Fourier
coefficient of `f`, and `trnc` truncates to `[−1,1]`. A well-known
consequence of the theorem is pseudorandomness against
`AC⁰[2^poly(n), O(1)]` circuits; the statement packaged here is the more
general bound: for `N = 2ⁿ` and any Boolean `C` on `2N` variables all of
whose `±1`-restrictions have level-2 Fourier mass
`L_{1,2} = ∑_{|S|=2} |Ĉ(S)|` at most `t`,

  |E_{(f,g)∼F_n}[C(tt f, tt g)] − E_{z uniform}[C(z)]| ≤ O(max(t,1)·log N/√N).

Two external facts are **packaged as hypotheses** (deep or textbook
results; your proof may assume them): a Gaussian-fooling theorem for
bounded level-2 Fourier mass (`gaussianFoolingProp`) and explicit Gaussian tail /
truncated-second-moment bounds (`gaussianTailProp`).

The single theorem you must prove:

`forrelation_pseudorandom` — there exists `K > 0` such that for every
`n ≥ 1`, every multilinear `C` on the `2N` variables that is `±1`-valued
on the cube, and every `t ≥ 0` bounding the level-2 Fourier mass of all
`±1`-restrictions of `C`, the displayed bound holds with constant `K`.

#### What's in `/app/Task/Basic.lean`

The file has two zones:

- **Definition zone (do not modify).** The ±1 sign embedding `sgnVal` and the
  Walsh characters `chi`; the truncation `trnc`; the parameter `epsF`
  (`ε = 1/(100n)`); the Fourier coefficient `fhat`, the Forrelation bias
  `biasF`, the product weight `forrWt`, and the expectation functionals
  `forrExp`/`unifExp`; multilinear maps `mlEval` with their level-2 Fourier
  mass `fourierMass2` and `±1`-restrictions `restr`; and the packaged
  propositions `gaussianFoolingProp` and `gaussianTailProp`.
- **Checkpoint zone.** The main theorem stated in full, with proof `sorry`.

#### Rules

Replace the `sorry` with a complete proof. The development must compile with
`lake build` and must not use `native_decide` or new `axiom`s (both are
rejected by a lexical scan). A `sorry`/`admit` left in your own auxiliary
lemmas also zeroes the score, because the `#print axioms` check on the main
theorem never allows `sorryAx`. Do not modify the definition zone or the
theorem statement — the grader extracts the statement textually; if you need
auxiliary lemmas, add them as separate declarations below the
`-- END OF FIXED PART` line in `Task/Basic.lean` itself.

No `notation` / `macro` / `syntax` / `elab` / `macro_rules` / `initialize`
declarations anywhere in your solution — they are rejected as semantic-layer
rewriting. You may create auxiliary/scratch files (e.g. under `/app/Task/`
or `/tmp`) for exploration, but do not import them from `Task/Basic.lean` —
an `import` line at the top of `Task/Basic.lean` counts as a change to the
fixed part and scores 0. Auxiliary content used by the main proof must live
below the `-- END OF FIXED PART` line in `Task/Basic.lean` itself.

#### Scoring

All-or-nothing: the score is 1 iff the development compiles with the main
theorem's slot free of `sorry`/`admit` and `#print axioms
ForrWalk.forrelation_pseudorandom` reports only the standard mathlib axioms
(`propext`, `Classical.choice`, `Quot.sound`); otherwise the score is 0.

#### Environment

Lean 4 toolchain per `/app/lean-toolchain` with a local mathlib4 checkout
(`/opt/lean-lib/mathlib4`, cache pre-fetched). Build with `cd /app && lake
build`. No network access.

## How this run maps the task

- The official slot theorem `forrelation_pseudorandom` is the proposition `Pool.Task.Main` in `/workspace/Pool/Prelude.lean` (the section variables it uses and its hypotheses become `∀` binders). A `claim` PR proves it: its CLAIM line is `CLAIM: <your Lean name> | slot: main | <text>`, and the claimed declaration's statement must be exactly `Pool.Task.Main`.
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
