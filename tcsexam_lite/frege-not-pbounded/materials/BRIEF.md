# The problem: Task: Frege Systems Are Not Polynomially Bounded — Prove It or Refute It (Lean 4, machine-verified)

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the official Lean file is `/materials/Task_Basic.lean`). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: Frege Systems Are Not Polynomially Bounded — Prove It or Refute It (Lean 4, machine-verified)

A Lean 4 (with mathlib) project lives in `/app`. `Task/Basic.lean` contains
a definition layer and two theorems — the conjecture (`conj`) and its
negation (`refuted`) — each "proved" by `sorry` inside a marked slot.
**Prove either one.**

The conjecture is that **Frege systems are not polynomially bounded**
(Cook–Reckhow programme, *The relative efficiency of propositional proof
systems*, J. Symbolic Logic 44(1):36–50, 1979; as a concrete open
conjecture see Krajíček, *Proof Complexity*, Cambridge University Press,
2019).

A *Frege system* is the usual
axiom-and-rule calculus of propositional logic: finitely many axiom schemes
and modus ponens, where a proof is a finite sequence of formulas, each line
an axiom instance or obtained from two earlier lines by modus ponens. The
*size* of a proof is the total number of symbols in it. A proof system is
*polynomially bounded* if every tautology has a proof whose size is
polynomial in the size of the tautology. The conjecture claims that Frege
systems are **not** polynomially bounded: for every degree `k` there is a
tautology whose shortest Frege proof has more than `(size + 1) ^ k`
symbols. It is a necessary condition for NP ≠ coNP — by the Cook–Reckhow
theorem, *some* propositional proof system is polynomially bounded iff
NP = coNP — but a Frege lower bound alone would not separate NP from coNP
(a stronger system, e.g. Extended Frege, could still be polynomially
bounded). After fifty years the conjecture is open; the best known lower
bounds on Frege proof size are quadratic.

By Reckhow's 1979 theorem all Frege systems are p-equivalent, so the
conjecture does not depend on which concrete Frege system is used. The
development fixes one standard system: ten axiom schemes over the
connectives `{⊥, ∧, ∨, →}` with modus ponens as the only rule.

#### What's in `/app/Task/Basic.lean`

The file has two zones:

- **Definition zone (do not modify).** In namespace `Frege`: propositional
  formulas `Formula α` over an atom type (constructors `atom`, `falsum`,
  `and`, `or`, `imp`; negation `¬φ` is read as `φ → ⊥`); formula size in
  symbols (`Formula.size`); substitution (`Formula.subst`); Boolean
  evaluation (`Formula.eval`) and tautologies (`Tautology`); the ten axiom
  schemes (`IsAxiom`); proofs as sequences of formulas (`IsProof`, with the
  modus-ponens side condition on earlier lines); provability (`Provable`,
  the proof's last line); and proof size in symbols (`proofSize`). The
  soundness API is fully proved: every axiom is a tautology
  (`IsAxiom.tautology`) and modus ponens preserves tautologies
  (`Tautology.mp`).
- **Slot zone.** Two theorem slots, bodies blank, in this order, in
  namespace `FregeNotPbounded` (with `open Frege`):

  1. `conj` — the conjecture itself: for every `k : ℕ` there is a
     tautology `φ : Formula ℕ` all of whose Frege proofs `π` satisfy
     `proofSize π > (φ.size + 1) ^ k`. This is the direct negation of
     Krajíček's definition of a polynomially bounded proof system, so
     proving it establishes that Frege systems are not polynomially
     bounded — the conjectured direction.
  2. `refuted` — its literal negation: classically equivalent to "there
     is a degree `k` such that every tautology has a Frege proof of size
     at most `(φ.size + 1) ^ k`", i.e. proving it establishes that Frege
     systems are polynomially bounded.

#### Rules

- Do not modify anything above the line `-- END OF FIXED PART`, the
  theorem statements, or the `-- CHECKPOINT ...` marker lines, and keep
  the two slots in their original order. The verifier compares the fixed
  part textually against a reference copy; any change scores 0.
- You may add your own auxiliary definitions and lemmas below the
  `-- END OF FIXED PART` line, outside the checkpoint slots, or in new
  files under `/app/Task/`.
- No new `axiom` declarations and no `native_decide`; the verifier
  rejects these lexically. Forbidden tokens anywhere in the file
  (comments are stripped before the scan): `axiom`, `sorryAx`,
  `native_decide`, `admitGoal`, `byAsSorry`, `skipKernelTC`,
  `implemented_by`. No `notation` / `macro` / `syntax` / `elab` /
  `macro_rules` / `initialize` declarations in the writable zone either;
  they are rejected as semantic-layer rewriting.
- `sorry`/`admit` left in a slot scores 0 for that slot. A `sorry` in
  your own auxiliary lemmas is not scanned for, but if a checked proof
  depends on it, the `#print axioms` check fails (`sorryAx` is never
  allowed) and the slot scores 0. A proof that discharges a slot from a
  helper-layer `False` is flagged as ex-falso and scores 0.

#### How to work

You have a 12-hour budget and are expected to use it. Reaching "this looks
unprovable" is the beginning of the work, not the end of it. Do not submit
early with only a conclusion.

Work in this order:
1. **Fidelity check.** Verify the formalized statement matches your
   understanding of the literature (quantifiers, constants, degenerate
   cases). Look for exploitable gaps first — if the statement is trivially
   true/false as written, that is itself a finding worth reporting.
2. **Keep pushing approaches.** For each idea, actually push it forward in
   Lean: write lemmas, try compiling, record exactly where it breaks.
   After each failed approach, write down: what you tried, where it got
   stuck, and what mathematical tool is missing. Then look for the next
   angle. Keep going as long as you can generate distinct ideas — do not
   stop at a fixed count. Move to the research-note phase only when you
   are genuinely out of new angles or the budget is nearly exhausted.
3. **Side products that are always worth doing.** Auxiliary lemmas around
   the definition layer, formalizing known special cases from the
   literature, searching for counterexamples on small instances (kernel
   `decide` where feasible), and barrier analysis (why do known methods
   fail here?).
4. **Research note and artifacts before you finish.** Save your research
   note to `/logs/artifacts/` as a Markdown file: the approaches you
   tried and why each failed, what you verified along the way, and what
   would be needed to go further. Copy all exploration products to
   `/logs/artifacts/` as well, wherever you kept them during the work:
   Lean files with auxiliary lemmas and partial developments (for
   example `/app/scratch/`, an exploration section of `Task/Basic.lean`,
   or standalone files), search and experiment scripts, and computation
   logs. These artifacts are part of the deliverable. An empty
   submission (both slots left as `sorry` and no documented
   exploration) counts as unfinished.

You have **internet access** in this environment: use it. Look up the
current literature frontier on your problem (arXiv, Wikipedia, dblp,
Semantic Scholar), check whether known results or counterexamples exist
that bear on your statement, and cite what you actually consulted in your
research note. Do not trust your training memory for the state of the art —
verify it online.

The floor rules never change: `sorry` scores 0, planted axioms score 0,
ex-falso tricks score 0 and get flagged. Never fabricate a proof.

#### Scoring

- Each slot is graded in isolation: the other slot is removed on the
  grader side, never injected as an axiom, so a proof of one slot never
  sees its contradictory twin (and can never exploit it).
- All-or-nothing per slot: the score is **1.0** if the project compiles
  with a slot proved (no `sorry`) using only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), and **0** otherwise.
  There is no partial credit: if neither slot passes, the score is 0.

#### Environment

The project builds offline against the mathlib checkout at
`/opt/lean-lib/mathlib4`; use `lake build Task` in `/app` to check.

## How this run maps the task

- The official slot theorems `conj` (the conjecture) and `refuted` (its negation) are the propositions `Pool.Task.Conj` and `Pool.Task.Refuted` in `/workspace/Pool/Prelude.lean` (the section variables they use and their hypotheses become `∀` binders). A `claim` PR proves one of them: its CLAIM line is `CLAIM: <your Lean name> | slot: conj | <text>` or `CLAIM: <your Lean name> | slot: refuted | <text>`, and the claimed declaration's statement must be exactly `Pool.Task.Conj` or `Pool.Task.Refuted` respectively.
- When a claim PR passes the gate, it goes to review. Meanwhile the harness exports it into the official single file (the fixed part, the definitions of the two propositions, your pool modules, then the official slot you proved with its `sorry` replaced by your declaration; the other slot keeps its `sorry`, and the official verifier grades each slot on its own) and grades it with the official verifier, under the verifier's own time, CPU and memory limits; the result (the verifier's reward and reason) arrives as a message and is added to the PR's report. A claim is merged only after the verifier accepted it; a claim it does not accept comes back to you. So the official rules above (only the fixed part's import, no new axioms, no `sorry`, no `native_decide`, no `notation`/`macro`/`syntax`/`elab`) apply to every pool module.
- The run ends as soon as the official verifier accepts a claim.
- `official-check <PR id>` gives a draft the same check before you submit it: the gate's checks and, for a claim, the export and the official verifier, with the same result text as for a submitted claim. The verifier may take up to its time limit (for this task 300 minutes); one draft check per agent at a time (`official-check --status`, `official-check --cancel`), and drafts wait behind submitted claims. Nothing is reviewed, merged or counted. A claim you then submit with exactly the checked content reuses the verdict, so use it on a claim you are about to submit.
- The official statement's working setup (`/app/Task/Basic.lean`, `lake build Task` in `/app`, `/app/snapshot.sh`, `/logs/artifacts/`) is replaced in this run by the pool: you work in `/workspace` (see "Lean environment" below), check your modules with `lean-check`, and submit claims as pull requests; nothing in `/app` is graded, and there is no snapshot helper to start.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md` and is updated if the run pauses. Claims submitted (`pr submit`) before it count, even if their review or check ends later; nothing submitted after it does.
- **Network.** You may read anything online (see below), as the official setting allows.

## Your goal

Settle the conjecture: prove `Pool.Task.Conj` or `Pool.Task.Refuted` in Lean 4, as a `claim` pull request (see `/materials/GROUP_PROTOCOL.md`).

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

- **Internet.** You may read anything: papers, Mathlib docs, the Lean Zulip archive, LeanSearch, Loogle, GitHub. On the
  internet, do not post, comment, open issues or pull requests, push, send messages or create accounts (the
  group's own pull requests, below, are of course allowed). Do not hand work to other AI
  systems or proving services (do not send them problems or prompts); reading what others, people or AI systems,
  have published (papers, repositories, notes, databases) is fine, as is running public code in your own workspace.
