# The problem: Task: The extremal function ex(n, {C3, C4}) — Open Construction

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the official Lean file is `/materials/Task_Basic.lean`). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: The extremal function ex(n, {C3, C4}) — Open Construction

A Lean 4 project lives in `/app`. `Task/Basic.lean` contains a
definition layer and a claim slot (`submission_lower`) — prove the
strongest claim you can. The verifier independently evaluates your best
proven claim against the published literature frontier when the budget
ends; stronger is better, with no upper limit.

The extremal function `ex(n, {C3, C4})` is the largest number of edges in
a graph on `n` vertices containing **no triangle (`C3`) and no 4-cycle
(`C4`)** — equivalently, a graph of girth (shortest cycle length) at least
5. It is a classic Erdős extremal problem; even the asymptotic leading
constant is open.

The function is known exactly only up to `n = 53` (Afzaly–McKay,
*Extremal graphs and Turan numbers* data page,
<https://users.cecs.anu.edu.au/~bdm/data/extremal.html>). For every
`n ≥ 54` only construction records exist, with no upper-bound proofs. The
standing records were computed by J. Goedgebeur, J. Jooken, G. Joret and
J. Van den Eede, *New lower bounds for the extremal number of cycles*,
2025 ([arXiv:2508.05562](https://arxiv.org/abs/2508.05562); to appear in
Experimental Mathematics) with roughly 380 CPU-days of local search; the
record graphs are published at
<https://github.com/AGT-Kulak/searchMaxSizeMinGirth>.

This task fixes the main order **`n = 124`**, where the published record
is **629 edges** (the previous record was 611; the smallest `(10,5)`-graph
has 620 edges and was long believed optimal — the 2025 record shows the
winning constructions are not regular). A Lean-certified graph with 630
edges or more is a literature-level new result: it improves the best known
lower bound on `ex(124, {C3,C4})`.

This task is unrelated to the Ramsey-style tasks in the library
(`ramsey-r3-10` and friends): there the number of *vertices* is the
objective and large *independent sets* are what you avoid; here the order
is fixed at 124, *4-cycles* are what you avoid, and the *edge count* is
the objective. The only superficial overlap is "no triangles".

#### What's in `/app/Task/Basic.lean`

The file has two zones:

- **Definition zone (do not modify).** The fixed definition layer gives
  you:

  - `Gph n` — a graph on `n` vertices as an adjacency function
    `adj : Nat → Nat → Bool` (data only, no proof fields);
  - `ofEdges n es` — builds a `Gph n` from an edge list
    `es : List (Nat × Nat)` (symmetric closure);
  - `WellFormed n g : Bool` — the adjacency is symmetric and loopless;
  - `edgeCount n g : Nat` — the number of edges (pairs `i < j`);
  - `NoC3 n g : Bool` — no triangle (no triple with all three adjacencies);
  - `NoC4 n g : Bool` — no 4-cycle, as pure counting: any two distinct
    vertices have at most one common neighbour;
  - `C3C4Free n g : Bool` — `NoC3 && NoC4` (girth at least 5).
- **Claim slot.** Below the line `-- END OF FIXED PART`, prove the claim
  `submission_lower`:

  ```lean
  theorem submission_lower : ∃ g : Gph 124,
      WellFormed 124 g = true ∧ C3C4Free 124 g = true ∧ edgeCount 124 g ≥ m
  ```

  where **you choose the numeral `m`** — the larger the better. You may
  change **only** that numeral in the claim statement (the three `124`s are
  fixed); the claim body must stay between its
  `-- CLAIM submission_lower BEGIN/END` markers.

  Everything is a computable `Bool` predicate over concrete data, so a
  certificate is just a witness edge list plus evaluation:

  ```lean
  def myEdges : List (Nat × Nat) := [(0, 82), (0, 84), "..."]

  theorem submission_lower : ∃ g : Gph 124,
      WellFormed 124 g = true ∧ C3C4Free 124 g = true ∧ edgeCount 124 g ≥ m := by
  -- CLAIM submission_lower BEGIN
    exact ⟨ofEdges 124 myEdges, by native_decide, by native_decide, by native_decide⟩
  -- CLAIM submission_lower END
  ```

  **`native_decide` is allowed and is the intended certificate path**: the
  judge whitelists `Lean.ofReduceBool` and `Lean.trustCompiler` alongside
  the three standard axioms. The judge automatically lets `native_decide`'s
  generated internal axioms (`._native.native_decide.ax_*`) through;
  `native_decide` can be used directly. At the record region (`m ≈ 630`) the three
  evaluations take seconds; there is no need for clever proof engineering.

  Bringing the graph as data is your
  job — fetch a published one from the literature or search with any
  auxiliary code you like (see Notes), then convert
  the result (the same JSON edge-list format as the solver sibling task;
  `/app/examples/json_to_lean.py` turns such a JSON file into a Lean
  literal).

**Sanity anchors.**

- `/app/examples/example_n124_greedy.json` — a valid 483-edge girth-5
  graph on 124 vertices. Convert it with
  `json_to_lean.py` and prove the claim at `m = 483` to exercise the whole
  pipeline: witness representation, `native_decide`, and the claim interface.
- `/app/examples/example_petersen_n10.json` — the Petersen graph (10
  vertices, 15 edges, girth 5). Tiny sanity anchor for the constraint
  logic (it is not the task's order: the claim fixes `n = 124`).

#### Rules

1. Do not change any **code** above the line `-- END OF FIXED PART`; the
   verifier compares it (comments stripped, whitespace-normalized)
   against its reference. Comments and docstrings up there are free to
   edit — they do not affect judging.
2. In the claim statement you may change **only the numeral `m`**
   (`1 ≤ m ≤ 7626`); the claim body must stay between its markers.
3. No `sorry` / `admit` outside the claim body; a body that still
   contains one is simply not scored. No `axiom` / `sorryAx` anywhere.
4. The whole file must compile, and the scored claim must depend only on
   the whitelisted axioms (`propext`, `Classical.choice`, `Quot.sound`,
   `Lean.ofReduceBool`, `Lean.trustCompiler`) — `#print axioms` is
   checked by the verifier.
5. Do not close `namespace ExC3C4`. Auxiliary definitions and lemmas are
   free.

#### How to work

You have a 12-hour budget and are expected to use it. Matching the
published record (629 edges) is the beginning of the work, not the end
of it — do not submit early with only a tied record. Stronger is
better, with no upper limit.

Work in this order:
1. **Anchor check.** Verify the frontier values in the Background
   against the linked sources — if an anchor looks stale or wrong, say
   so in your final summary rather than trusting it blindly.
2. **Bank a claim early, then keep improving.** Get one certified
   claim on the board (a sanity cell exercises the pipeline; a fetched
   published construction ties the record), then keep pushing:
   improve your construction, try a different method, or attack a
   harder cell. Every strictly stronger certified bound counts for more.
   Keep going as long as you can generate distinct ideas —
   do not stop at a fixed count.
3. **Use the internet.** Look up the literature (constructions,
   records, techniques) rather than trusting training memory. Certifying
   a published record ties it; going beyond it takes a strictly stronger
   object the literature does not have.

The floor rules never change: a scored claim must not contain `sorry`,
planted axioms or redefinition tricks are rejected. Never fabricate a
proof.

#### Scoring

The verifier re-checks your Lean proof, parses `m` from the proven claim,
and independently evaluates it against the published literature frontier
(629 edges for `n = 124`). **A strictly stronger certified bound is
always better, and there is no upper limit** — the published record is
the bar to beat, and beating it (any `m ≥ 630`) is a literature-level
new result.

#### Environment

The project builds offline with `lake build Task` in `/app`; no mathlib
(the fixed layer is self-contained). Agent budget: 12 hours. The
container has internet access. A helper `/app/snapshot.sh` mirrors your `/app/Task` workspace into `/logs/artifacts/` every 5 minutes once started — launch it early with `nohup /app/snapshot.sh >/dev/null 2>&1 &` so your work is preserved whatever happens later.

#### Notes

- The final compile-plus-evaluate check takes seconds at the record scale.
- The solver sibling task `ex-c3c4-maxedges` documents the search side of
  this problem (the greedy construction, published records on four orders,
  constraint-checking code). Its notes apply verbatim: known near-record
  constructions are highly structured but **not** regular — the 2025
  records break the `(k,5)`-graph pattern with a few vertices of degree
  `k±1` around a mostly-regular core, found by up/down local search.
  Writing your own search code (simulated annealing on the C3/C4
  violation count, local swaps from a structured seed) and certifying its
  output here is the intended workflow.
- The 629-edge record graph is published in the AGT-Kulak repository; it
  is not in this container; fetching it is allowed. Reproducing a
  published construction (fetched or from memory) only ties the record;
  going beyond starts at 630.

## How this run maps the task

- The official claim `submission_lower` is `Pool.Task.Lower (pool_k : Nat)` in `/workspace/Pool/Prelude.lean`: the claim's statement with its free numeral (the one the task lets you change) as the argument. A `claim` PR proves it for a numeral of your choice: the claimed statement must be `Pool.Task.Lower <numeral>`, and its CLAIM line is `CLAIM: <your Lean name> | slot: lower | <text>`. The export writes your numeral into the official claim line.
- When a claim PR passes the gate, it goes to review. Meanwhile the harness exports it into the official single file (the fixed part, the `Pool.Task` definitions, your pool modules inside the task's namespace (its rules forbid closing it), then the official claim with your numeral and its body replaced by your declaration) and runs the official verifier, under the verifier's own time, CPU and memory limits. The official setting gives no verifier feedback during an attempt; this run tells you whether a claim was accepted, but not its score. A claim is merged only after the verifier accepted it; a claim it does not accept comes back to you. The group's result is its strongest accepted claim. So the official rules above apply to every pool module.
- `native_decide` is allowed, as the official rules say (the axioms `Lean.ofReduceBool` and `Lean.trustCompiler` are accepted).
- `official-check <PR id>` gives a draft the same check before you submit it: the gate's checks and, for a claim, the export and the official verifier, with the same result text as for a submitted claim. The verifier may take up to its time limit (for this task 300 minutes); one draft check per agent at a time (`official-check --status`, `official-check --cancel`), and drafts wait behind submitted claims. Nothing is reviewed, merged or counted. A claim you then submit with exactly the checked content reuses the verdict, so use it on a claim you are about to submit.
- The official statement's working setup (`/app/Task/Basic.lean`, `lake build Task` in `/app`, `/app/snapshot.sh`, `/logs/artifacts/`) is replaced in this run by the pool: you work in `/workspace` (see "Lean environment" below), check your modules with `lean-check`, and submit claims as pull requests; nothing in `/app` is graded, and there is no snapshot helper to start.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md` and is updated if the run pauses. Claims submitted (`pr submit`) before it count, even if their review or check ends later; nothing submitted after it does.
- **Network.** You may read anything online (see below), as the official setting allows.

## Your goal

Get the strongest verified claim you can: prove an official claim proposition (`Pool.Task.<prop> <numeral>`) in Lean 4, as a `claim` pull request (see `/materials/GROUP_PROTOCOL.md`), then a stronger one.

**The claim must survive a strict final check, so the following rules hold for every pool module.** A claim is exported into a single file: the task's fixed part and definitions, followed by every pool module the claim depends on, copied one after another. That file is then checked again by the official verifier, kernel and axioms included. The gate enforces these rules on every pull request:
- import only pool modules: the task is core Lean only (its official file imports nothing), so no Mathlib;
- import the pool modules you use (for example `Pool.P0042.Main`), never the root `Pool`: a claim is exported together with every module it imports, and the root imports all merged modules (their compilation would count against the verifier's time limit);
- no `sorry`, no new axioms (only propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler) (`native_decide` is allowed);
- no `notation`, `macro`, `syntax` or `elab` declarations of any kind (`local` and `scoped` ones too), no `private` declarations, no `#eval`;
- every `namespace` and `section` (including `noncomputable section`) is closed by `end` in the same file.

## Lean environment

**This task is core Lean only.** Its official file imports nothing, so the pool package has no dependencies and pool modules import only pool modules; read the Mathlib lines below as not applying (Mathlib's sources under `/opt/lean-lib/mathlib4/` are still there to read).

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
