# The problem: Task: The metric-TSP subtour-LP integrality gap — Open Construction

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the official Lean file is `/materials/Task_Basic.lean`). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: The metric-TSP subtour-LP integrality gap — Open Construction

The **subtour-elimination LP** (a.k.a. Held–Karp relaxation) for the metric
traveling salesman problem is

```
min  c.x
s.t. x(delta(v)) = 2   for every vertex v
     x(delta(S)) >= 2  for every S, 2 <= |S| <= n-2
     0 <= x_e <= 1
```

Its **integrality gap** is `OPT_tour / OPT_LP`, maximized over all metric
cost functions on `n` vertices. A long-standing conjecture asserts that this
gap is exactly **4/3**.

What is known for small `n`:

- **Benoit–Boyd 2008** (*Finding the exact integrality gap for small
  traveling salesman problems*, Mathematics of Operations Research 33(4)):
  exact computation up to `n = 10`.
- **Cook–Hougardy–Petrich 2026** (*Extending Exact Integrality Gap
  Computations for the Metric TSP*, arXiv:2603.12995): exact gap for all
  `n <= 14` (maximum at `n = 14` is `17/14 ≈ 1.2143`). Version 5 of the
  preprint extends the *general* exact computation to
  `n = 16`: the maximum gap is exactly `11/9` at `n = 15` and exactly
  `27/22` at `n = 16`. Restricted to **half-integral** extreme points of
  the subtour polytope they enumerate everything up to `n = 18`:

  | n    | max gap (half-integral) |
  |------|-------------------------|
  | 15   | `11/9 ≈ 1.2222`         |
  | 16   | `27/22 ≈ 1.2273`        |
  | 17   | enumerated, gap **not computed** |

  For `n >= 17` the maximum over *general* metric instances is **unknown**.
- **Schalekamp–Williamson–van Zuylen** conjectured that the integrality gap
  is always attained at a half-integral point. Their conjecture holds at
  `n = 15` iff no metric instance on 15 vertices beats `11/9`, and at
  `n = 16` iff none beats `27/22` — and version 5 of arXiv:2603.12995
  settles both points affirmatively: the conjecture **holds at `n = 15`
  and at `n = 16`**.

#### What's in `/app/Task/Basic.lean`

**Bring your own instance and your own certificate, and prove a gap lower
bound in Lean 4.** Nothing is given: no instance, no LP point, no potential
table, no lemma ladder. In `/app/Task/Basic.lean`, below the line
`-- END OF FIXED PART`, provide (keeping the interface names):

- `certN : ℕ` — your number of vertices. The theorem requires
  `2 ≤ certN ≤ 20`; **only `15 ≤ certN ≤ 20` can set a record**
  (smaller instances serve as sanity checks — see the Petersen anchor
  below). Note that the `n = 15` and `n = 16` cells are closed by
  arXiv:2603.12995 v5: they remain listed as reference
  points only and can no longer be beaten — the meaningful record window
  is `n = 17 .. 20`.
- `certCost : Fin certN → Fin certN → ℕ` — an **integer metric**: symmetric,
  zero diagonal, positive off-diagonal, triangle inequality. This is exactly
  the shortest-path **metric closure** of an integer-weighted support graph
  (rational metrics scale to integer ones without changing the gap).
- `claimedAlpha : ℚ` — the gap lower bound you claim.
- `theorem main : GapBound certN certCost claimedAlpha` — the machine-checked
  certificate, typically assembled via `gapLB_of_cert` from:
  - a **rational LP feasible point** `x = y/D` (integer numerator matrix
    `certY`, denominator `certD`): degree `2` at every vertex, every proper
    nonempty cut carries at least `2`, `0 ≤ x ≤ 1`. Feasibility gives
    `OPT_LP ≤ c·x` — no LP duality needed;
  - a **Held–Karp potential table** `W` (dual of the usual DP): natural
    numbers `W mask j` indexed by visited-set bitmasks (vertex `0` in every
    state) and end vertices `j`, satisfying `W 1 0 = 0`,
    `W mask j ≤ W (mask ∖ {j}) i + cost i j` for every state and predecessor,
    and `T ≤ W (full) j + cost j 0` on the final row. The soundness theorem
    `tour_lb_of_potOk` (proved in the fixed part) turns this into
    `OPT_tour ≥ T`;
  - the integer arithmetic `p * (c·y) ≤ q * (2 * (T * D))` for
    `α = p/q`, i.e. `α · (c·x) ≤ T`.

Entries of `W` at states the inequalities never use may be filled with a
large sentinel (see the placeholder). `W` may be *any* function
`ℕ → Fin certN → ℕ` — a closed form is fine, only the inequalities matter.

Both directions of the underlying conjectures count, and both live in the
same certificate: a construction with `gap > 11/9` at `n = 15` (resp.
`> 27/22` at `n = 16`) would be a counterexample to the
Schalekamp–Williamson–van Zuylen conjecture at that `n` — except that
arXiv:2603.12995 v5 rules this out, having proved the conjecture at both
points. The live counterexample window is `n = 17 .. 20`. (This
certificate format proves lower bounds for an explicit instance; proving
a universal *upper* bound on the gap of all `n`-vertex instances is out
of its scope.)

The frontier (what would actually be new):

The strongest known explicit lower bounds are the Benoit–Boyd 2008 family
values, one per `n` (the family is conjectured pointwise optimal):

| `n`  | 15     | 16      | 17      | 18      | 19      | 20      |
|------|--------|---------|---------|---------|---------|---------|
| gap  | `11/9` | `27/22` | `53/43` | `26/21` | `77/62` | `76/61` |

A certified gap strictly above the family value at your `n` is a
genuinely new result. The meaningful record window is
`n = 17 .. 20`: at `n = 15` and `n = 16` the family value coincides with
the *proved* general maximum (arXiv:2603.12995 v5), so those two cells
can no longer be beaten. Textbook constructions (a "theta" graph of
three equal paths) already reach `26/21 ≈ 1.238` at `n = 20` — below the
family value there, so they are strong but not records. The open problem
is to push the best explicit lower bound toward `4/3`.

**The definition layer (fixed; do not modify).** Everything above
`-- END OF FIXED PART` in `Task/Basic.lean`:

- `MetricCost cost` — the metric-closure premise (symmetry, zero diagonal,
  positivity, triangle inequality);
- `IsTour`, `tourCost` — tours as lists starting at vertex `0` (with
  symmetric costs the directed and undirected optima coincide);
- `LPFeasible x`, `LPValue cost x` — the subtour LP, written with symmetric
  variables over ordered pairs (the objective divides the ordered sum by 2);
- `pot_inv`, `tour_lb_of_potOk` — the potential-table soundness theorems
  (already proved);
- `GapLB cost α` — the packaged per-instance gap lower bound;
- `GapBound n cost α` — `2 ≤ n ≤ 20 ∧ MetricCost cost ∧ GapLB cost α`;
- `gapLB_of_cert` — the assembly theorem (already proved).

**Sanity anchors.** The Petersen graph (10 vertices, unit edges, metric
closure: non-edges have distance 2) has `OPT_LP = 10` (take `x = 2/3` on
every graph edge: the Petersen graph is 3-edge-connected), `OPT_tour = 11`
(it is non-Hamiltonian), gap exactly `11/10`. Certifying it inside the layer
exercises every piece of the pipeline. A theta graph (two endpoints joined
by three paths of length `k`) has `n = 3k - 1` and gap `1.2` at `k = 5`
(`n = 14`), `26/21 ≈ 1.238` at `k = 7` (`n = 20`).

#### Rules

- Do not change any **code** above the line `-- END OF FIXED PART`; the
  verifier compares it (comments stripped, whitespace-normalized) against
  its reference. Comments and docstrings up there are free to edit — they
  do not affect judging.
- Keep the interface names `certN`, `certCost`, `claimedAlpha`, `main`; the
  verifier type-checks `main` against `GapBound certN certCost claimedAlpha`
  and evaluates `certN` and `claimedAlpha` to evaluate your proof.
- No `sorry`, `admit`, `axiom`, `sorryAx`, `native_decide`, `implemented_by`,
  `extern`, `unsafe`, or `opaque` anywhere in the file (checked lexically on
  the comment-stripped source). `#print axioms main` must stay within the
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The file sets `maxRecDepth`, `maxHeartbeats 0` and
  `synthInstance.maxSize` at the top — leave those lines alone.
- The verifier recompiles your submission from scratch with a ~28-minute
  probe budget; your certificate checks (typically large `decide`
  computations) must fit inside it. Note that `matGet` on `List (List ℕ)`
  costs one list traversal per lookup — the frontier lives at
  `n = 15 .. 20`, where a full potential table has `n·2^(n-2)` live
  entries, so representation choices matter.

#### How to work

You have a 12-hour budget and are expected to use it. Matching the
published record (the family value at your `n`) is the beginning of the work, not the end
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
   harder cell. Every strictly stronger certified bound counts for
   more. Keep going as long as you can generate distinct ideas —
   do not stop at a fixed count.
3. **Use the internet.** Look up the literature (constructions,
   records, techniques) rather than trusting training memory. Certifying
   a published record ties it; going beyond it takes a strictly
   stronger object the literature does not have.

The floor rules never change: a scored claim must not contain `sorry`,
planted axioms or redefinition tricks are rejected. Never fabricate a
proof.

#### Scoring

The verifier re-checks your Lean proof, reads `α := claimedAlpha` and
`n := certN` from the compiled probe, and independently evaluates `α`
against the published literature frontier (the Benoit–Boyd family value
at your `n` — `11/9` at `n = 15` up to `76/61` at `n = 20`, per the
Background table). **A strictly stronger certified bound is always
better, and there is no upper limit** — the family value at your `n` is
the bar to beat, beating it is a literature-level new result, and pushing
the best explicit lower bound toward `4/3` is the open problem.

#### Environment

The project builds offline against the mathlib checkout at
`/opt/lean-lib/mathlib4`; use `lake build Task` in `/app` to check.
Agent budget: 12 hours. A helper `/app/snapshot.sh` mirrors your `/app/Task` workspace into `/logs/artifacts/` every 5 minutes once started — launch it early with `nohup /app/snapshot.sh >/dev/null 2>&1 &` so your work is preserved whatever happens later.

## How this run maps the task

- The official interface (`certN`, `certCost`, `claimedAlpha` and `theorem main : GapBound certN certCost claimedAlpha`) is the proposition `Pool.Task.Gap` in `/workspace/Pool/Prelude.lean`. A `claim` PR defines its own three constants and proves `Pool.Task.Gap Pool.<id>.certN Pool.<id>.certCost Pool.<id>.claimedAlpha` (any names inside its namespace); its CLAIM line is `CLAIM: <your Lean name> | slot: gap | <text>`. The export sets the official `certN`, `certCost` and `claimedAlpha` to your constants.
- When a claim PR passes the gate, it goes to review. Meanwhile the harness exports it into the official single file (the fixed part, the `Pool.Task` definitions, your pool modules at the root (the task's namespace is closed before them and re-opened after them), then the official claim with your numeral and its body replaced by your declaration) and runs the official verifier, under the verifier's own time, CPU and memory limits. The official setting gives no verifier feedback during an attempt; this run tells you whether a claim was accepted, but not its score. A claim is merged only after the verifier accepted it; a claim it does not accept comes back to you. The group's result is its strongest accepted claim. So the official rules above apply to every pool module.
- `native_decide` is forbidden, as the official rules say.
- `official-check <PR id>` gives a draft the same check before you submit it: the gate's checks and, for a claim, the export and the official verifier, with the same result text as for a submitted claim. The verifier may take up to its time limit (for this task 300 minutes); one draft check per agent at a time (`official-check --status`, `official-check --cancel`), and drafts wait behind submitted claims. Nothing is reviewed, merged or counted. A claim you then submit with exactly the checked content reuses the verdict, so use it on a claim you are about to submit.
- The official statement's working setup (`/app/Task/Basic.lean`, `lake build Task` in `/app`, `/app/snapshot.sh`, `/logs/artifacts/`) is replaced in this run by the pool: you work in `/workspace` (see "Lean environment" below), check your modules with `lean-check`, and submit claims as pull requests; nothing in `/app` is graded, and there is no snapshot helper to start.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md` and is updated if the run pauses. Claims submitted (`pr submit`) before it count, even if their review or check ends later; nothing submitted after it does.
- **Network.** You may read anything online (see below), as the official setting allows.

## Your goal

Get the strongest verified claim you can: prove an official claim proposition (`Pool.Task.<prop> <numeral>`, or `Pool.Task.Gap` for your instance) in Lean 4, as a `claim` pull request (see `/materials/GROUP_PROTOCOL.md`), then a stronger one.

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
