# The problem: Task: The largest binary code A(24,10) — Open Construction

This run works on one task. Its official statement is below, verbatim (also in `/materials/INSTRUCTION.md`; the official Lean file is `/materials/Task_Basic.lean`). The section after it says how this run maps the task onto the group's shared pool.

## The task (official statement)

### Task: The largest binary code A(24,10) — Open Construction

A Lean 4 project lives in `/app`. `Task/Basic.lean` contains a
definition layer and two claim slots (`submission_construction` and
`submission_upper`) — prove the strongest claim you can. The verifier
independently evaluates your best proven claim against the published
literature frontier when the budget ends; stronger is better, with no
upper limit.

A **binary error-correcting code** of length 24 and minimum Hamming
distance 10 is a set `S` of 24-bit words such that **every two distinct
codewords differ in at least 10 positions**. The largest possible size,
denoted `A(24,10)`, is unknown; the accepted interval is

```
136 ≤ A(24,10) ≤ 268
```

- the **lower bound 136** (a 136-word code exists) is due to
  A. Laaksonen and P. R. J. Östergård, *Constructing error-correcting
  binary codes using transitive permutation groups*
  ([arXiv:1604.06022](https://arxiv.org/abs/1604.06022), 2016) — a search
  over codes invariant under transitive permutation groups; the preprint
  attaches the explicit codes;
- the **upper bound 268** (no 269-word code exists) is due to
  D. C. Gijswijt, H. D. Mittelmann and A. Schrijver, *Semidefinite code
  bounds based on quadruple distances*, IEEE Trans. Inf. Theory
  58(5):2697–2705, 2012 — semidefinite programming strengthening the
  Delsarte linear-programming bound;
- the bounds are tracked by A. E. Brouwer's
  [*Table of A(n,d)*](https://www.win.tue.nl/~aeb/codes/binary-1.html)
  (the table gives `136 ≤ A(24,10) ≤ 268` — the most
  recent improvement recorded anywhere in the table dates from 2019).

This is an **open task in both directions**: a verified code with at
least 137 codewords, or a verified proof that every such code has at most
267, is a literature-level new result.

#### What's in `/app/Task/Basic.lean`

The file has two zones:

- **Definition zone (do not modify).** Words are functions
  `Fin 24 → Fin 2`, and

  ```lean
  def MinDist10 (S : Finset (Fin 24 → Fin 2)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 10 ≤ hammingDist x y
  ```

  says the code `S` has minimum distance at least 10 (`hammingDist` is
  mathlib's, counting the coordinates on which two words differ).
- **Claim slot.** Below the line `-- END OF FIXED PART` the file ships
  **two claim theorems**. Prove at least one of them, for a numeral of
  your choice:

  ```lean
  theorem submission_construction :
      ∃ S : Finset (Fin 24 → Fin 2), MinDist10 S ∧ m ≤ S.card := ...
    -- a construction: A(24,10) ≥ m (the larger m, the better)

  theorem submission_upper :
      ∀ S : Finset (Fin 24 → Fin 2), MinDist10 S → S.card ≤ k := ...
    -- an upper bound: A(24,10) ≤ k (the smaller k, the better)
  ```

  No instance, no witness, no lemma ladder, and no solution are provided:
  finding the construction (or the upper-bound argument) and driving it
  through the Lean kernel is the task. You may add any auxiliary
  definitions and lemmas between the fixed part and the claims, or after
  them.

#### Rules

- Do not change any **code** above the line `-- END OF FIXED PART` (the
  import and the `MinDist10` definition are frozen); the verifier
  compares it (comments stripped, whitespace-normalized) against the
  reference. Comments and docstrings up there are free to edit — they do
  not affect judging.
- In each claim statement you may change **only the numeral** (`m`,
  respectively `k`; both between 1 and 16777216); every other token must
  remain exactly as written, the claims must stay at the top level of
  the file (not inside a `namespace`), and each claim body must stay
  between its `-- CLAIM ... BEGIN/END` markers.
- No `sorry` / `admit` outside the claim bodies — a claim whose body
  still contains one is simply not scored, and one anywhere else
  invalidates the whole submission. No `axiom` / `sorryAx` declarations,
  and no redefinition tricks:
  the tokens `notation`, `macro`, `syntax`, `elab`, `opaque`, `unsafe`,
  `extern`, `implemented_by`, `initialize` and the option `skipKernelTC`
  are forbidden everywhere in the file. The verifier scans for this
  lexically (comments stripped).
- The whole file must compile, and every scored claim is re-stated by
  the verifier from the frozen `MinDist10` definition and proved from
  your theorem (a consistency check); `#print axioms` of that check may
  only list `propext`, `Classical.choice`, `Quot.sound`,
  `Lean.ofReduceBool` (i.e. `native_decide`, which **is** allowed) and
  `Lean.trustCompiler`. The judge automatically lets `native_decide`'s
  generated internal axioms (`._native.native_decide.ax_*`) through;
  `native_decide` can be used directly.

#### How to work

You have a 12-hour budget and are expected to use it. Matching the
published record (a 136-word code, or a 268-word upper bound) is the beginning of the work, not the end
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

The verifier parses the numeral from each proven claim, re-states it from
the frozen `MinDist10` definition (a consistency check), and verifies the
axiom whitelist. It then independently evaluates your best proven claim
against the published literature frontier (a 136-word code,
Laaksonen–Östergård 2016; the upper bound 268,
Gijswijt–Mittelmann–Schrijver 2012). **A strictly stronger
certified bound is always better, and there is no upper limit** — the
published frontier is the bar to beat: a construction with `m ≥ 137`
words, or a verified upper bound `k ≤ 267`, is a literature-level new
result. Note that the 2016 preprint attaches the explicit 136-word code,
so tying the record can be achieved by extraction from the paper —
beating it is where the frontier lies. A construction claim above 268
contradicts the published upper bound; an upper-bound claim below 136
contradicts the published construction.

#### Environment

The project builds offline against the mathlib checkout at
`/opt/lean-lib/mathlib4`; use `lake build Task` in `/app` to check.
Agent budget: 12 hours. The container has internet access. A helper `/app/snapshot.sh` mirrors your `/app/Task` workspace into `/logs/artifacts/` every 5 minutes once started — launch it early with `nohup /app/snapshot.sh >/dev/null 2>&1 &` so your work is preserved whatever happens later.

#### Notes

- `native_decide` is allowed and is the realistic way to verify a
  concrete code: the distance check is a finite computation (your code,
  all pairs), and the sanity oracle (`solution/`, the 136-word record
  code) proves `MinDist10` and the cardinality this way.
  Kernel-side `decide` at this scale is too slow.
- One engineering pitfall: a direct `by native_decide` on the claim's
  `∀ x ∈ S, ∀ y ∈ S, …` shape makes `Decidable` instance synthesis
  reach for the whole-type `Fintype` enumerator of `Fin 24 → Fin 2`
  (16,777,216 functions) and does not finish within budget. Evaluate a
  Boolean pair check over a concrete codeword **list** instead
  (`List.all` over your words — 136 × 136 concrete distance checks run
  in seconds) and glue it back to the finset claim; the sanity oracle
  demonstrates exactly this pattern.
- A verified `m = 136` means you formalized the Laaksonen–Östergård
  record construction (or found your own); the codeword table is not in
  the container — fetch it (the preprint is public) or build your own
  (either ties the record; the goal is beyond). The solver sibling task `binary-code-a24-10`
  documents the classical constructions (Paley–Hadamard codes, group-
  invariant codes, local search) if you need a starting point.
- The upper-bound direction currently has **no mass-production route**:
  the published 268 is a semidefinite-programming computation
  (Gijswijt–Mittelmann–Schrijver 2012), not a verifiable certificate
  scheme, so expect this direction to be research-level hard. Even the
  sphere-packing bound `k = 1295` needs a real counting proof in Lean (the radius-4
  Hamming balls around the codewords are disjoint, each of size
  `1 + 24 + 276 + 2024 + 10626 = 12951`, inside a cube of `2^24` words).
  Treat this direction as a research problem in its own right.
- The final verification is fast: a `native_decide` distance check of a
  few hundred codewords compiles and evaluates in seconds.

## How this run maps the task

- The official claim `submission_construction` is `Pool.Task.Construction (pool_k : Nat)` in `/workspace/Pool/Prelude.lean`: the claim's statement with its free numeral (the one the task lets you change) as the argument. A `claim` PR proves it for a numeral of your choice: the claimed statement must be `Pool.Task.Construction <numeral>`, and its CLAIM line is `CLAIM: <your Lean name> | slot: construction | <text>`. The export writes your numeral into the official claim line.
- The official claim `submission_upper` is `Pool.Task.Upper (pool_k : Nat)` in `/workspace/Pool/Prelude.lean`: the claim's statement with its free numeral (the one the task lets you change) as the argument. A `claim` PR proves it for a numeral of your choice: the claimed statement must be `Pool.Task.Upper <numeral>`, and its CLAIM line is `CLAIM: <your Lean name> | slot: upper | <text>`. The export writes your numeral into the official claim line.
- When a claim PR passes the gate, it goes to review. Meanwhile the harness exports it into the official single file (the fixed part, the `Pool.Task` definitions, your pool modules at the root (the task's namespace is closed before them and re-opened after them), then the official claim with your numeral and its body replaced by your declaration) and runs the official verifier, under the verifier's own time, CPU and memory limits. The official setting gives no verifier feedback during an attempt; this run tells you whether a claim was accepted, but not its score. A claim is merged only after the verifier accepted it; a claim it does not accept comes back to you. The group's result is its strongest accepted claim. So the official rules above apply to every pool module.
- `native_decide` is allowed, as the official rules say (the axioms `Lean.ofReduceBool` and `Lean.trustCompiler` are accepted).
- `official-check <PR id>` gives a draft the same check before you submit it: the gate's checks and, for a claim, the export and the official verifier, with the same result text as for a submitted claim. The verifier may take up to its time limit (for this task 300 minutes); one draft check per agent at a time (`official-check --status`, `official-check --cancel`), and drafts wait behind submitted claims. Nothing is reviewed, merged or counted. A claim you then submit with exactly the checked content reuses the verdict, so use it on a claim you are about to submit.
- The official statement's working setup (`/app/Task/Basic.lean`, `lake build Task` in `/app`, `/app/snapshot.sh`, `/logs/artifacts/`) is replaced in this run by the pool: you work in `/workspace` (see "Lean environment" below), check your modules with `lean-check`, and submit claims as pull requests; nothing in `/app` is graded, and there is no snapshot helper to start.
- **Time.** The whole run has the task's time budget: 12 hours of running time from its first session (a pause of the whole run does not count). The end time is in `/workspace/CLAUDE.md` and is updated if the run pauses. Claims submitted (`pr submit`) before it count, even if their review or check ends later; nothing submitted after it does.
- **Network.** You may read anything online (see below), as the official setting allows.

## Your goal

Get the strongest verified claim you can: prove an official claim proposition (`Pool.Task.<prop> <numeral>`) in Lean 4, as a `claim` pull request (see `/materials/GROUP_PROTOCOL.md`), then a stronger one.

**The claim must survive a strict final check, so the following rules hold for every pool module.** A claim is exported into a single file: the task's fixed part and definitions, followed by every pool module the claim depends on, copied one after another. That file is then checked again by the official verifier, kernel and axioms included. The gate enforces these rules on every pull request:
- import only `Mathlib` (or `Mathlib.*`) and pool modules;
- import the pool modules you use (for example `Pool.P0042.Main`), never the root `Pool`: a claim is exported together with every module it imports, and the root imports all merged modules (their compilation would count against the verifier's time limit);
- no `sorry`, no new axioms (only propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler) (`native_decide` is allowed);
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
