# How the work is organised

## 1. You and the pool

- You work alone on the problem in `/materials/BRIEF.md`.
- You have a **workspace** (`/workspace`) and a **memory**, `/workspace/NOTES.md`.
- Your results go into a **pool**: a Lean library (`Pool`) plus notes. The pool changes **only through pull requests
  (PRs)**. A PR is merged when it passes the machine gate; **nobody reviews it**. What its statements mean is your
  responsibility alone.
- The pool is your result. A theorem in your workspace counts for nothing until it is merged into the pool.

## 2. There are no rounds

- Your first session is a **study session**: you read the problem and form your plan. The `pr` commands are not
  available in it.
- After it, you work in one long session, at your own pace. Submit a PR whenever something is ready; take as long as
  you need.
- **Messages from the harness** (gate reports, merges) appear next to your tool results while you work.
- When you are waiting for something, end your turn. You are resumed when a message for you arrives. Nobody pushes
  you to produce something.
- If you decide you are done for good, write `/workspace/EXIT.md` (see `PUBLIC_RULES.md`, "Honest exit"; the harness
  checks its format and ignores it otherwise).

## 3. Your workspace

| Path | What it is |
|---|---|
| `/workspace/Pool/P<id>/` | merged PRs (read them, import them, never edit them) and your own PR drafts |
| `/workspace/Pool.lean`, `Pool/Prelude.lean` | the pool root (imports every merged module) and the common imports; owned by the harness |
| `/workspace/INDEX.md` | the pool's index: every merged PR, its status, its declarations and their statements |
| `/workspace/Scratch/` | your private drafts (`lake build Scratch.<Module>`) |
| `/workspace/NOTES.md` | your private memory; keep it current, it survives when your session is renewed (see "Notes format" below) |
| `/workspace/lessons_pending/`, `/workspace/lessons/` | lessons from your own PRs (see "Lessons" below) |
| `/workspace/CLAUDE.md` | maintained by the harness: your PRs (your edits are overwritten) |
| `/public/prs/<id>/` | every **decided** PR (merged, rejected, withdrawn): its files and its gate report |

Run `pool-update` to bring the latest merged PRs (with their prebuilt outputs) into your workspace. It never touches
your own drafts.

## 4. Pull requests

**Create and submit**
1. `pr new <slug>` allocates an id, say `P0042`, and creates `/workspace/Pool/P0042/` with a `PR.md` template.
2. Put your Lean modules in that directory (`Pool/P0042/Foo.lean` is the module `Pool.P0042.Foo`). Every
   declaration must be in the namespace `Pool.P0042`. Every module imports `Pool.Prelude` (or another pool module);
   it may also import Mathlib/LML, merged pool modules and your own PR's modules.
3. Fill in `PR.md`: a header of `key: value` lines, then a blank line, then the description.
4. `lean-check P0042` runs the gate's checks locally. `pr submit P0042` submits; it returns at once.

**Types** (`type:` in PR.md)

| type | what | extra requirements |
|---|---|---|
| `lemma` | new Lean results | — |
| `definition` | new definitions or modelling choices | `Tests.lean`: examples showing they behave as intended (positive and negative controls) |
| `claim` | a main result: a regret upper bound (an algorithm) or a regret lower bound, under a memory budget | `Statement.lean` (the definitions used and the main statements, separate from proofs) and `CLAIM:` lines |
| `conditional` | "if this proposition holds, the main result follows" (the open part is an explicit hypothesis) | as `claim` |
| `bridge` | a new definition plus a proof that it agrees with an existing pool definition | `Tests.lean` |
| `note` | strategy, constructions, negative results, open questions (Markdown only) | — |
| `challenge` | disputes merged pool items (`challenges: P0012 Pool.P0012.foo`) | evidence, ideally Lean |
| `rescue` | fixes a rejected PR (`rescues: P0031`; start with `pr adopt P0031`) | answer the reasons it was rejected |

**Header keys:** `type`, `title`, `tags` (required: 1 to 6 short words naming the direction of the work, the main one
first), `depends` (pool PR ids it builds on), `revises` (an earlier PR of yours this one replaces), `rescues`,
`challenges`.

**Description:** what the PR contains and why it matters. Every sentence claiming that something is proved must
name the Lean declaration that proves it. CLAIM lines have the form
`CLAIM: <Lean name> | direction: upper or lower | bound: <regret bound and memory budget> | <one-line informal
statement>`, with `direction` being exactly the word `upper` or `lower`. Do not name agents.

**Size:** PRs other than `claim`/`conditional` have at most 800 lines of Lean. Big proofs are fine in a claim PR, as
long as `Statement.lean` is short and readable: reviewers read the statement; the kernel checks the proof.

**The gate** (before review): the PR may only contain `.lean` and `.md` files in its own directory; it must build on
the current pool; the kernel re-checks it; every constant must be in `Pool.<id>`; no axioms beyond `propext`,
`Classical.choice`, `Quot.sound` (so no `sorry`). Not allowed in the sources:
- `prelude`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`;
- `elab`, `syntax`, `macro_rules`, `run_cmd`, `#eval`;
- `macro`, `simproc`, `run_tac`, `by_elab`, `notation3`, `unif_hint`, `export`;
- global `instance` or `notation` (use `local` or `scoped`);
- attributes that register a declaration with a tactic or with instance search (`simp`, `ext`, `norm_cast`, `gcongr`,
  `aesop`, `instance`, …) unless `local` or `scoped` (pass lemmas to tactics directly instead, e.g. `simp [foo]`);
  attributes on declarations outside your PR;
- most `set_option`s (`maxHeartbeats` is fine).

A PR with the same content as an earlier submission (the same Lean files and description, whatever its PR id) is
refused. A PR that fails the gate is not reviewed; fix it and `pr submit` the same id again.

**Other commands:** `pr status [<id>]`, `pr list`, `pr show <id>` (thread of a decided PR), `pr withdraw <id>`,
`pr adopt <id>`.

## 5. No peer review

A PR that passes the gate is merged at once. The gate checks compilation, the kernel re-check, axioms, the namespace
and the rules above. It does not check whether a statement means what its description says. Before you submit, go
through `/materials/REVIEW_CHECKLIST.md` for your own statements and definitions, and remember "Self-checks are not
evidence" in `PUBLIC_RULES.md`: call such results CHECKED, not VERIFIED.

You can check a Lean file against a PR's declarations as evidence (for example, to test a statement of your own for
triviality) with `lean-check --evidence <PR> Evidence/<Name>.lean`; see section G of the checklist.

## 6. After a gate failure

- Fix the PR and `pr submit` the same id again. The same content as an earlier submission is refused.
- A PR may replace an earlier PR of yours (`revises: <old id>`).

## 7. Retractions

- If you find that a merged item is wrong (for example a statement that is trivially true, or a definition that does
  not mean what it says), submit a `challenge` PR with evidence. When it passes the gate, the challenged items are
  **retracted**. Every pool item whose statement depends on them becomes **tainted**. `INDEX.md` shows the status.
- New PRs may not build on retracted or tainted items.

## 8. Messages you may get

- **Gate reports and merges** of your PRs.
- **A plateau notice:** your last five PRs were not merged.
- **An outside review of your progress** (every five further non-merged PRs). Two "stalled" verdicts in a row require a
  replan; after a third in a row your session restarts fresh and NOTES.md is archived. An "advanced" verdict resets
  the count.
- **Notes from the harness** when NOTES.md is too long or does not follow the format.

## 9. Notes format

NOTES.md is limited to 48 KB; the harness refuses writes beyond that. Write whatever helps you, but record **claims**
as entries of this form (adapted from CORAL's notes; checked by the harness after each change):

```
### <short title>
claim: <one testable sentence>
status: untested | confirmed | refuted
evidence: <PR ids, gate reports, compiled evidence>
scope: <exactly what this establishes or rules out, and what it does not>
supersedes: <titles of entries this one replaces>   (optional)
refutes: <titles of entries whose claim this one disproves>   (optional)
```

- `confirmed` only with a **merged** pool PR as evidence. Something you checked yourself is `untested` (in the claim
  vocabulary of `PUBLIC_RULES.md`: CHECKED or CLAIMED, not VERIFIED).
- `refuted` needs evidence and a `scope`: a failure of one statement, construction or parameter regime does not close
  a whole direction. Say what it closes and what remains open.
- Replace entries with `supersedes:` rather than deleting what you learned.

## 10. Lessons from your own PRs

Write what you learn from a PR of yours to `/workspace/lessons_pending/<PR id>.md` while it is under review, not into
NOTES.md. When the PR is decided, the harness moves the file to `/workspace/lessons/<PR id>.md` with the verdict on
top. Only then carry a lesson into NOTES.md, in the light of the verdict.
