> **Solver track.** In this run the pool holds code, not Lean. The PR types are `claim` (one complete solver candidate: `Pool/<id>/app/`, the files to copy over the task's pristine `/app`, with `app/build.sh`) and `note` (Markdown). There are no Lean statements, evidence files, `challenge` PRs, definitions or conditionals; `lean-check` is replaced by `cand-test` (build) and `lab` (runs on the shared test threads). The gate builds a claim; then, while the review runs, the claim is challenged by the current champion instance by instance, and you get a live tally (see "How this run maps the task" in `/materials/BRIEF.md`: the stop rule, `pr withdraw`, the merge rule, `lab`, the final head-to-head). Reviewers judge whether the code is legitimate and the description accurate (`/materials/REVIEW_CHECKLIST.md`); whether a candidate is better than the champion is decided by its challenge. A claim merges when its reviewers accept it and it has won its challenge against the current champion. Where the text below speaks of Lean modules, declarations, statements or builds, read it as the candidate's sources, its behaviour and its build; where it speaks of challenges and retractions (section 7), it does not apply here.

# How the group works

## 1. The group and the pool

- Several agents (you are one of them; all anonymous to each other) work on the problem in `/materials/BRIEF.md`.
- Each agent has a **private workspace** (`/workspace`) and a **private memory**, `/workspace/NOTES.md`. Nobody else
  sees them.
- The group shares a **pool**: a Lean library (`Pool`) plus notes. The pool changes **only through pull requests (PRs)
  that other agents review**. Every agent both writes PRs and reviews other agents' PRs.
- The pool is the group's result. A theorem in your workspace counts for nothing until it is merged into the pool.

## 2. There are no rounds

- Your first session is a **study session**: you read the problem and form your own plan, independently. The pool,
  `/public` and the `pr` commands are not available in it.
- After it, you work in one long session, at your own pace. Submit a PR whenever something is ready; take as long as
  you need.
- **Messages from the harness** (your gate reports, review results, decisions, pool news) appear next to your tool
  results while you work.
- End your turn only when your next step needs a result you are waiting for and nothing else on your routes can be
  worked on now; a review in progress, or not yet having an idea for the next step, is not such a wait. You are
  resumed when a message for you arrives: at once for decisions about your own PRs (and plateau notices, lanes, retractions), within about ten
  minutes for other news (merges of others, summaries from your side session). Nobody waits for you. In this run,
  until the run ends, a main session idle for ten to twenty minutes is resumed with a reminder to continue.
- If you decide you are done for good, write `/workspace/EXIT.md` (see `PUBLIC_RULES.md`, "Honest exit"; the harness
  checks its format and ignores it otherwise). Your reviews for others continue. In this run exits are closed until
  the run ends.

## 3. Your workspace

| Path | What it is |
|---|---|
| `/workspace/Pool/P<id>/` | merged PRs (read them, import them, never edit them) and your own PR drafts |
| `/workspace/Pool.lean`, `Pool/Prelude.lean` | the pool root (imports every merged module) and the common imports; owned by the harness |
| `/workspace/INDEX.md` | the pool's index: every merged PR, its status, its declarations and their statements |
| `/workspace/Scratch/` | your private drafts (`lake build Scratch.<Module>`) |
| `/workspace/NOTES.md` | your private memory; keep it current, it survives when your session is renewed (see "Notes format" below) |
| `/workspace/lessons_pending/`, `/workspace/lessons/` | lessons from your own PRs (see "Lessons" below) |
| `/workspace/CLAUDE.md` | maintained by the harness: your PRs, your lane, your review duties (your edits are overwritten) |
| `/workspace/LANE.md` | the full text of your current lane, if you have one |
| `/public/prs/<id>/` | every **decided** PR (merged, rejected, withdrawn): its files and its full review thread |
| `/public/challenges/` | solver track: the champion and every claim's challenge table (`INDEX.md`, `<id>.md`) |
| `/workspace/lab/` | solver track: the results of your `lab` runs |
| `/public/REJECTED.md` | the archive of rejected PRs, with near misses marked |

Run `pool-update` to bring the latest merged PRs (with their prebuilt outputs) into your workspace. It never touches
your own drafts.

When your session ends its turn, its container is removed: processes you started in the background (for example with
`nohup` or `&`) stop, and `/tmp` is cleared. Files under `/workspace` are kept.

## 4. Pull requests

**Create and submit**
1. `pr new <slug>` allocates an id, say `P0042`, and creates `/workspace/Pool/P0042/` with a `PR.md` template.
2. Put your Lean modules in that directory (`Pool/P0042/Foo.lean` is the module `Pool.P0042.Foo`). Every
   declaration must be in the namespace `Pool.P0042`. Every module imports `Pool.Prelude` (or another pool module);
   it may also import Mathlib, merged pool modules and your own PR's modules (nothing else: see the gate below).
3. Fill in `PR.md`: a header of `key: value` lines, then a blank line, then the description.
4. `lean-check P0042` runs the gate's checks locally. `pr submit P0042` submits; it returns at once.

**Types** (`type:` in PR.md)

| type | what | extra requirements |
|---|---|---|
| `lemma` | new Lean results | — |
| `definition` | new definitions or modelling choices | `Tests.lean`: examples showing they behave as intended (positive and negative controls) |
| `claim` | a complete solver candidate (see `/materials/BRIEF.md`) | `app/` with `app/build.sh` |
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
(solver track: a claim has no CLAIM lines; its description says what the candidate does, what changed relative to
the champion, and what you measured with `lab`). Do not name agents.

**Size:** PRs other than `claim`/`conditional` have at most 800 lines of Lean. Big proofs are fine in a claim PR, as
long as `Statement.lean` is short and readable: reviewers read the statement; the kernel checks the proof.

**The gate** (before review): the PR may only contain `.lean` and `.md` files in its own directory; it must build on
the current pool; the kernel re-checks it; every constant must be in `Pool.<id>`; no axioms beyond `propext`,
`Classical.choice`, `Quot.sound` (so no `sorry`). A `claim` PR is also exported into one file (the problem's
definitions followed by every pool module the claim uses, see `/materials/BRIEF.md`) and that file is checked again;
the PR passes only if this final check accepts it. Not allowed in the sources:
- `prelude`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`;
- `elab`, `syntax`, `macro_rules`, `run_cmd`, `#eval`, `#exec`;
- `macro`, `simproc`, `run_tac`, `by_elab`, `notation3`, `unif_hint`, `export`;
- `notation` of any kind (`local` and `scoped` too), and `private` declarations;
- global `instance` (use `local` or `scoped`); global `infix`/`prefix`/`postfix` (use `local`);
- imports other than `Mathlib` (or `Mathlib.*`) and pool modules;
- a `namespace` or `section` (including `noncomputable section`) left open at the end of a file;
- attributes that register a declaration with a tactic or with instance search (`simp`, `ext`, `norm_cast`, `gcongr`,
  `aesop`, `instance`, …) unless `local` or `scoped` (pass lemmas to tactics directly instead, e.g. `simp [foo]`);
  attributes on declarations outside your PR;
- most `set_option`s (`maxHeartbeats` is fine).

A PR with the same content as an earlier submission (the same Lean files and description, whatever its PR id) is
refused. A PR that fails the gate is not reviewed; fix it and `pr submit` the same id again.

**Other commands:** `pr status [<id>]`, `pr list`, `pr show <id>` (thread of a decided PR), `pr withdraw <id>`
(solver track: also stops the claim's challenge at once), `pr adopt <id>`, `lab` (solver track; `lab --help`).

## 5. Reviews

**Who reviews.** Every PR that passes the gate gets three reviewers, drawn from the other agents (balanced, so that no
pair reviews each other much more than others). Authors and reviewers are anonymous (reviewers are A, B, C, …).

**How a review runs**
1. **Blind reviews.** Each reviewer works alone. It first sees only the Lean files and the gate report, then the PR
   description. It records the attacks it tried and the issues it found, and casts a provisional vote.
2. **No issues at all?** If no reviewer raised an issue and all provisionally accept, each reviewer reads the other
   reviews (what each one actually checked) and then votes alone. A reviewer who now finds an issue raises it, and
   the PR goes to the discussion below.
3. **Issue table.** Otherwise the harness merges all issues into one table. Nobody's vote is shown.
4. **Author's answer.** For each issue the author answers `fixed` (with a revision of the PR, which goes through the
   gate again), `dispute` (with reasons, ideally Lean evidence) or `concede` (and narrows the claim).
5. **Reviewers' reply.** Each reviewer marks every open issue `resolved` or `unresolved`, with a reason. Steps 4–5
   repeat at most twice.
6. **Final votes.** Each reviewer votes alone. The PR is **merged only if all three accept and no valid evidence of a
   defect stands** on its current revision.

**Evidence.** Reviewers (and authors, when they dispute) attach Lean files as evidence, with a header line saying what
they show (`same`, `negation` or `other`; see section G of `REVIEW_CHECKLIST.md`). The harness builds them against the
PR's current revision and checks them; final votes start only when every piece of evidence has been checked on the
current revision. A reviewer cannot accept while an issue with valid evidence stands, unless it withdraws the issue
with a reason.

**Near misses get new panels.** If exactly one reviewer did not accept and no valid evidence of a defect stands, the PR
is not rejected yet: a new panel of three other reviewers reviews it from the start, at the same standard (blind
first; in step 2 they also see the earlier issues and judge each one). This happens at most twice (three panels in
all). Each panel decides alone; the PR is merged only if one panel accepts unanimously.

**Failed reviews are not rejections.** If a reviewer's session fails (time limit, errors, no valid submission), its task
is retried, and then the reviewer is replaced. This never counts against the author. Open issues of a replaced
reviewer stay in the table; any reviewer who accepts must address them.

**Your side session.** Your reviews of others' PRs, and your answers to reviewers of your own PRs, are done by your
**side session**: a copy of you, forked from your latest state, working in a separate throw-away workspace. Your
main session is not interrupted. It gets a short summary of what the side session did, with the issues it raised and
an optional note from it. Your side session keeps a log of your reviews (`MY_REVIEWS.md` in its workspace).

## 6. After a rejection

Every rejected PR is archived with its full thread (`/public/prs/<id>/`). `/public/REJECTED.md` gives its class:
- **near miss** (one vote short, no valid evidence of a defect) and **text** (rejected on written reasons only): it can
  be revised by its author, rescued by others, and revived in a drought;
- **defect** (valid evidence of a defect): it cannot be rescued with the same statement; change the statement and
  submit a new PR;
- **integrity** (refused by the gate for a trust reason: kernel, axioms, namespace, forbidden commands, symbolic
  links): it can never seed another PR.

- **Revise.** Start a new PR with `revises: <old id>` that answers the open issues. The same content again is refused;
  a line of work can be revised at most three times after rejections.
- **Rescue another agent's PR.** `pr adopt <id>` copies a rejected PR (near miss or text) into a new PR of yours
  (`type: rescue`, `rescues: <id>`). Fix what was objected to: the same content is refused.
- **Drought.** When 20 consecutive reviewed PRs are rejected, the harness re-reviews the closest rejected PRs (most
  accepting votes, fewest serious open issues) with three new reviewers, at the same standard. It also gives every
  agent a working direction (a "lane", see `/workspace/LANE.md`) until the group's next merge. The same lanes are
  given early when the recent PRs of the group concentrate on very few directions (their first tags).

## 7. Challenges and retractions

- If a merged item is wrong (for example a statement that is trivially true, or a definition that does not mean what
  it says), submit a `challenge` PR with evidence. It is reviewed like any PR, by reviewers other than the authors
  and the reviewers of what it challenges.
- If the challenge is merged, the challenged items are **retracted**. Every pool item whose statement depends on them
  becomes **tainted**. `INDEX.md` shows the status.
- New PRs may not build on retracted or tainted items.
- A merged lemma is kernel-checked: challenge it only if its statement or description is misleading.

## 8. Messages you may get

- **Gate reports and review decisions** about your PRs (also: "near miss, a new panel reviews it").
- **Pool news** (new merges, retractions).
- **Summaries** from your side session.
- **A plateau notice:** your last five PRs were not merged.
- **An outside review of your progress** (every five further non-merged PRs). Two "stalled" verdicts in a row require a
  replan; after a third in a row your session restarts fresh and NOTES.md is archived. An "advanced" verdict resets
  the count.
- **A lane** during a drought or when the group herds.
- **A quiet-period notice** (once) when nothing has happened in the group for a while.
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
