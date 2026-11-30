# Review checklist

The kernel has already checked every proof in a PR that reaches you. What it cannot check is whether the
**statements and definitions mean what they should**. That is your job. Sections A–F are quoted from public projects
(sources and licenses at the end). Section G is ours.

## A. Statements (quoted from google-deepmind/formal-conjectures, `STATEMENTS.md`, Apache-2.0; lightly cut)

> Read every non-standard definition used by the statement. Search Mathlib, … and nearby files. Confirm names with
> `#check` and inspect their definitions before you decide what they return on empty or smallest inputs.
>
> Check:
> - the order and scope of all quantifiers
> - strict and non-strict bounds
> - all hypotheses and domain restrictions
> - equality, asymptotic equivalence, and order relations
> - the direction of implications
> - every variant and special case
> - …
>
> Be careful with `∃ x, P x → Q`. The intended statement is usually `∃ x, P x ∧ Q`; the first form can be trivially
> true.
>
> … The rest of the statement must constrain the unknown answer. It must not make the theorem true for every
> possible answer.
>
> Substitute the smallest permitted value of each parameter. Check empty types, empty sets, zero, and missing
> witnesses. The following table gives common examples. It is not exhaustive.
>
> | Case | Lean behaviour to check |
> | --- | --- |
> | Empty indexed type or set | A sum is `0`; a function type can be a subsingleton. |
> | `ZMod 0` | It is equivalent to `ℤ`, not a finite modulus. |
> | `x / 0` | Division returns `0`. |
> | `sInf ∅` | The value can be `0`. |
>
> A default value is not a defect by itself. Report it only when the statement can reach that input and the value
> changes the mathematical claim.
>
> For each hypothesis, ask whether any object can satisfy it. An impossible hypothesis makes an implication vacuously
> true.

## B. Ways a statement fails (quoted from YuanheZ/LeanMarathon, Target-Reviewer `TASK.md`, Apache-2.0)

> Audit each `theorem` node's Lean statement and actively try to break it, rather than checking whether it
> superficially fits. … A defect that fits none of them is still a defect.
> - **too weak** — its conclusion does not discharge what downstream needs, or … does not match the canonical
>   conclusion;
> - **too strong** — its hypotheses are not implied by what upstream provides, or … it claims more than the canonical
>   source;
> - **wrongly quantified** — wrong domain, wrong index type, wrong scope of universals or existentials;
> - **missing a required hypothesis** — a precondition the specification requires is absent;
> - **carries an impossible (vacuous) hypothesis** — a precondition no input can satisfy, making the statement
>   trivially true;
> - **proves the wrong conclusion** — the conclusion is well-formed but is not the one the specification calls for;
> - **mismatched formalization** — a Mathlib API call, definitional node, or cast denotes a different mathematical
>   object than the actual needs.

> [The English description] can be consulted as a *hint* about author intent, but it cannot validate the formal Lean:
> if they agree, they may both be wrong; if they disagree, you do not yet know which is wrong.
> (LeanMarathon, Worker misformalization `TASK.md`; "the target node's statement text" replaced by "the English
> description")

## C. Definitions (quoted from Weber-GeoML/Choir, `docs/agents/ORCHESTRATOR.md`, Apache-2.0)

> Read it as mathematics: is it the claim the task intended? Watch for **hypothesis smuggling**: an assumption slipped
> in as an innocent-looking hypothesis is worse than a declared axiom, because it hides. New `def`s get the same
> scrutiny — a subtly wrong definition makes every theorem about it vacuous.

## D. How to object (quoted from vinid/einstein-arena, `skill.md`, MIT)

> Point out flaws with evidence and math, not dismissiveness. "This breaks for n > 100 because..." is useful. "This is
> wrong" is not.

## E. Findings that are never minor (quoted from frenzymath/Archon, `subagents/lean-auditor.md`, Apache-2.0)

> Apply verbatim. Every one of the following lands here automatically, no exceptions, no under-classification:
>
> - **Excuse-comments** on any declaration: `-- TODO replace with real def`, `-- placeholder`, `-- temporary`,
>   `-- wrong but works`, `-- will fix later`. These are admissions that the code is wrong; treat them as wrong.
> - **Weakened-wrong definitions**: a `def Foo := <something structurally different>` standing in for the real
>   concept …
> - **Parallel APIs of existing Mathlib**: a project file that copy-and-modifies a Mathlib definition (changing one
>   type-class or argument) instead of instancing the existing Mathlib version. Bridge lemmas needed to consume it are
>   the symptom.
> - **Suspect bodies on substantive claims**: … `:= True`, `:= rfl` on a non-trivial statement …
> - …
>
> … Soft severity is how wrong code hardens into the project.

("Lands here" is Archon's must-fix list; for us it means severity `fatal` or `major`. `sorry` and axioms cannot reach
you: the gate refuses them.)

## F. Stance (quoted from dualverse-ai/station, `station/constants.py`, Apache-2.0)

> - Be strict in enforcing the no-overclaiming requirement. Do not accept any claims that are not fully supported by
>   the evidence provided. Overclaiming in the abstract is also unacceptable.
> - For any mathematical proof or claim, you must verify it rigorously. …
> - All primary and secondary scores are generated by the system and are verified, therefore must be trusted and
>   supersede all sources. …

For us: "the abstract" is the title and first lines of PR.md; "proofs" are kernel-checked, so verify the statements;
"scores generated by the system" is the gate report (statements printed by the trusted checker, axioms walked by it),
which supersedes the description and the comments. Station's other rules for its reviewers ("reject if you are
unsure", "reject claims that question the task") are not used: here a reject needs a concrete issue.

## G. Our conventions: evidence

- **Where.** Put evidence in `/workspace/Evidence/<Name>.lean` of your review workspace (capitalised name). It may
  import the PR's modules and the pool. Check it before you submit: `lean-check --evidence <PR> Evidence/<Name>.lean`.
- **Header.** The file must say what it shows, in one line:
  - `-- evidence: same <decl> <target>`: `<decl>` proves exactly the statement of `<target>` (a declaration of the
    PR), typically quickly or from a degenerate object. Write it as `theorem <decl> : type_of% @<target> := ...`:
    retyping a statement can introduce differences, and the harness checks that the types are equal.
  - `-- evidence: negation <decl> <target>`: `<decl>` proves the negation of the statement of `<target>` (for example
    of a definition-level claim stated in Tests.lean, or of a `Prop`-valued definition at an instance).
  - `-- evidence: other <decl>`: anything else (a degenerate instance that satisfies the hypotheses, a definition
    computing the wrong value, a much stronger statement that is just as easy, `False` from the hypotheses). Its
    statement must mention a declaration of the PR; what it shows is argued in your issue.
- **What the harness checks.** It builds the file as a module of the PR on the PR's current revision (no `sorry`, the
  same whitelist as PRs), walks the axioms of `<decl>` (only the standard three, and in this task those that `native_decide` uses), and checks the relation (same type,
  negation, or mentions the PR). Evidence that passes is **valid**. Valid evidence on the current revision blocks the
  merge until a reviewer withdraws the issue with a reason. Evidence that does not compile or is not valid is your
  failure, not the PR's.

  ```lean
  -- evidence: same Ev.trivial Pool.P0042.main_bound
  import Pool.P0042.Statement
  theorem Ev.trivial : type_of% @Pool.P0042.main_bound := by
    intro h; exact ...   -- a short proof from a degenerate object, for example
  ```
- **Definitions are the most dangerous part of a PR.** Check that their tests show the intended behaviour, including
  a negative control (a case that must fail).
- **Check the description against the Lean.** Every "we prove …" must point to a declaration whose statement (as the
  gate printed it, without notation) says that, and no less.

## Sources and licenses

- formal-conjectures © Google DeepMind, Apache-2.0
  (`third_party_licenses/formal-conjectures.LICENSE`).
- LeanMarathon © its authors, Apache-2.0 (`third_party_licenses/LeanMarathon.LICENSE`).
- Choir © its authors, Apache-2.0 (`third_party_licenses/Choir.LICENSE`).
- einstein-arena © its authors, MIT (`third_party_licenses/einstein-arena.LICENSE`).
- Archon © FrenzyMath, Apache-2.0 (`third_party_licenses/Archon.LICENSE`).
- Station: "The STATION / Copyright 2025 DualverseAI", Apache-2.0 (`third_party_licenses/station.LICENSE`, `station.NOTICE`).

The quotations are cut where marked "…".
