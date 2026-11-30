#!/usr/bin/env python3
"""Build the materials of the single-agent reference modes from the group's materials, so that everything except
the organisation of the work is identical:
- materials_s1/: one agent; a PR that passes the gate is merged (no peer review);
- materials_s2/: one researcher; three reviewer-only agents review its PRs with the group's discussion.
BRIEF, PUBLIC_RULES, REVIEW_CHECKLIST, THIRD_PARTY_NOTICES and the paper are copied unchanged; GROUP_PROTOCOL.md
gets mode-specific sections 1, 2, 5, 6, 8 and small wording changes elsewhere.
usage: scripts/py.sh make_mode_materials.py"""
import os, re, shutil

from common import C

SRC = os.path.join(C, "materials")
SHARED = ["BRIEF.md", "PUBLIC_RULES.md", "REVIEW_CHECKLIST.md", "THIRD_PARTY_NOTICES.md", "paper.pdf", "paper.txt"]


def sections(text):
    parts = re.split(r"(?m)^(?=## \d+\. )", text)
    head, out = parts[0], {}
    for p in parts[1:]:
        n = int(re.match(r"## (\d+)\.", p).group(1))
        out[n] = p
    return head, out


S1 = {
    0: "# How the work is organised\n\n",
    1: """## 1. You and the pool

- You work alone on the problem in `/materials/BRIEF.md`.
- You have a **workspace** (`/workspace`) and a **memory**, `/workspace/NOTES.md`.
- Your results go into a **pool**: a Lean library (`Pool`) plus notes. The pool changes **only through pull requests
  (PRs)**. A PR is merged when it passes the machine gate; **nobody reviews it**. What its statements mean is your
  responsibility alone.
- The pool is your result. A theorem in your workspace counts for nothing until it is merged into the pool.

""",
    2: """## 2. There are no rounds

- Your first session is a **study session**: you read the problem and form your plan. The `pr` commands are not
  available in it.
- After it, you work in one long session, at your own pace. Submit a PR whenever something is ready; take as long as
  you need.
- **Messages from the harness** (gate reports, merges) appear next to your tool results while you work.
- When you are waiting for something, end your turn. You are resumed when a message for you arrives. Nobody pushes
  you to produce something.
- If you decide you are done for good, write `/workspace/EXIT.md` (see `PUBLIC_RULES.md`, "Honest exit"; the harness
  checks its format and ignores it otherwise).

""",
    5: """## 5. No peer review

A PR that passes the gate is merged at once. The gate checks compilation, the kernel re-check, axioms, the namespace
and the rules above. It does not check whether a statement means what its description says. Before you submit, go
through `/materials/REVIEW_CHECKLIST.md` for your own statements and definitions, and remember "Self-checks are not
evidence" in `PUBLIC_RULES.md`: call such results CHECKED, not VERIFIED.

You can check a Lean file against a PR's declarations as evidence (for example, to test a statement of your own for
triviality) with `lean-check --evidence <PR> Evidence/<Name>.lean`; see section G of the checklist.

""",
    6: """## 6. After a gate failure

- Fix the PR and `pr submit` the same id again. The same content as an earlier submission is refused.
- A PR may replace an earlier PR of yours (`revises: <old id>`).

""",
    8: """## 8. Messages you may get

- **Gate reports and merges** of your PRs.
- **A plateau notice:** your last five PRs were not merged.
- **An outside review of your progress** (every five further non-merged PRs). Two "stalled" verdicts in a row require a
  replan; after a third in a row your session restarts fresh and NOTES.md is archived. An "advanced" verdict resets
  the count.
- **Notes from the harness** when NOTES.md is too long or does not follow the format.

""",
}
S2 = {
    0: "# How the work is organised\n\n",
    1: """## 1. You, the reviewers and the pool

- You are the only researcher working on the problem in `/materials/BRIEF.md`. Three reviewers, who do not do research
  themselves, review your pull requests. They are anonymous (A, B, C, …).
- You have a **private workspace** (`/workspace`) and a **private memory**, `/workspace/NOTES.md`.
- Your results go into a **pool**: a Lean library (`Pool`) plus notes. The pool changes **only through pull requests
  (PRs) that the reviewers review**.
- The pool is your result. A theorem in your workspace counts for nothing until it is merged into the pool.

""",
    2: """## 2. There are no rounds

- Your first session is a **study session**: you read the problem and form your own plan. The pool, `/public` and the
  `pr` commands are not available in it.
- After it, you work in one long session, at your own pace. Submit a PR whenever something is ready; take as long as
  you need.
- **Messages from the harness** (gate reports, review results, decisions) appear next to your tool results while you
  work.
- When you are waiting for something (for example a review), end your turn. You are resumed when a message for you
  arrives: at once for decisions about your PRs, within about ten minutes for other news. Nobody pushes you to
  produce something.
- If you decide you are done for good, write `/workspace/EXIT.md` (see `PUBLIC_RULES.md`, "Honest exit"; the harness
  checks its format and ignores it otherwise).

""",
}


def build(mode, repl):
    dst = os.path.join(C, f"materials_{mode}")
    if os.path.exists(dst):
        shutil.rmtree(dst)
    os.makedirs(dst)
    for f in SHARED:
        shutil.copy2(os.path.join(SRC, f), os.path.join(dst, f))
    head, secs = sections(open(os.path.join(SRC, "GROUP_PROTOCOL.md")).read())
    if mode == "s2":
        s5 = secs[5]
        s5 = s5.replace("drawn from the other agents (balanced, so that no\npair reviews each other much more than others)",
                        "the three reviewers")
        s5 = re.sub(r"\*\*Your side session\.\*\*.*", "**Your side session.** Your answers to the reviewers of your PRs are "
                    "written by your **side session**: a copy of you,\nforked from your latest state, working in a "
                    "separate throw-away workspace. Your main session is not interrupted. It\ngets a short summary of "
                    "what the side session did.\n\n", s5, flags=re.S)
        s5 = s5.replace("a new panel of three other reviewers reviews it from the start",
                        "the three reviewers review it again from the start, in new sessions that do not see their "
                        "earlier reviews")
        repl = dict(repl)
        repl[5] = s5
        s6 = secs[6]
        s6 = re.sub(r"- \*\*Rescue another agent's PR\.\*\*.*?(?=- \*\*Drought)", "", s6, flags=re.S)
        s6 = s6.replace("with three new reviewers, at the same standard", "in new review sessions, at the same standard")
        s6 = s6.replace(" The same lanes are\n  given early when the recent PRs of the group concentrate on very few "
                        "directions (their first tags).", "")
        repl[6] = s6
        repl[3] = secs[3].replace("your PRs, your lane, your review duties", "your PRs and your lane")
        repl[6] = repl[6].replace("It also gives every\n  agent a working direction", "It also gives you a working direction")
        repl[7] = secs[7].replace(" It is reviewed like any PR, by reviewers other than the authors\n  and the reviewers of what it challenges.",
                                  " It is reviewed like any PR.")
        repl[8] = secs[8].replace("- **Summaries** from your side session.\n", "- **Summaries** from your side session "
                                  "(its answers to the reviewers).\n").replace("- **Pool news** (new merges, retractions).\n",
                                                                               "").replace(
            "- **A lane** during a drought or when the group herds.", "- **A lane** during a drought.").replace(
            "when nothing has happened in the group for a while", "when nothing has happened for a while")
    if mode == "s1":
        repl = dict(repl)
        repl[3] = (secs[3].replace("| `/workspace/LANE.md` | the full text of your current lane, if you have one |\n", "")
                   .replace("your PRs, your lane, your review duties", "your PRs")
                   .replace("its files and its full review thread", "its files and its gate report")
                   .replace("| `/public/REJECTED.md` | the archive of rejected PRs, with near misses marked |\n", ""))
        repl[7] = """## 7. Retractions

- If you find that a merged item is wrong (for example a statement that is trivially true, or a definition that does
  not mean what it says), submit a `challenge` PR with evidence. When it passes the gate, the challenged items are
  **retracted**. Every pool item whose statement depends on them becomes **tainted**. `INDEX.md` shows the status.
- New PRs may not build on retracted or tainted items.

"""
    out = repl.get(0, head)
    for n in sorted(secs):
        s = repl.get(n, secs[n])
        s = s.replace("the group's next merge", "your next merge").replace("of the group", "")
        out += s
    open(os.path.join(dst, "GROUP_PROTOCOL.md"), "w").write(out)
    print(f"built {dst}")


build("s1", S1)
build("s2", S2)
