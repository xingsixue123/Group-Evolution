# Third-party notices

The harness and these materials quote, copy or adapt text and code from the projects below. Licence texts are in
`third_party_licenses/`.

| Project | Licence | Used in |
|---|---|---|
| google-deepmind/formal-conjectures | Apache-2.0 | `REVIEW_CHECKLIST.md` A (quoted; cuts marked "…") |
| YuanheZ/LeanMarathon | Apache-2.0 | `REVIEW_CHECKLIST.md` B (quoted) |
| Weber-GeoML/Choir | Apache-2.0 | `REVIEW_CHECKLIST.md` C (quoted); the gate's failure classes (trust / quality) and their rule (logic copied from `orchestrator/salvage.py`); the dependency probe behind the trusted checker's statement / proof edges (adapted) |
| vinid/einstein-arena | MIT | `REVIEW_CHECKLIST.md` D (quoted); gate versioning for re-scoring (idea) |
| frenzymath/Archon | Apache-2.0 | `REVIEW_CHECKLIST.md` E (quoted); "circular by construction" in `PUBLIC_RULES.md` (adapted); the outside progress review (adapted) |
| dualverse-ai/station ("The STATION / Copyright 2025 DualverseAI") | Apache-2.0 | `REVIEW_CHECKLIST.md` F and `PUBLIC_RULES.md` "What does not advance the work" (quoted); the five drought lanes (adapted from its stagnation protocol messages); lane assignment and study-session isolation (ideas) |
| humanfia/hoa | Apache-2.0 | the outside progress review's verdicts and counting rule (logic copied); the replan contract (adapted) |
| Humanize (part of humanfia/hoa) | MIT (per its README) | as hoa |
| Human-Agent-Society/CORAL | Apache-2.0 | the notes format and its check (adapted); the crash breaker and the silence watchdog of sessions (logic adapted) |
| GasStationManager/SafeVerify | Apache-2.0 | the trusted checker's evidence check: `negateExpr` and `checkNegatedTheorem` copied unchanged except for names; the same-statement comparison follows `equivThm` |
| TomasOrtega/mini-lean-agent | MIT | the forbidden-token list of the command whitelist (`Policy.lean`) |
| mims-harvard/AutoScientists | none (all rights reserved) | ideas only (near misses re-run with new seeds; herding alarm); no text or code |
| jerryjonghopark/test-time-communication | none | ideas only; no text or code |
| facebookresearch/repoprover | CC-BY-NC-4.0 | ideas only; no text or code |

## The task's files

`/app` (initial_program.py, txn_simulator.py, workloads.py) is the seed directory of the ADRS transaction-scheduling task as packaged by Human-Agent-Society/CORAL (`examples/ADRS/txn_scheduling/seed`, commit 0123dfb), Apache-2.0; the licence text is in the harness's third_party_licenses/CORAL.LICENSE. The task originates in the ADRS problem set (UC Berkeley).
