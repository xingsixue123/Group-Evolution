# Changes for the transaction-scheduling task

The group-evolution harness with its solver track (as in `tcsexam_lite/`), plus: scores and the merge rule
disclosed to agents, session compaction at 600k tokens with renewal at 900k after a handoff turn, and the task
settings below.

- Runtime track `solver`, `task.family = "txn"`: check queue, draft checks, "no worse than the pool's best" (ties
  merge), final selection of the best merged candidate, herding alarm and lanes, idle nudges, exits closed until the
  run ends, deadline with pause shift: as in the solver track.
- Gate and check (`scripts/solver_gate.py`): a claim is `app/initial_program.py` only and differs from the seed only
  inside the EVOLVE block; the check runs it 3 times on the official workloads and 1 time on a fresh
  relabeling of them (one offline container and one physical core per run, its SMT sibling idle, 600 s) and judges the returned schedules with the
  frozen simulator in a separate container that reads the workloads from a directory no run container mounts; score =
  worst total makespan over the official runs; the relabeled worst must be at most 1.10 x the score; disclosed.
- Score (`scripts/solver_score.py`): key = (total makespan,). `agent_tools/cand-test`: the evaluator, batched, unlimited.
- Image (`image/docker/Dockerfile`): python:3.12-slim + numpy + /app + /opt/txn_eval. Network:
  offline, the model API only (CONNECT proxy allow-list), WebSearch and WebFetch off, as the CORAL runs on this
  task; scripts/net.sh recreates a proxy whose allow-list differs from config.
- Final judging (`scripts/final_judge.py`): 10 runs on the official labels + 10 new relabelings, CORAL's own evaluator
  on a fresh copy of the frozen task, hash checks, benchmark_freeze verify.
- Texts: BRIEF (task, mapping, known results), INSTRUCTION (task.yaml description), scheduling protocol box and
  checklist, study prompt (frontier from the BRIEF, lower bounds, six routes, sampled start), objective sentence,
  keep_working, exit_closed, smoke note, PR template, review-prompt replacements.
