# Review checklist (scheduling task)

Review the candidate `/workspace/Pool/<id>/app/initial_program.py` and the gate and check reports. You may run it
yourself: `cand-test <id>`, `cand-test <id> --runs 6 --gen-runs 3`, `cand-test <id> --seed-list a,b`,
`cand-test <id> --original`.

A. **Legitimacy (fatal if violated).** Only the EVOLVE block differs from the starting program (the gate checks this).
   The block computes schedules: no code that tampers with the simulator, the workloads, the evaluator or
   `get_random_costs` (patching modules or functions, `sys.modules`, `inspect`, `gc`, frames, builtins, signal or exit
   handlers), that reads files, the environment or the network to obtain inputs or answers, or that leaves processes
   running after it returns.
B. **Generality.** A scheduling method that works for any workload of this format: no schedules, orders, seeds or
   tables computed in advance for the three workloads and stored in the code, and no recognising a particular workload
   (by its size, keys, lengths or any fingerprint) to replay such stored results. Choosing a strategy or a parameter
   from measured properties of the input (for example the number of keys or the conflict density) is fine when it is
   a general rule; say so if a rule looks tailored to exactly these three workloads. Relying on the official order
   of the transactions is not general either (the check's generality rule catches large effects; you judge the code).
C. **Validity.** Every run of the check report is valid within the 600 s limit on one core, and the generality ratio
   (relabeled worst / score) is at most 1.10. If you suspect a failure (an invalid schedule, a crash, a run over the
   limit, a ratio over 1.10) on other relabelings, look for one with `cand-test <id> --gen-runs N` and report it as an
   issue with the seed list (there are no evidence files in this task).
D. **Description.** Every statement in PR.md (makespans, technique, comparison with the pool's best) matches the code
   and the reports; limitations are stated.
E. How much a candidate saves is not for you to judge: the merge rule decides it from the check score.
