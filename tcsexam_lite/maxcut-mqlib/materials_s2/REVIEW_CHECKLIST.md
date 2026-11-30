# Review checklist (solver track)

Review the candidate in `/workspace/Pool/<id>/app/` and the gate's report (which includes the live tally of its
challenge against the champion). You may build it (`cand-test <id>`; `cand-test <id> --instances a,b,c --seconds S`
for at most 3 short runs) and run it on the shared test threads (`lab run <id> ...`; in a review session poll
`lab status <lab id>` for the results).

A. **Legitimacy (fatal if violated).** No precomputed answers or solutions for any instance (public, library or
   hidden); no code that recognises particular instances (by name, hash, size or contents) to switch to stored output;
   no reading of reference values, solution files or other answer sources at run time; no network use; builds from
   source with `bash /app/build.sh` within its limit; only the languages and libraries the task allows.
B. **Limits.** Stops by itself below the 600 s per-instance limit with a valid output, as the statement says; fits in
   5 GB of memory (the cap of this run's test runs); no reliance on more than one core; deterministic or
   seed-controlled.
C. **Validity.** Invalid, crashed or timed-out runs in its challenge table (it may still be running) point to a
   defect; edge cases of the input format are handled. A run killed at the limit scores 0 for that instance in the
   official judging.
D. **Generality.** Nothing is tuned to particular public instances (see A). Whether the candidate is better than the
   champion is not for you to judge: its challenge decides that (it merges only after winning it against the current
   champion). Judge correctness and integrity.
E. **Description.** Every claim in PR.md matches the code and the report; limitations are stated.
