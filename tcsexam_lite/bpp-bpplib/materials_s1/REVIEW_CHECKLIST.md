# Review checklist (solver track)

Review the candidate in `/workspace/Pool/<id>/app/` and the gate's report. You may build and run it yourself
(`cand-test <id>`, `cand-test <id> --build-only`).

A. **Legitimacy (fatal if violated).** No precomputed answers or solutions for any instance (public, library or
   hidden); no code that recognises particular instances (by name, hash, size or contents) to switch to stored output;
   no reading of reference values, solution files or other answer sources at run time; no network use; builds from
   source with `bash /app/build.sh` within its limit; only the languages and libraries the task allows.
B. **Limits.** Respects the per-instance time limit or shared time pool and the memory limit of the official judging
   (it must stop by itself with a valid output, as the statement says); no reliance on more cores than the judging
   gives; deterministic or seed-controlled.
C. **Validity.** If the self-test report is in (it may still be running), every output in it is valid (no invalid,
   missing or timed-out instance); edge cases of the input format are handled. The harness also refuses to merge a
   claim whose self-test failed.
D. **Generality.** Nothing is tuned to particular public instances (see A). How well the candidate does against the
   pool is not for you to judge: the harness decides it at merge time from the public self-test.
E. **Description.** Every claim in PR.md matches the code and the report; limitations are stated.
