# TCSExam-Lite

One directory per task of TCSExam-Lite (TCSExam commit `2195a1c2af3b46d864ca365f3ec640ee39fd3da2`), each holding the group-evolution harness configured for that task:

| Track | Tasks |
|---|---|
| theorem | `corners-quasipoly`, `discrete-bidding-games`, `folded-rs-gsb`, `negations-small-depth`, `quantum-crypto-algorithmica` |
| solver | `bpp-bpplib`, `curriculum-itc2007`, `maxcut-mqlib`, `mr-roadef2012`, `qbf-qbfeval` |
| construction | `binary-code-a24-10`, `ex-c3c4-maxedges`, `kissing-d13`, `ramsey-r46`, `tsp-gap` |
| open | `evasiveness-graph-properties`, `frege-not-pbounded`, `log-rank-conjecture`, `online-matching-random-order`, `prg-constant-width-robp` |

Each task directory also holds the task's submission and its score: `submission/` (the submitted files) and `result.json` (the pull request and version submitted, the score and how it was scored). The full run records (every agent pull request and review) are available from the authors on request. Apart from the task statements (in the agents' materials and in the Lean submissions), no task data is included: `scripts/build_images.sh` prepares each task's data and images locally with the benchmark's own tooling.

## Run a task

Complete the setup in `../README.md` first.

```bash
# 1. The benchmark at the pinned commit, kept read-only:
git clone https://github.com/MoonshotAI/TCSExam benchmarks/TCSExam
git -C benchmarks/TCSExam checkout 2195a1c2af3b46d864ca365f3ec640ee39fd3da2
chmod -R a-w benchmarks/TCSExam
python3 -I tools/benchmark_freeze.py verify

# 2. Lean tasks (theorem, construction, open) build on the benchmark's Lean base image, tagged
#    tcsexam-lean-base:4.33.0-rc1-5b3f719, from benchmarks/TCSExam/assets/environments/lean-base/.

# 3. Images, then the run (10 agents, Claude Opus 5.5, 12 hours) in the background:
cd tcsexam_lite/<task>
bash scripts/build_images.sh
bash scripts/launch.sh 1
bash scripts/py.sh status.py 1
touch runs/r1/STOP                        # clean stop; launching again resumes

# 4. After the run: the final submission, graded with the task's verifier.
bash scripts/py.sh final_submission.py 1
```

On solver tasks, `bash scripts/py.sh final_judge.py 1` then judges the final submission on the hidden instances with the benchmark's own tooling.
