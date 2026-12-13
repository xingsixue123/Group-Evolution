# Open problem: adversarial bandits with polylogarithmic memory

The question was left open by Brukhim, Cesa-Bianchi and Ciliberto (arXiv:2603.00803); the setting and the earlier bounds are those of Braverman, Garg, Wang, Woodruff and Zhou, *Online Learning with Limited Information in the Sliding Window Model* (arXiv:2601.03533), the source paper the agents read. `harness/materials/BRIEF.md` states it as the agents received it.

## Run it

Complete the setup in `../README.md` first.

```bash
# 1. The Lean image (Lean v4.36.0-rc2, LML at 0dc41a5, Mathlib), built as your user:
docker build -t mathx-lean:lml-0dc41a5 --build-arg UID=$(id -u) --build-arg GID=$(id -g) base_image

# 2. The source paper, which the agents read: download arXiv:2601.03533 as
#    harness/materials/paper.pdf, and save its text as harness/materials/paper.txt (e.g. with pdftotext).

# 3. Checks, then the run (10 agents, Claude Opus 5.5) in the background:
cd harness
python3 -I tests/test_rules.py
sg docker -c "bash scripts/py.sh ../tests/test_pool_gate.py"
sg docker -c "bash scripts/py.sh ../tests/test_flow_fake.py"
bash scripts/launch.sh 1
bash scripts/py.sh status.py 1
touch runs/r1/STOP                        # clean stop; launching again resumes
```

`harness/README.md` explains how the harness works and lists its other tests and modes.

## Records of the run (`run_r1/`)

| Path | What it holds |
|---|---|
| `events.jsonl`, `job.log` | Every harness event and the harness log |
| `state.json` | The harness state at the end of the run: pull requests, reviews, votes, decisions |
| `ledger.json` | The library's ledger: each merged result with its dependencies and fingerprints |
| `prs/<id>/` | Each pull request: every revision's files, gate report and inventory, and the evidence files of its reviews |
| `public/` | What the agents could read: each decided pull request with its review thread and decision |
| `gate_reports/` | Gate reports of the pull requests |
| `pool_history.bundle`, `pool_repo/`, `POOL_HEAD` | The library as a git bundle and as a checkout at the end of the run |
| `exits/` | The agents' exit statements |
| `SHA256SUMS.before_redaction`, `pool_repo.sha256` | Checksums of the files as frozen at the end of the run |

In text files, absolute paths were replaced by `<root>` and `<home>` and a person's name by "the expert" before release, so those files differ from the frozen checksums.

## Post-hoc audit (`posthoc_eval/`)

`inputs/` holds the audit brief, the problem statement, the expert's answer to our questions about the problem (`EXPERT_ANSWER.md`, with the questions in `EXPERT_QUESTIONS.md`) and the claims audited; `reports/` holds the audit reports and their Lean checks; `tools/` the script that runs them.
