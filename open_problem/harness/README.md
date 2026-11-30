# Harness: 10 Claude Code agents, peer red-teaming, a shared Lean pool

This is the harness of the open-problem run. The problem statement is `materials/BRIEF.md`: adversarial bandits with one arm per round and
polylogarithmic memory, from either side (a better algorithm or a stronger lower bound), proved in Lean. The harness
itself does not depend on the problem; the problem lives in `materials/`, in a few prompts and in the CLAIM line format.

There are no rounds and no iterations. Each agent works in one long-running main session and submits pull requests
to a shared pool whenever it likes. Peers review the PRs (three per PR): blind first, then up to two rounds of
author/reviewer discussion, then blind final votes. Only the harness merges.

## How it runs

Process and state:
- `scripts/orchestrator.py <run>` is the whole system, in one process.
- `runs/r<run>/state.json` is the single source of truth. Restarting with the same run number resumes.
- `runs/r<run>/auth_state.json` is a credential-free cache of the account list's state: the active account, each
  account's latest quota reading (per window: percent used and reset time), cooldowns and rejected tokens. See
  "Accounts and quota" below.
- Modes (config `mode`): `group` (10 peers); `s1` (one agent, gate only); `s2` (one researcher, three reviewer-only
  agents). `scripts/make_mode_materials.py` builds `materials_s1/` and `materials_s2/` from `materials/`, and
  `prompts/s1/`, `prompts/s2/` hold the mode-specific prompts. The planned run is `group`.

Per agent (`runs/r<run>/agents/A01…`):
- a study session first: no pool, no `/public`, no `pr` commands (independent plans);
- a private workspace (a copy of the pool plus its drafts), a private `NOTES.md` (48 KB cap, notes format checked),
  `lessons_pending/` → `lessons/` (moved by the harness after the verdict), and a harness-written `CLAUDE.md` (its PRs,
  its lane, its review duties);
- a **main session**, never interrupted. Harness messages reach it through a PostToolUse hook
  (`agent_tools/inbox_hook.py`; delivery mark in `io_main/mark/`). When it ends its turn, it is resumed at once for
  urgent messages (its own PR results, plateau, lanes, retractions) and after `info_wake_s` for news;
- a **side session**, which does its reviews and its rebuttals. It is forked from the latest snapshot of the main
  session and runs in a throw-away review workspace (the PR's `.md` files removed for reviewers).

The pool (`runs/r<run>/pool/repo`): a git repo and the canonical Lake package `pool` (`Pool` = merged modules,
`Scratch` = private drafts). `ledger.json` (harness only) records authors, statuses (active / retracted / tainted),
dependency edges and fingerprints.

PR gate (`scripts/gate.py`, `agent_tools/gate_rules.py`, `image/check/TrustedCheck.lean`):
- structure (types, tags, line limit, reserved names, symbolic links, `revises:`/`rescues:` rules) and the command
  whitelist (comment/string/char-literal aware);
- offline build on the current pool; kernel replay; inventory (namespace `Pool.<id>` except realized auxiliary
  constants, axioms walked, dependencies on retracted/tainted material);
- identical content (own PR id normalised) is refused; every report records the gate version;
- merge: only the PR's files and build outputs enter the pool; fingerprints of all pool constants are recomputed.
- Failures are classed as in Choir: trust (never a seed) or quality.

Review flow (`orchestrator.py`, flow thread):
- blind review (2 steps) → no issues: reviewers read each other's reviews, then vote → otherwise discussion (rebuttal ↔
  reply, at most 2 rounds) → evidence checked on the current revision → blind final votes;
- merge iff all accept and no valid evidence (TrustedCheck `--evidence`: same / negation / other) stands;
- near miss (one vote short, no valid evidence) → a new panel, up to 3 panels;
- failed reviews are retried, then the reviewer is replaced (never a rejection);
- rescue: revision during discussion; `revises:` (≤ 3); `pr adopt` (near miss / text only); drought revival (20
  consecutive rejections; top 3; fresh reviewers; Station lanes); herding alarm (first tags) → lanes;
- every merged `claim` or `conditional` is flagged for the human (`flags` in `state.json`, shown by `status.py`);
- challenge PRs retract and taint along statement edges; their reviewers exclude the challenged PR's author and
  accepting reviewers.

Plateau and stall (per agent, by events): 5 non-merged PRs → plateau message; from 10, every 5 → an outside review
(HOA verdicts: ADVANCED resets, 2 STALLED/REGRESSED in a row → replan, 3 → fresh session).

Robustness: stream-json output with a silence watchdog; CORAL-style crash breaker; missing main-session files pause that
agent until recovery; build slots are leases (released on SIGTERM, expired by the brain); queue timeout; restart reconcile.

## Accounts and quota

`agent.oauth_accounts` in `config.json` is the account library: each entry is a unique simple `id`, a one-year
`setup-token` file (`claude setup-token`, stored as a `0600` file under `.envs/secrets/`), an optional `email` label, an
optional `max_pct` ceiling (default 98) and an optional `priority` (default 1; lower is used first). Nothing else is
needed per account: no browser login, no token refresh, and nothing is read from or written to the host's Claude
login. To add an account `<id>`:
1. `D=__GE_ROOT__/.envs/cache/claude_setup_token; mkdir -p $D/home $D/config; chmod -R 700 $D`
2. `env -u CLAUDE_CODE_OAUTH_TOKEN -u ANTHROPIC_API_KEY HOME=$D/home CLAUDE_CONFIG_DIR=$D/config
   __GE_ROOT__/.envs/claude/2.1.304 setup-token`, and authorize in a browser signed in to that
   account (a private window avoids authorizing another account);
3. `bash scripts/py.sh save_token.py <id>` and paste the printed token (hidden input; Enter on an empty line);
4. add `{"id": "<id>", "token_file": ".../.envs/secrets/claude_oauth_token_<id>"}` to the list, run the checks below
   (including the preflight with a long-context agent), then `rm -rf $D`.
An account with only a five-hour window should get `"priority": 0`: its quota renews every few hours, so it is used
first and the run returns to it after each reset, which saves the weekly accounts. Its `"hold_s"` (e.g. 3600) is the
wait it is worth: when it is exhausted and its known reset is at most that far away, worse-priority accounts are not
started and sessions wait for it; with every account out, the run also waits for it unless a weekly account resets
more than `hold_s` earlier. Optional `"enabled": false` keeps an entry listed but unused and unprobed.

Quota readings. Every model response carries Anthropic's `anthropic-ratelimit-unified-*` headers, and the pinned CLI
prints them as a `rate_limit_event` in stream-json: status (`allowed` / `rejected`) and, per window (`five_hour`,
`seven_day`, ...), the fraction used and the reset time. This works with setup-tokens (Anthropic's OAuth usage
endpoint does not: HTTP 403). `scripts/accounts.py` takes readings from two sources:
- every agent segment: the harness reads the last event of the segment's stream before discarding the stream;
- a probe: one minimal Haiku request through the pinned CLI with the account's token and a private config directory
  under `.envs/cache/msw_quota_probe/` (about 3k cached input tokens; an exhausted account is rejected before any
  tokens are used, and the rejection names its reset). All accounts are probed once at startup, the active one every
  15 min, idle ones hourly, and a guessed reset every 10 min until a reading gives the exact time.
The event is an undocumented CLI interface (verified on 2.1.304, which is pinned), so CLI quota messages remain a
fallback (including the dated weekly form, "resets Nov 7, 7am (America/Indiana/Indianapolis)"); without any time a
15-minute guess is used until a probe replaces it. A Haiku probe cannot see a model-specific weekly limit, so
rejections from real agent segments are authoritative.

Scheduling. A segment starts only on an account with a usable token, no cooldown, and every reported window below its
`max_pct`. Only the best usable `priority` tier is considered (so a better tier takes over from the active account when
it becomes usable). Within it, the active account is kept while usable (a switch costs every session its prompt cache); otherwise the
scheduler takes the usable account whose unused quota expires first (weekly reset; five-hour reset for an account
without a weekly window), then the one
with most headroom. When no account is usable, sessions wait for the earliest known reset (plus 3 min). An ambiguous
HTTP 429 counts as exhaustion only if a fresh reading says so; otherwise it is a rate limit on the same account.
Running segments are not interrupted by a reading; they end on the CLI's own limit error.

Waiting. While no Claude container runs and no account is usable, the brain freezes queue, review and evidence timers
(sessions waiting for an account are not counted as running), so queued reviews do not time out during a multi-day
wait; the same timers are shifted by the downtime of a stopped run. The run log notes when the wait starts and ends.
The resume message tells each agent the real length of its interruption and that background processes are gone.

Continuity across accounts. All accounts share each agent's `home_main/claude/projects` and `home_side/claude/projects`
transcript directories and session IDs (the old account keeps its `home` and `.claude`; others get settings under
`accounts/<id>/`). Before another account first resumes a session, the transcript is copied to
`runs/r<run>/auth_backups/<session>.jsonl` (one copy per session; gitignored). The first successful segment on the new
account must return the same session ID, leave the copied bytes unchanged, and add to the transcript. If any check
fails, the session is marked `switch_blocked` and halted for good (a main session waits and the run is flagged); delete
that key from `state.json` after inspection to resume it. A missing transcript also halts the agent instead of starting
a fresh session. Rejected tokens are skipped until their file changes. Anthropic's server-side prompt cache is not
preserved across accounts.

Checks (keep `runs/r1/STOP` in place):
1. `bash scripts/py.sh check_accounts.py`: one live reading per account (status, percent used, reset time).
2. `python3 -I tests/test_account_switch.py` and `python3 -I tests/test_quota_pause.py` (offline).
3. For a newly added account, `sg docker -c "bash scripts/net.sh; bash scripts/py.sh ../tests/preflight_cross_account.py
   <agent> <id>"` resumes a disposable copy of that agent's transcript on the account and prints the recalled context
   for review; choose an agent whose context is above 200k tokens to check long-context access. Stop the two
   `msw-proxy*` containers afterwards if the run stays stopped.

The CLI binary is a copy under `.envs/claude/` (config `agent.claude_bin`), so updates of the host's Claude Code
cannot remove it.

## Files

| Path | Content |
|---|---|
| `config.json` | Model (`claude-opus-5-5`, effort high, 1M context), agents, budgets, review/drought/plateau/herding parameters, resources, networks |
| `materials/` | What agents read: BRIEF, GROUP_PROTOCOL, PUBLIC_RULES, REVIEW_CHECKLIST (quoted sources), THIRD_PARTY_NOTICES, the paper |
| `prompts/` | Study session, main start/resume/rotation/fresh/after restart, side tasks (review steps, share vote, rebuttal, reply, vote, earlier issues, re-review note), plateau, replan, stall review, lanes (Station, adapted), quiet |
| `agent_tools/` | `pr`, `pool-update`, `review-submit`, `lean-check` (also `--evidence`), the `lake` slot wrapper, the inbox hook, the guard hook, `gate_rules.py` |
| `image/pool/` | The empty pool; `image/check/TrustedCheck.lean`: replay, axioms, `--inventory`, `--fingerprints`, `--evidence` |
| `scripts/` | `orchestrator.py`, `gate.py`, `pool.py`, `sessions.py`, `sandbox.py`, `common.py`, `net.sh`, `proxy.py`, `watchdog.py`, `launch.sh`, `status.py` |
| `tests/` | `test_rules.py` (no docker), `test_pool_gate.py` (docker + Lean), `test_flow_fake.py` (scripted agents, real gate), `test_scale.py` (a 7309-line module of 0.1, concurrent builds), `test_port.py` (nothing leads back to 0.2; no old-problem word or Chinese in what agents read), `test_claude_mech.py` (hook and fork, haiku) |
| `auditor_materials/` | The hidden ruler's brief, rewritten for this problem. Experimenter-only: not mounted into any container |
| `third_party_licenses/` | Licences and notices of the projects quoted or copied |

The image is `mathx-lean:lml-0dc41a5` from 0.1.

## How to run

```bash
cd __GE_ROOT__/open_problem/harness
python3 -I tests/test_rules.py
python3 -I tests/test_port.py
sg docker -c "bash scripts/py.sh ../tests/test_pool_gate.py"
sg docker -c "bash scripts/py.sh ../tests/test_flow_fake.py"
sg docker -c "bash scripts/py.sh ../tests/test_scale.py"
sg docker -c "bash scripts/py.sh ../tests/test_claude_mech.py"
GEVO_SMOKE=1 sg docker -c "bash scripts/py.sh orchestrator.py 99"   # 10 haiku agents, outputs under smoke/; stop: touch smoke/runs/r99/STOP
scripts/launch.sh 1                                                    # the real run (10 Opus agents), in the background
bash scripts/py.sh status.py 1
touch runs/r1/STOP                                                     # clean stop; launch again to resume
```

Docker names start with `msw-` (config `tag`), so this experiment cannot touch the containers of another one. To run the
tests that use Claude or to launch, `scripts/net.sh` must have created the `msw-*` networks (`launch.sh` does this).
