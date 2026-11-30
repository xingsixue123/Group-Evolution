#!/usr/bin/env bash
# Start (or resume) group run N in the background: scripts/launch.sh [N]   (default 0). Safe to re-run.
# Stop cleanly: touch runs/r<N>/STOP (sessions end with SIGINT, state is kept; launching again resumes).
set -euo pipefail
C=$(cd "$(dirname "$0")/.." && pwd)
source "$C/scripts/env.sh"
RUN=${1:-0}
mkdir -p "$C/logs"
PIDF="$C/logs/run_r$RUN.pid"
pid_matches() {
  local pid="$1" needle="$2" cmd
  [[ "$pid" =~ ^[0-9]+$ ]] || return 1
  [ -r "/proc/$pid/cmdline" ] || return 1
  cmd=$(tr '\0' ' ' < "/proc/$pid/cmdline")
  [[ "$cmd" == *"$needle"* ]]
}
if [ -f "$PIDF" ] && pid_matches "$(cat "$PIDF")" "$C/scripts/py.sh orchestrator.py $RUN"; then
  echo "run $RUN already running (pid $(cat "$PIDF"))"; exit 0
fi
python3 -I __GE_ROOT__/tools/benchmark_freeze.py verify >/dev/null   # benchmarks untouched
sg docker -c "bash $C/scripts/net.sh"
rm -f "$C/runs/r$RUN/STOP"
WPID="$C/logs/watchdog.pid"
if ! { [ -f "$WPID" ] && pid_matches "$(cat "$WPID")" "$C/scripts/py.sh watchdog.py"; }; then
  setsid nohup sg docker -c "bash $C/scripts/py.sh watchdog.py" >> "$C/logs/watchdog.out" 2>&1 &
  echo $! > "$WPID"
  echo "watchdog started: pid $(cat "$WPID")"
fi
setsid nohup env -u CLAUDECODE -u CLAUDE_CODE_ENTRYPOINT -u CLAUDE_CODE_SESSION_ID -u CLAUDE_CODE_CHILD_SESSION \
  sg docker -c "bash $C/scripts/py.sh orchestrator.py $RUN" >> "$C/logs/run_r$RUN.log" 2>&1 &
echo $! > "$PIDF"
echo "run $RUN started: pid $(cat "$PIDF"); log: $C/logs/run_r$RUN.log; job log: $C/runs/r$RUN/job.log"
