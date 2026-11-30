# Source this in every script of this experiment. Builds on the project env (CLAUDE.md Rule 2).
source __GE_ROOT__/.envs/env.sh
# The directory of this copy of the harness, whatever the current directory is.
export C=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
export PY=$SF_ENVS/bin/python3.12
