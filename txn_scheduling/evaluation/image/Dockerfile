# Agent, gate and judge image of the transaction-scheduling task (CORAL's ADRS txn_scheduling task).
# Base: python:3.12-slim + numpy (the task's simulator imports numpy; CORAL's grader environment has it). The agents'
# Claude Code CLI is mounted from the host by sandbox.py and needs only glibc.
# Contents:
# - /app: the task as released in benchmarks/CORAL (commit 0123dfb), examples/ADRS/txn_scheduling/seed: the starting
#   program initial_program.py (only its EVOLVE block may change), txn_simulator.py and workloads.py; plus TASK.md
#   (the task's text from task.yaml). Owned by the agents' uid.
# - /opt/app-pristine: a read-only copy of /app.
# - /opt/txn_eval: the trusted evaluator, its frozen copies of the simulator, the workloads and the starting program,
#   and its tests (read-only, root-owned). The run's checks use the same files in fresh offline containers, so what an
#   agent changes in its own container never reaches them.
FROM python:3.12-slim
ENV DEBIAN_FRONTEND=noninteractive LANG=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates git curl rsync procps less unzip file util-linux ripgrep \
    && rm -rf /var/lib/apt/lists/*
ARG NUMPY_VERSION=2.1.3
RUN pip install --no-cache-dir "numpy==${NUMPY_VERSION}"
COPY app/ /app/
COPY txn_eval/ /opt/txn_eval/
ARG AGENT_UID
ARG AGENT_GID
RUN cp -a /app /opt/app-pristine && chmod -R a+rX,a-w /opt/app-pristine /opt/txn_eval \
    && chmod -R a+rwX /app && if [ -n "${AGENT_UID}" ]; then chown -R "${AGENT_UID}:${AGENT_GID}" /app; fi \
    && python3 -I /opt/txn_eval/txn_eval.py --help >/dev/null
COPY entry.sh /opt/mathx/entry.sh
COPY taskset /usr/local/bin/taskset
RUN chmod 755 /opt/mathx/entry.sh /usr/local/bin/taskset
WORKDIR /workspace
ENTRYPOINT ["/opt/mathx/entry.sh"]
