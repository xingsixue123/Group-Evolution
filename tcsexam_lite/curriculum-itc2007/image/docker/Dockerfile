# Agent and gate image of the solver tasks.
# Base: the task's official OFFLINE development image (built from the frozen benchmark recipe with the benchmark's
# own `tcsexam build ... --track solver --solver-protocol offline`; see scripts/build_images.sh). It has the task's
# /app (baseline solver, build.sh, run_public.py, public practice instances, reference values), the compilers and
# runtimes the task allows, and no hidden instances.
# Additions: a few command-line tools (rsync is needed by cand-test and the gate), /opt/app-pristine (a read-only
# copy of the image's /app, from which /app is reset before every build and self-test), and /usr/local/bin/taskset,
# a wrapper that maps the runners' core indices onto the container's own cpuset (taskset in this directory).
ARG DEV_IMAGE
FROM ${DEV_IMAGE}
ENV DEBIAN_FRONTEND=noninteractive LANG=C.UTF-8
RUN apt-get update && apt-get install -y --no-install-recommends \
      rsync procps less unzip file git util-linux \
    && rm -rf /var/lib/apt/lists/*
# the agents run as the operator's uid and the docker gid (sandbox.py --user), not as root as in the official
# setup; /app belongs to them (build scripts chmod their own outputs, e.g. ctt's /app/solver), the pristine copy
# stays root's and read-only. The gate and the self-tests run as root.
ARG AGENT_UID
ARG AGENT_GID
RUN cp -a /app /opt/app-pristine && chmod -R a+rX /opt/app-pristine && chmod -R a+rwX /app \
    && if [ -n "${AGENT_UID}" ]; then chown -R "${AGENT_UID}:${AGENT_GID}" /app; fi
COPY entry.sh /opt/mathx/entry.sh
COPY taskset /usr/local/bin/taskset
RUN chmod 755 /opt/mathx/entry.sh /usr/local/bin/taskset \
    && test -x /usr/bin/taskset -o -x /bin/taskset
WORKDIR /workspace
ENTRYPOINT ["/opt/mathx/entry.sh"]
