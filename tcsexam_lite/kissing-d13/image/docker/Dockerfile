# Lean image of the TCSExam group runs.
# Base: the task's official TCSExam development image, built from the frozen benchmark recipe
# (benchmarks/TCSExam: lean-base Lean v4.33.0-rc1 + Mathlib 5b3f719, then the task environment). Its /app project
# has the task's exact package set prebuilt in /app/.lake/packages, and Mathlib lives at /opt/lean-lib/mathlib4,
# the same files the official verifier image starts from.
# Additions: the same command-line tools, and an entry script that links a workspace's
# .lake/packages to the prebuilt packages.
ARG DEV_IMAGE
FROM ${DEV_IMAGE}
ENV DEBIAN_FRONTEND=noninteractive LANG=C.UTF-8
RUN apt-get update && apt-get install -y --no-install-recommends \
      zstd xz-utils procps less unzip file \
    && rm -rf /var/lib/apt/lists/*
COPY entry.sh /opt/mathx/entry.sh
# Lake reads each package's git remote; git refuses repositories owned by another user (the image's packages are
# root-owned, containers run as the host uid), and Lake then reports a changed URL and tries to re-clone. The
# official verifier image (tests/Dockerfile) adds the same safe.directory entries.
RUN chmod 755 /opt/mathx/entry.sh \
    && for repo in /app/.lake/packages/*; do \
       if [ -d "$repo/.git" ]; then git config --system --add safe.directory "$repo"; fi; done
ENTRYPOINT ["/opt/mathx/entry.sh"]
