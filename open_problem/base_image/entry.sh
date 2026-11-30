#!/bin/bash
# Container entry: point the workspace's Lean packages at the prebuilt ones in the image, then run the command.
# Writes under /opt/proj land in this container's own copy-on-write layer and vanish with it.
set -e
if [ -f /workspace/lakefile.toml ]; then
  mkdir -p /workspace/.lake
  ln -sfn /opt/proj/.lake/packages /workspace/.lake/packages
fi
exec "$@"
