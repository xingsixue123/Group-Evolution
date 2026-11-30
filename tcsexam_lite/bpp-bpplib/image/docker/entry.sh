#!/bin/bash
# Container entry: point the workspace's Lean packages at the prebuilt ones in the image, then run the command.
# Entry script, with the TCSExam package directory (/app/.lake/packages).
set -e
if [ -f /workspace/lakefile.toml ]; then
  mkdir -p /workspace/.lake
  ln -sfn /app/.lake/packages /workspace/.lake/packages
fi
exec "$@"
