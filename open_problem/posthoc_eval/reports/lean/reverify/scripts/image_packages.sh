#!/bin/bash
# Inside the Lean container: the image's toolchain and package revisions, for comparison with the pool's manifest.
echo "== lean / lake"; lean --version; lake --version; elan show 2>&1 | head -5
echo "== /opt/proj"; ls -la /opt/proj; cat /opt/proj/lean-toolchain 2>/dev/null
echo "== /opt/proj/lake-manifest.json"; cat /opt/proj/lake-manifest.json 2>/dev/null
echo "== git available: $(command -v git || echo no)"
echo "== packages: <name> | .git/HEAD | git rev-parse HEAD | dirty files (git status --porcelain, untracked excluded)"
for d in /opt/proj/.lake/packages/*; do
  n=$(basename "$d")
  h=$(cat "$d/.git/HEAD" 2>/dev/null)
  r=$(git -c safe.directory='*' -C "$d" rev-parse HEAD 2>/dev/null)
  s=$(git -c safe.directory='*' -C "$d" status --porcelain --untracked-files=no 2>/dev/null | wc -l)
  echo "$n | $h | $r | $s"
done
echo "== manifest files inside LML package"; cat /opt/proj/.lake/packages/LeanMachineLearning/lake-manifest.json 2>/dev/null | grep -E '"(name|rev)"'
echo "== workspace manifest"; grep -E '"(name|rev)"' /workspace/lake-manifest.json
