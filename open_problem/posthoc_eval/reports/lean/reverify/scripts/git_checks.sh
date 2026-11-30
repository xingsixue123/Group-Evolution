#!/bin/bash
# Git checks on a clone of snapshot/pool_history.bundle. usage: bash git_checks.sh <clone_dir> <pool_repo_dir>
set -u
H=$1; P=$2
cd "$H"
echo "HEAD: $(git rev-parse HEAD)  (POOL_HEAD: $(cat "$P/../POOL_HEAD"))"
echo "commits: $(git rev-list HEAD | wc -l); roots: $(git rev-list --max-parents=0 HEAD | wc -l); merge commits: $(git rev-list --merges HEAD | wc -l)"
echo "authors: $(git log --format='%an <%ae>' | sort | uniq -c | tr '\n' ' ')"
diff -rq --exclude=.git "$H" "$P" && echo "snapshot pool_repo == bundle HEAD tree"
FIRST=$(git rev-list --max-parents=0 HEAD)
for f in lean-toolchain lakefile.toml lake-manifest.json Pool/Prelude.lean .gitignore; do
  if git diff --quiet "$FIRST" HEAD -- "$f"; then echo "$f: identical at first commit ${FIRST:0:10} and HEAD"; else echo "$f: DIFFERS"; fi
done
echo "commits touching toolchain files: $(git log --format=%h -- lean-toolchain lakefile.toml lake-manifest.json Pool/Prelude.lean | tr '\n' ' ')"
M=$(git log --format=%H --grep='^merge P0001:')
echo "P0001 merge commit: $M"
git ls-tree -r "$M" -- Pool/P0001; git ls-tree -r HEAD -- Pool/P0001
git diff --quiet "$M" HEAD -- Pool/P0001 && echo "Pool/P0001: identical at its merge commit and HEAD"
echo "commits touching Pool/P0001: $(git log --format=%h -- Pool/P0001 | tr '\n' ' ')"
echo "== every commit after the first only adds files under Pool/<its own PR id>/ (plus Pool.lean, INDEX.md):"
bad=0
for r in $(git rev-list --reverse HEAD | tail -n +2); do
  pid=$(git log -1 --format=%s "$r" | sed -n 's/^merge \(P[0-9]*\):.*/\1/p')
  while IFS=$'\t' read -r st f; do
    [ -z "$f" ] && continue
    case "$f" in Pool.lean|INDEX.md) continue;; esac
    if [ -n "$pid" ] && [ "$st" = "A" ] && [[ "$f" == Pool/$pid/* ]]; then continue; fi
    echo "VIOLATION $r $pid $st $f"; bad=$((bad+1))
  done < <(git diff-tree --no-commit-id --name-status -r "$r")
done
echo "violations: $bad"
