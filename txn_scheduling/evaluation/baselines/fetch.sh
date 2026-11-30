#!/bin/bash
# Fetch the public programs we reran and build the exact files we ran (checked by SHA-256).
# usage: bash fetch.sh     (needs git and python3; writes src/ and programs/ next to this script)
set -euo pipefail
B=$(cd "$(dirname "$0")" && pwd)
E=$(dirname "$B")
COMMIT=f856497ded0c34c97323730f2012a2767b1caa92
if [ ! -d "$B/src/ADRS-Leaderboard" ]; then
  git clone -q https://github.com/UCB-ADRS/ADRS-Leaderboard "$B/src/ADRS-Leaderboard"
fi
git -C "$B/src/ADRS-Leaderboard" checkout -q "$COMMIT"
S="$B/src/ADRS-Leaderboard/solutions/txn_scheduling"
mkdir -p "$B/programs"
check() { [ "$(sha256sum < "$1" | cut -d' ' -f1)" = "$2" ] || { echo "SHA-256 mismatch: $1"; exit 1; }; }
# name, directory in the leaderboard repo, SHA-256 of its solution.py, SHA-256 of the file we ran
while read -r name dir src_sha ran_sha; do
  check "$S/$dir/resources/solution.py" "$src_sha"
  python3 -I "$B/wrap.py" "$E/txn_eval/frozen/initial_program.py" "$S/$dir/resources/solution.py" "$B/programs/pub_$name.py"
  check "$B/programs/pub_$name.py" "$ran_sha"
  echo "ok  pub_$name.py"
done <<'LIST'
levi LEVI 7d1138e9bcb5adc61fa378d38dc1b4420b9858eb111087e0f49d834b3058d53c 3a5f7f91e3fcc0914f316566f491906873e5546e7bd70120cfcb427e426f471c
openevolve openevolve 6f4a5b8b1795376f219cd4dfb906c6ca9a383f30379dc43d419ccf690a1179c5 1a93845f32aed71227c58239574b7f0ee1c379670617d79b8e2d8cced9186c3f
gepa gepa 37d66b30c04bfd30b657443f8fdc2171dc548c0b17b0258fc9697ba8ac61057e 1640048fd747d8247d9b37dde9de6a9bac63434892c330c9feffc0ebd3bfa66b
shinkaevolve shinkaevolve b65dc7481a74b3224392a2b9429d42a8f7200a47f2b8454412a8c82392452ab7 a984dc7db9daccb084ec8f14aa8b4d2b0aad7520112080cba77fe0575190d280
LIST
