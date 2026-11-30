#!/bin/bash
# Time-sliced portfolio (one core). Attempts run one after another, each with its own time slice; the
# first attempt that ends with a verdict wins: Qute writes its trimmed proof (in-memory trace, cone of the
# empty constraint) to QBF_PROOF_PATH and the status line is printed. Attempts are Qute configurations,
# plus, for forall-exists formulas, a CEGAR search for a universal counterexample X*; its certificate is
# produced by Qute with the universal decisions forced to X* (an ordinary Q-resolution refutation).
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export LD_LIBRARY_PATH="$ROOT/qute/build/docopt.cpp:${LD_LIBRARY_PATH}"
# times in microseconds via the bash builtin clock (no process spawns on the critical path)
now_us() { local t=$EPOCHREALTIME; echo $(( ${t%.*} * 1000000 + 10#${t#*.} )); }
START_US=$(now_us)
BUDGET="${QBF_INSTANCE_SECONDS:-900}"
work=""
for base in "${TMPDIR:-}" /tmp /dev/shm .; do
  [ -n "$base" ] || continue
  work="$(mktemp -d "$base/qbf-XXXXXX" 2>/dev/null)" && break
  work=""
done
if [ -z "$work" ]; then
  # No writable temporary directory: run the baseline configuration once, reading stdin directly
  # (P0002's Qute writes its trimmed proof itself).
  lim=$(awk -v b="$BUDGET" 'BEGIN { l = int(b * 0.93 - 10); if (l < 1) l = 1; print l }')
  if [ -n "${QBF_PROOF_PATH:-}" ]; then
    "$ROOT/qute-bin" --dependency-learning off --proof-memory-mb 2000 --time-limit "$lim" --proof-file "$QBF_PROOF_PATH" >/dev/null 2>&1
  else
    "$ROOT/qute-bin" --dependency-learning off --time-limit "$lim" >/dev/null 2>&1
  fi
  rc=$?
  [ "$rc" -eq 10 ] && { echo "s TRUE"; exit 10; }
  [ "$rc" -eq 20 ] && { echo "s FALSE"; exit 20; }
  echo "s UNKNOWN"; exit 0
fi
trap 'rm -rf "$work"' EXIT
tmp="$work/input.qdimacs"
# comment lines are dropped (the Qute parser aborts on a comment between the p line and the prefix), then
# P0051's `lift norm` binds free variables in an outermost existential block (clauses unchanged, same order)
sed '/^[[:space:]]*c/d' > "$work/orig.qdimacs"
timeout -s KILL 120 "$ROOT/q2qbf/lift" norm "$work/orig.qdimacs" "$tmp" > /dev/null 2>&1; nr=$?
if [ $nr -eq 0 ] || [ $nr -eq 5 ]; then rm -f "$work/orig.qdimacs"; else mv "$work/orig.qdimacs" "$tmp"; fi
# Search deadline: 93% of the budget minus 10 s (as P0002); WRITE seconds are kept for writing the proof.
B_MS=$(awk -v b="$BUDGET" 'BEGIN{printf "%d", b*1000}')
DEADLINE=$(( START_US + B_MS * 930 - 10000000 ))   # 0.93 * budget - 10 s
HARD=$(( START_US + B_MS * 980 - 3000000 ))        # 0.98 * budget - 3 s
remaining() { local r=$(( ($1 - $(now_us)) / 1000000 )); [ "$r" -lt 0 ] && r=0; echo "$r"; }

C_OFF="--dependency-learning off"
C_ALL="--dependency-learning all"
C_RRS="--dependency-learning all --rrs both"
C_LUBY="--dependency-learning off --restarts luby"
# CEGAR3 / CEGAR4: truth-table definitions over at most 3 / 4 inputs; a trailing R<seed> makes the abstraction
# solver use random decision polarities with that seed. The variants are differently lucky (on derived sdlx
# variants random polarities often find the counterexample in well under a second where the default needs
# 30 s or more; on IssueServiceImpl it is the other way round). After the CEGAR slots, Qute gets one long
# contiguous run: its trimmed proofs of QBFs are usually cheap to check.
# A trailing G or H selects grounded definitions (see qbf2/cegar.cc; they differ in which variable is left
# free when the grounding stalls). On renamed+shuffled copies: CEGAR3G answered IssueServiceImpl and all 8
# copies in under 3 s but no sdlx-fixpoint-6 copy; CEGAR3H answered sdlx-fixpoint-6 and all 8 copies in under
# 0.5 s, and 5 of the 9 Issue files. The default numbering-dependent detection is fastest on the original
# files (0.1 s) but heavy-tailed on the copies (Issue 5 of 8 within 30 s, sdlx 0 of 3). The default gets a
# short first slot and a longer one later.
SCHEDULE=(
  "CEGAR3|10" "CEGAR3H|15" "CEGAR3G|30" "CEGAR4R2|40" "CEGAR4R1|40" "CEGAR3|60" "$C_ALL|30"
  "CEGAR3R2G|40" "CEGAR4H|40" "$C_OFF|100000"
)
PROOF="${QBF_PROOF_PATH:-}"
CEGAR_OK=1

qute() { # $1 = seconds of search, rest = flags; the hard kill leaves time to write the proof
  local secs="$1"; shift
  local hard; hard=$(remaining "$HARD"); [ "$hard" -ge 1 ] || return 0
  if [ -n "$PROOF" ]; then
    timeout -s KILL "$hard" "$ROOT/qute-bin" "$@" --proof-memory-mb 2000 --time-limit "$secs" --proof-file "$PROOF" < "$tmp" >/dev/null 2>&1
  else
    timeout -s KILL "$hard" "$ROOT/qute-bin" "$@" --time-limit "$secs" < "$tmp" >/dev/null 2>&1
  fi
}
slice() { # min(requested, remaining search time), integer seconds
  local r; r=$(remaining "$DEADLINE"); [ "$1" -lt "$r" ] && echo "$1" || echo "$r"
}


# P0051's pipeline (merged; q2qbf/ unchanged) for prefixes other than forall-exists (outer existential block,
# deeper prefixes flattened, free variables): q3 finds counterexample records a_k, Qute refutes each purely
# existential M|a_k with a trimmed proof, and `lift` turns these into a Q-resolution refutation of the original
# formula, plus a refutation of the outer clauses C_k when there is an outer existential block.
proof_ok() { local sz; sz=$(stat -c %s "$PROOF" 2>/dev/null || echo 0); [ "$sz" -gt 0 ] && [ "$sz" -le 2000000000 ]; }
qute_ref() { # $1 seconds, $2 proof file, $3 formula: refutation run (exit 20 = refuted)
  timeout -s KILL $(($1 + 30)) "$ROOT/qute-bin" --dependency-learning off --proof-memory-mb 2000 --time-limit "$1" --proof-file "$2" "$3" > /dev/null 2>&1
}
lift_t() { # lift with the search time left plus up to 30 s of the slack before the hard kill
  local b; b=$(( $(remaining "$DEADLINE") + 30 )); local h; h=$(remaining "$HARD"); [ "$b" -gt "$h" ] && b=$h
  [ "$b" -ge 1 ] || return 9
  timeout -s KILL "$b" "$ROOT/q2qbf/lift" "$@"
}
q3_pipeline() { # $1 = seconds for q3; returns 20 when a lifted proof was written, else q3's exit code
  local b=$1 rc K ok r m
  [ "$b" -ge 2 ] || return 0
  ( ulimit -v 4194304; exec timeout -s KILL $((b + 5)) "$ROOT/q2qbf/q3" "$tmp" "$b" ) > "$work/cegar.out" 2>/dev/null; rc=$?
  [ $rc -eq 20 ] || return $rc
  [ -n "$PROOF" ] || return 20
  K=$(head -n 1 "$work/cegar.out" | awk '{print $2}')
  : > "$work/manifest"; ok=1
  for ((k = 1; k <= K; k++)); do
    sed -n "$((k + 1))p" "$work/cegar.out" > "$work/a$k"
    lift_t restrict "$tmp" "$work/a$k" "$work/r.qdimacs" > /dev/null 2>&1; r=$?
    if [ $r -eq 0 ]; then
      b=$(remaining "$DEADLINE"); [ "$b" -ge 1 ] || { ok=0; break; }
      qute_ref "$b" "$work/t$k" "$work/r.qdimacs"
      [ $? -eq 20 ] || { ok=0; break; }
    elif [ $r -eq 3 ]; then
      : > "$work/t$k"   # the record falsifies a clause outright
    else
      ok=0; break
    fi
    echo "$work/a$k $work/t$k" >> "$work/manifest"
  done
  rm -f "$work/r.qdimacs"
  [ $ok -eq 1 ] || return 0
  lift_t multi "$tmp" "$work/manifest" - "$PROOF" "$work/outer.cnf" 2>/dev/null; m=$?
  if [ $m -eq 0 ]; then proof_ok && return 20; return 0; fi
  [ $m -eq 4 ] || return 0
  b=$(remaining "$DEADLINE"); [ "$b" -ge 2 ] || return 0
  qute_ref "$b" "$work/outer.trace" "$work/outer.cnf"
  [ $? -eq 20 ] || return 0
  lift_t multi "$tmp" "$work/manifest" "$work/outer.trace" "$PROOF" 2>/dev/null && proof_ok && return 20
  return 0
}
Q3_OK=1
Q3_SLOT=0
# First a 0.1 s baseline Qute run (the easy instances finish here); a run killed by the timeout gives no answer.
if [ -n "$PROOF" ]; then
  timeout -s KILL 0.1 "$ROOT/qute-bin" --dependency-learning off --proof-memory-mb 2000 --proof-file "$PROOF" "$tmp" >/dev/null 2>&1; rc=$?
else
  timeout -s KILL 0.1 "$ROOT/qute-bin" --dependency-learning off "$tmp" >/dev/null 2>&1; rc=$?
fi
if [ "$rc" -eq 10 ]; then echo "s TRUE"; exit 10; fi
if [ "$rc" -eq 20 ]; then echo "s FALSE"; exit 20; fi

for entry in "${SCHEDULE[@]}"; do
  flags="${entry%|*}"; want="${entry#*|}"
  secs=$(slice "$want"); [ "$secs" -ge 1 ] || break
  if [ "${flags#CEGAR}" != "$flags" ]; then
    if [ "$CEGAR_OK" -ne 1 ]; then
      # second CEGAR slot on a non-forall-exists formula: q3 again with a longer slice
      if [ "$Q3_OK" -eq 1 ] && [ "$Q3_SLOT" -eq 1 ]; then
        Q3_SLOT=2
        q3_pipeline "$(slice 180)"; rc=$?
        if [ "$rc" -eq 20 ]; then echo "s FALSE"; exit 20; fi
      fi
      continue
    fi
    # memory guard: the abstraction grows with the refinements (judging shards share their RAM)
    tt="${flags#CEGAR}"; gm=n; case "$tt" in *G) gm=g; tt="${tt%G}";; *H) gm=h; tt="${tt%H}";; esac
    seed=0; case "$tt" in *R*) seed="${tt#*R}"; tt="${tt%%R*}";; esac
    ( ulimit -v 6000000; exec timeout -s KILL "$secs" "$ROOT/cegar2qbf-bin" "$tmp" "$work/xstar" "$tt" "$seed" "$gm" ) >/dev/null 2>&1; rc=$?
    if [ "$rc" -eq 10 ]; then CEGAR_OK=0; continue; fi   # TRUE: exact, but no cube certificate
    if [ "$rc" -eq 0 ]; then                             # not a forall-exists prefix: P0019's q3 pipeline
      CEGAR_OK=0; Q3_SLOT=1
      # First the flattened relaxation (all universals outer, everything else inner): its counterexample X*
      # is a constant universal move that refutes the original formula too; Qute certifies it on the
      # original prefix with forced universal phases. Exit 10 = no constant counterexample exists.
      for fm in "h|15" "n|10" "g|15"; do
        m="${fm%|*}"; secs=$(slice "${fm#*|}"); [ "$secs" -ge 1 ] || break
        rm -f "$work/xstar"
        ( ulimit -v 6000000; exec timeout -s KILL "$secs" "$ROOT/cegar2qbf-bin" "$tmp" "$work/xstar" 3 0 "$m" flat ) >/dev/null 2>&1; rc=$?
        [ "$rc" -eq 20 ] || { [ "$rc" -eq 10 ] || [ "$rc" -eq 0 ] && break; continue; }
        secs=$(slice 300); [ "$secs" -ge 1 ] || break
        qute "$secs" --dependency-learning off --force-phases "$work/xstar"; rc=$?
        if [ "$rc" -eq 10 ]; then echo "s TRUE"; exit 10; fi
        if [ "$rc" -eq 20 ]; then echo "s FALSE"; exit 20; fi
        break
      done
      q3_pipeline "$(slice 60)"; rc=$?
      if [ "$rc" -eq 20 ]; then echo "s FALSE"; exit 20; fi
      # q3 will not find a counterexample with more time: unsupported input, exact TRUE, or a TRUE relaxation
      if [ "$rc" -eq 1 ] || [ "$rc" -eq 10 ] || grep -q "inner-true" "$work/cegar.out" 2>/dev/null; then Q3_OK=0; fi
      continue
    fi
    [ "$rc" -eq 20 ] || continue
    CEGAR_OK=0
    secs=$(slice 300); [ "$secs" -ge 1 ] || break
    qute "$secs" --dependency-learning off --force-phases "$work/xstar"; rc=$?
  else
    qute "$secs" $flags; rc=$?
  fi
  if [ "$rc" -eq 10 ]; then echo "s TRUE"; exit 10; fi
  if [ "$rc" -eq 20 ]; then echo "s FALSE"; exit 20; fi
done
echo "s UNKNOWN"
exit 0
