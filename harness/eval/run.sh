#!/bin/sh
# Evaluate every golden case with HOL4 (EVAL) and compare with Lean's S-expression.
# usage (anywhere): sh harness/eval/run.sh      exit 0 iff every case of every function is equal.
# Needs `hol` on PATH (default: the tools verify.sh installs under $HOME/clh-tools) and the built theories in trusted/ (Holmake there first).
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$PATH:$HOME/clh-tools/HOL/bin:$HOME/clh-tools/polyml/bin"
GOLDEN=${GOLDEN:-$HERE/golden}
OUT=${OUT:-/tmp/eval_mismatches.txt}
LOG=${LOG:-/tmp/eval_hol.log}
cd "$HERE/../../trusted" || exit 2
GOLDEN=$GOLDEN OUT=$OUT hol < ../harness/eval/eval.sml > "$LOG" 2>&1
NFILES=$(ls "$GOLDEN"/*.tsv | grep -v pool.tsv | wc -l)
grep '^ROW' "$LOG" | awk -F'\t' 'BEGIN{printf "%-28s %8s %10s\n","function","#inputs","#mismatch"}
  {printf "%-28s %8d %10d\n",$2,$3,$4; n+=$3; m+=$4; r++} END{printf "%-28s %8d %10d   (%d functions)\n","TOTAL",n,m,r}'
NROWS=$(grep -c '^ROW' "$LOG")
MISM=$(grep '^ROW' "$LOG" | awk -F'\t' '{m+=$4} END{print m+0}')
if [ "$NROWS" != "$NFILES" ]; then echo "INCOMPLETE: $NROWS of $NFILES golden files evaluated (see $LOG)"; exit 3; fi
[ "$MISM" = 0 ] && echo "ALL EQUAL" && exit 0
echo "MISMATCHES: details in $OUT"; exit 1
