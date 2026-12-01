#!/bin/sh
# HOL4 side: evaluate every golden case with EVAL and compare with Lean's result.   usage: sh harness/eval_prelude/run.sh        (~1.5 min, one HOL process)
# exit 0 iff every case of every golden file is equal and the 7 REGION theorems are proved;  1 = some case differs (or a REGION theorem fails);  3 = incomplete (a golden file was not evaluated, or golden/ does not hold
# the 41 files);  2 = HOL did not start.  Details of every differing case: out/mismatches.txt; log: out/hol.log; per-function table: out/rows.tsv.
# Needs hol on PATH (default: the tools verify.sh installs under $HOME/clh-tools); builds trusted_t2 + trusted_t3 with Holmake if needed (eval.sml proves its
# few test-side lemmas at start-up).  Env: GOLDEN, OUTDIR, ONLY=f1,f2, MAXCASES=n, TIMEOUT=s (per case, default 60),
# RUNDIR (directory whose Holmakefile INCLUDES select the CLT3_Prelude to test; mutate.py uses it).
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$PATH:$HOME/clh-tools/polyml/bin:$HOME/clh-tools/HOL/bin"
export HOL_NOCONFIG=1
GOLDEN=${GOLDEN:-$HERE/golden}
OUTDIR=${OUTDIR:-$HERE/out}
RUNDIR=${RUNDIR:-$HERE}
mkdir -p "$OUTDIR"
OUT=$OUTDIR/mismatches.txt
LOG=$OUTDIR/hol.log
export GOLDEN OUT
cp "$HERE/eval.sml" "$OUTDIR/eval_snapshot.sml"      # hol reads its script lazily from stdin: work on a copy
rm -f "$OUT" "$LOG" "$OUTDIR/rows.tsv"
# the trusted theories are loaded, not built, by eval.sml: build them here if this is a fresh clone (their .hol/ dirs are ignored by git and by verify.sh)
[ "$RUNDIR" != "$HERE" ] || { (cd "$HERE/../../trusted_t2" && Holmake --no_preexecs) && (cd "$HERE/../../trusted_t3" && Holmake --no_preexecs); } > "$OUTDIR/holmake.log" 2>&1 || { echo "Holmake failed (see $OUTDIR/holmake.log)"; exit 2; }
T0=$(date +%s)
(cd "$RUNDIR" && hol --maxheap 7000 < "$OUTDIR/eval_snapshot.sml" > "$LOG" 2>&1)
T1=$(date +%s)
grep -a -q '^> RULES-OK\|RULES-OK' "$LOG" || { echo "HOL did not start or the test-side lemmas failed (see $LOG)"; exit 2; }
grep -a '^ROW' "$LOG" | sort -t"$(printf '\t')" -k2,2 > "$OUTDIR/rows.tsv"
awk -F'\t' 'BEGIN{printf "%-28s %8s %10s %8s\n","function","#cases","#mismatch","sec"}
  {printf "%-28s %8d %10d %8s\n",$2,$3,$4,$5; n+=$3; m+=$4; r++} END{printf "%-28s %8d %10d   (%d functions)\n","TOTAL",n,m,r}' "$OUTDIR/rows.tsv"
echo "HOL wall time: $((T1-T0)) s  ($(grep -a '^DONE' "$LOG" | tr '\t' ' '))"
NROWS=$(wc -l < "$OUTDIR/rows.tsv")
NFILES=$(ls "$GOLDEN" | grep -c '\.tsv$')
MISM=$(awk -F'\t' '{m+=$4} END{print m+0}' "$OUTDIR/rows.tsv")
grep -a -q '^DONE' "$LOG" || { echo "INCOMPLETE: HOL stopped before the end (see $LOG)"; exit 3; }
if [ -z "$ONLY" ]; then
  [ "$NFILES" = 41 ] || { echo "INCOMPLETE: $NFILES golden files, expected 41"; exit 3; }
  [ "$NROWS" = "$NFILES" ] || { echo "INCOMPLETE: $NROWS of $NFILES golden files evaluated (see $LOG)"; exit 3; }
fi
[ "$NROWS" -gt 0 ] || { echo "INCOMPLETE: nothing evaluated"; exit 3; }
# the seven Char functions outside the exhaustively tested region (HOL theorems proved by eval.sml; see README)
NREG=$(grep -a -c "^REGION$(printf '\t').*$(printf '\t')PROVED" "$LOG")
echo "REGION theorems proved: $NREG of 7"
[ "$NREG" = 7 ] || { echo "REGION theorem(s) not proved: $(grep -a '^REGION' "$LOG" | grep -a -v PROVED | tr '\t\n' ' ;')"; MISM=$((MISM+1)); }
[ "$MISM" = 0 ] && echo "ALL EQUAL" && exit 0
echo "MISMATCHES: details in $OUT"; exit 1
