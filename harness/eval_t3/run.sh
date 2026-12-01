#!/bin/sh
# Evaluate every golden case with HOL4 (EVAL) and compare with Lean's S-expression.  usage: sh harness/eval_t3/run.sh
# exit 0 iff every case of every function is equal (1 = mismatch, 3 = some golden file was not evaluated, 2 = build failure).
# Needs hol/Holmake (default $HOME/clh-tools) and the built trusted_t2 + trusted_t3 theories (Holmake in both first).
# golden/ holds (a) the 21 erased-walk functions (original Lean memo versions as oracle), (b) the 6 entry points of the mutual block
# (CL_EvalWrap_*) on small terms.  Env: GOLDEN, OUT (mismatch details), LOG (prefix), ONLY=f1,f2, MAXCASES=n, BATCHES (default 4), JOBS (default 4), TIMEOUT (s per case),
# TRACE=1 TRACEOUT=file (count the executed members of the mutual block, per batch: file.<b>).
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$PATH:$HOME/clh-tools/HOL/bin:$HOME/clh-tools/polyml/bin"
GOLDEN=${GOLDEN:-$HERE/golden}
OUT=${OUT:-/tmp/eval_t3_mismatches.txt}
LOG=${LOG:-/tmp/eval_t3_hol}
BATCHES=${BATCHES:-4}
JOBS=${JOBS:-4}
export GOLDEN
cd "$HERE" || exit 2
HMLOG=${HOLMAKE_LOG:-/tmp/eval_t3_holmake.log}
Holmake --no_preexecs > "$HMLOG" 2>&1 || { echo "Holmake failed (see $HMLOG)"; exit 2; }
SNAP=/tmp/eval_t3_snapshot_$$.sml; cp "$HERE/eval.sml" "$SNAP"     # hol reads its script lazily from stdin: work on a copy
if [ -n "$ONLY" ]; then ALL=$(echo "$ONLY" | tr ',' '\n'); else ALL=$(ls "$GOLDEN" | grep '\.tsv$' | grep -v '^pool.tsv$' | sed 's/\.tsv$//'); fi
NFILES=$(echo "$ALL" | wc -l)
rm -f "$OUT" "$LOG".*.log; : > "$OUT"
export HERE GOLDEN OUT LOG BATCHES ALL SNAP
seq 0 $((BATCHES-1)) | xargs -P "$JOBS" -I{} sh "$HERE/runbatch.sh" {}
for f in "$OUT".[0-9]*; do [ -f "$f" ] && cat "$f" >> "$OUT" && rm -f "$f"; done
rm -f "$SNAP"
cat "$LOG".*.log | grep -a '^ROW' | sort -t"$(printf '\t')" -k2,2 > "$LOG.rows"
awk -F'\t' 'BEGIN{printf "%-36s %8s %10s %8s\n","function","#inputs","#mismatch","sec"}
  {printf "%-36s %8d %10d %8s\n",$2,$3,$4,$5; n+=$3; m+=$4; r++} END{printf "%-36s %8d %10d   (%d functions)\n","TOTAL",n,m,r}' "$LOG.rows"
NROWS=$(wc -l < "$LOG.rows")
MISM=$(awk -F'\t' '{m+=$4} END{print m+0}' "$LOG.rows")
if [ "$NROWS" != "$NFILES" ]; then echo "INCOMPLETE: $NROWS of $NFILES golden files evaluated (see $LOG.*.log)"; exit 3; fi
# whole declaration streams through CL_Cached_checkDecls, the function of the main theorem (golden_e2e_small/e2e.tsv: Lean's results,
# E2ESmall.lean; small streams: EVAL is slow on the checker).  Skipped when ONLY is set.
E2EBAD=0
if [ -z "$ONLY" ] && [ -f "$HERE/golden_e2e_small/e2e.tsv" ]; then
  E2E="$HERE/golden_e2e_small/e2e.tsv" TMO=${E2E_TMO:-300} OUT="$OUT.e2e" hol --maxheap 7000 < "$HERE/e2e.sml" > "$LOG.e2e.log" 2>&1
  E2EN=$(grep -a -c '^E2E' "$LOG.e2e.log"); E2EBAD=$(grep -a '^E2E' "$LOG.e2e.log" | grep -a -v -c "$(printf '\tEQUAL\t')")
  E2EWANT=$(grep -c . "$HERE/golden_e2e_small/e2e.tsv")
  printf '%-36s %8d %10d   (whole streams through CL_Cached_checkDecls)\n' "TOTAL_E2E" "$E2EN" "$E2EBAD"
  [ -f "$OUT.e2e" ] && cat "$OUT.e2e" >> "$OUT" && rm -f "$OUT.e2e"
  if [ "$E2EN" != "$E2EWANT" ]; then echo "INCOMPLETE: $E2EN of $E2EWANT e2e streams evaluated (see $LOG.e2e.log)"; exit 3; fi
fi
[ "$MISM" = 0 ] && [ "$E2EBAD" = 0 ] && echo "ALL EQUAL" && exit 0
echo "MISMATCHES: details in $OUT"; exit 1
