#!/bin/sh
# Evaluate every golden case with HOL4 (EVAL) and compare with Lean's S-expression.  usage: sh harness/eval_t2/run.sh
# exit 0 iff every case of every function is equal (1 = mismatch, 3 = some golden file was not evaluated).  Needs hol/Holmake (default
# $HOME/clh-tools) and the built trusted_t2 theories (Holmake in trusted_t2 first).
# Env: GOLDEN, OUT (mismatch details), LOG (prefix), ONLY=f1,f2, MAXCASES=n, BATCHES=k (default 16: k sequential HOL processes, each on every
# k-th golden file, JOBS=4 of them at a time, to keep each process under ~8 GB).
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$PATH:$HOME/clh-tools/HOL/bin:$HOME/clh-tools/polyml/bin"
GOLDEN=${GOLDEN:-$HERE/golden}
OUT=${OUT:-/tmp/eval_t2_mismatches.txt}
LOG=${LOG:-/tmp/eval_t2_hol}
BATCHES=${BATCHES:-16}
export GOLDEN
cd "$HERE" || exit 2
HMLOG=${HOLMAKE_LOG:-/tmp/eval_t2_holmake.log}
Holmake --no_preexecs > "$HMLOG" 2>&1 || { echo "Holmake failed (see $HMLOG)"; exit 2; }
if [ -n "$ONLY" ]; then ALL=$(echo "$ONLY" | tr ',' '\n'); else ALL=$(ls "$GOLDEN" | grep '\.tsv$' | grep -v '^pool.tsv$' | sed 's/\.tsv$//'); fi
NFILES=$(echo "$ALL" | wc -l)
rm -f "$OUT" "$LOG".*.log; : > "$OUT"
# the batches run JOBS at a time (default 4), each its own HOL process (runbatch.sh)
JOBS=${JOBS:-4}
export HERE GOLDEN OUT LOG BATCHES ALL
seq 0 $((BATCHES-1)) | xargs -P "$JOBS" -I{} sh "$HERE/runbatch.sh" {}
for f in "$OUT".[0-9]*; do [ -f "$f" ] && cat "$f" >> "$OUT" && rm -f "$f"; done
cat "$LOG".*.log | grep -a '^ROW' | sort -t"$(printf '\t')" -k2,2 > "$LOG.rows"
awk -F'\t' 'BEGIN{printf "%-36s %8s %10s %8s\n","function","#inputs","#mismatch","sec"}
  {printf "%-36s %8d %10d %8s\n",$2,$3,$4,$5; n+=$3; m+=$4; r++} END{printf "%-36s %8d %10d   (%d functions)\n","TOTAL",n,m,r}' "$LOG.rows"
NROWS=$(wc -l < "$LOG.rows")
MISM=$(awk -F'\t' '$2 !~ /^PROBE_KNOWN_/ {m+=$4} END{print m+0}' "$LOG.rows")
# PROBE_KNOWN_* = documented deviations of a HOL4 library function from Lean core (docs/EVAL_REPORT_T2.md); they must still deviate
awk -F'\t' '$2 ~ /^PROBE_KNOWN_/ {print "known deviation (not a failure): "$2": "$4"/"$3" cases deviate"}' "$LOG.rows"
awk -F'\t' '$2 ~ /^PROBE_KNOWN_/ && $4==0 {print "NOTE: "$2" no longer deviates"}' "$LOG.rows"
if [ "$NROWS" != "$NFILES" ]; then echo "INCOMPLETE: $NROWS of $NFILES golden files evaluated (see $LOG.*.log)"; exit 3; fi
[ "$MISM" = 0 ] && echo "ALL EQUAL" && exit 0
echo "MISMATCHES: details in $OUT"; exit 1
