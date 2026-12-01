#!/bin/sh
# one batch of run.sh: HOL process on every BATCHES-th golden file (env: HERE GOLDEN OUT LOG BATCHES ALL SNAP); usage: runbatch.sh b
b=$1
SEL=$(echo "$ALL" | awk -v b="$b" -v k="$BATCHES" 'NR % k == b' | tr '\n' ',' | sed 's/,$//')
[ -n "$TRACEOUT" ] && export TRACEOUT="$TRACEOUT.$b"
[ -n "$SEL" ] && ONLY="$SEL" OUT="$OUT.$b" hol --maxheap 7000 < "$SNAP" > "$LOG.$b.log" 2>&1
