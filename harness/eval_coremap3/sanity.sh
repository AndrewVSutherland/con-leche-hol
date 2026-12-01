#!/bin/sh
# Sanity check of the probes: deliberately WRONG HOL translations (mkwrong.py -> wrong.tsv) evaluated against the same golden files.
# usage: sh harness/eval_coremap3/sanity.sh        (one HOL process, ~30 s)      writes SANITY_RESULT.txt
# exit 0 iff every wrong translation is noticed by at least one golden case of its probe.
HERE=$(cd "$(dirname "$0")" && pwd)
python3 "$HERE/mkwrong.py" > "$HERE/wrong.tsv" || exit 2
TEMPLATES="$HERE/wrong.tsv" OUTDIR="$HERE/out_sanity" USES=0 TIMEOUT=${TIMEOUT:-10} sh "$HERE/run.sh" > "$HERE/out_sanity.log" 2>&1
RC=$?
[ "$RC" = 1 ] || [ "$RC" = 0 ] || { cat "$HERE/out_sanity.log"; echo "sanity run failed (exit $RC)"; rm -f "$HERE/out_sanity.log"; exit 2; }
rm -f "$HERE/out_sanity.log"
# per wrong translation: mismatching cases whose HOL result is a VALUE (the others: EVAL did not reach a literal)
awk '/^MISMATCH / { k = $0; sub(/^MISMATCH /, "", k) } /^  hol:/ { if ($0 !~ /\?</ && $0 !~ /ERROR|EXN|TIMEOUT|NOT EVALUATED/) v[k]++ } END { for (k in v) printf "%s\t%d\n", k, v[k] }' \
  "$HERE/out_sanity/mismatches.txt" > "$HERE/out_sanity/byvalue.tsv"
{
  printf 'probe\twrong translation\twrong HOL term\tcases noticing / cases\tof which by a different VALUE\tnoticed\n'
  awk -F'\t' 'FILENAME ~ /byvalue/ { val[$1] = $2; next } FILENAME ~ /wrong/ { if (FNR > 1) tm[$1 "\t" $2] = $3; next }
    { k = $2 "\t" $3; printf "%s\t%s\t%s\t%d / %d\t%d\t%s\n", $2, $3, tm[k], $5, $4, val[$2 " [" $3 "]"] + 0, ($5 > 0 ? "yes" : "NO") }' \
    "$HERE/out_sanity/byvalue.tsv" "$HERE/wrong.tsv" "$HERE/out_sanity/rows.tsv"
} > "$HERE/SANITY_RESULT.txt"
cat "$HERE/SANITY_RESULT.txt"
N=$(($(wc -l < "$HERE/SANITY_RESULT.txt") - 1))
MISSED=$(awk -F'\t' 'NR > 1 && $6 == "NO"' "$HERE/SANITY_RESULT.txt" | wc -l)
echo "$((N - MISSED)) of $N wrong translations noticed"
[ "$MISSED" = 0 ]
