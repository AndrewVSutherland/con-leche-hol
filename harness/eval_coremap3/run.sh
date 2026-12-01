#!/bin/sh
# HOL4 side: evaluate, for every golden case, the HOL term that harness/t3/coremap3.py produces for the entry, and compare with Lean's result.
# usage: sh harness/eval_coremap3/run.sh                      (one HOL process, ~2 min)
# exit 0 iff every case of every probe is equal;  1 = some case differs;  3 = incomplete (a probe was not evaluated, a template has no golden
# file or a golden file has no template);  2 = HOL did not start, or templates.tsv is not what mktemplates.py derives from the table now.
# Details of every differing case: out/mismatches.txt; log: out/hol.log; per-probe table: out/rows.tsv; parsed templates: out/templates_parsed.tsv.
# Needs hol on PATH (default: the tools under $HOME/clh-tools); builds trusted_t2 + trusted_t3 with Holmake if they are not built yet.
# Env: GOLDEN, OUTDIR, TEMPLATES (default templates.tsv; wrong.tsv = the sanity check, see sanity.sh), ONLY=id1,id2, MAXCASES=n, TIMEOUT=s (per case,
# default 60), USES=0 (skip the count of template instances in the stored T3 theorems), NOCHAR=1 / NOFMAP=1 (leave out test-side EVAL rules).
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$PATH:$HOME/clh-tools/polyml/bin:$HOME/clh-tools/HOL/bin"
export HOL_NOCONFIG=1
GOLDEN=${GOLDEN:-$HERE/golden}
OUTDIR=${OUTDIR:-$HERE/out}
TEMPLATES=${TEMPLATES:-$HERE/templates.tsv}
mkdir -p "$OUTDIR"
OUT=$OUTDIR/mismatches.txt
LOG=$OUTDIR/hol.log
TAB=$(printf '\t')
# the templates must be what the table produces now (mktemplates.py runs the generator's own translation on the table)
if [ "$TEMPLATES" = "$HERE/templates.tsv" ]; then
  python3 "$HERE/mktemplates.py" > "$OUTDIR/templates.now.tsv" || { echo "mktemplates.py failed"; exit 2; }
  cmp -s "$OUTDIR/templates.now.tsv" "$HERE/templates.tsv" || { echo "templates.tsv differs from the table's current output (diff $OUTDIR/templates.now.tsv $HERE/templates.tsv)"; exit 2; }
fi
THEORIES=$(ls "$HERE"/../../trusted_t3/CLT3_*Script.sml | sed 's|.*/||; s|Script\.sml$|Theory|' | tr '\n' ',')
export GOLDEN OUT TEMPLATES THEORIES
cp "$HERE/eval.sml" "$OUTDIR/eval_snapshot.sml"      # hol reads its script lazily from stdin: work on a copy
rm -f "$OUT" "$LOG" "$OUTDIR/rows.tsv"
T0=$(date +%s)
# the trusted theories are loaded, not built, by eval.sml: build them here if this is a fresh clone (their .hol/ dirs are ignored by git and by verify.sh)
{ (cd "$HERE/../../trusted_t2" && Holmake --no_preexecs) && (cd "$HERE/../../trusted_t3" && Holmake --no_preexecs); } > "$OUTDIR/holmake.log" 2>&1 || { echo "Holmake failed (see $OUTDIR/holmake.log)"; exit 2; }
(cd "$HERE" && hol --maxheap 7000 < "$OUTDIR/eval_snapshot.sml" > "$LOG" 2>&1)
T1=$(date +%s)
grep -a -q 'RULES-OK' "$LOG" || { echo "HOL did not start or the test-side lemmas failed (see $LOG)"; exit 2; }
grep -a '^TEMPLATE' "$LOG" > "$OUTDIR/templates_parsed.tsv"
grep -a '^USES' "$LOG" > "$OUTDIR/uses.tsv"
grep -a '^ROW' "$LOG" > "$OUTDIR/rows.tsv"
awk -F'\t' 'BEGIN{printf "%-42s %-34s %7s %9s %7s\n","probe","variant","#cases","#mismatch","sec"}
  {printf "%-42s %-34s %7d %9d %7s\n",$2,$3,$4,$5,$6; n+=$4; m+=$5; r++} END{printf "%-42s %-34s %7d %9d   (%d rows)\n","TOTAL","",n,m,r}' "$OUTDIR/rows.tsv"
echo "HOL wall time: $((T1-T0)) s  ($(grep -a '^DONE' "$LOG" | tr '\t' ' '))"
grep -a -q '^DONE' "$LOG" || { echo "INCOMPLETE: HOL stopped before the end (see $LOG)"; exit 3; }
MISM=$(awk -F'\t' '{m+=$5} END{print m+0}' "$OUTDIR/rows.tsv")
if [ -z "$ONLY" ]; then
  NT=$(($(wc -l < "$TEMPLATES") - 1))
  NR=$(wc -l < "$OUTDIR/rows.tsv")
  [ "$NR" = "$NT" ] || { echo "INCOMPLETE: $NR of $NT template rows evaluated (see $LOG)"; exit 3; }
  EMPTY=$(awk -F'\t' '$4 == 0 {printf "%s ", $2}' "$OUTDIR/rows.tsv")
  [ -z "$EMPTY" ] || { echo "INCOMPLETE: no golden case for: $EMPTY"; exit 3; }
  if [ "$TEMPLATES" = "$HERE/templates.tsv" ]; then
    for f in "$GOLDEN"/*.tsv; do
      id=$(basename "$f" .tsv)
      cut -f2 "$OUTDIR/rows.tsv" | grep -q -x -F -- "$id" || { echo "INCOMPLETE: golden file without a template: $id"; exit 3; }
    done
  fi
fi
[ "$MISM" = 0 ] && echo "ALL EQUAL" && exit 0
echo "MISMATCHES: details in $OUT"; exit 1
