#!/bin/sh
# Regenerate golden/ (inputs and Lean's outputs) from the Lean checkout.  usage: sh harness/eval_t3/regen.sh      (needs `lake build` done in $LEAN; ~3 min)
#  golden/            erased-walk functions (Erased.lean over the T2 fixtures: real e2e declarations) + entry points of the block (EntryPts.lean)
#  golden_step/       (optional, STEP=1) per-declaration `declStep` resumed from the environment before each record, for e2e files < 12 KB (E2E.lean);
#                     EVAL is too slow to run it (docs/EVAL_REPORT_T3.md); run it by hand with  GOLDEN=golden_step ONLY=<file> TIMEOUT=3000 hol < eval.sml
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN=${LEAN:?set LEAN to a built checkout of con-leche at the commit of README.md}
T2=$HERE/../eval_t2
DYN=".lake/build/lib/libcon_x2dleche_ConLecheNative.so"
cat "$T2/Head.lean" "$T2/Fixtures.lean" "$T2/Cases.lean" "$HERE/Erased.lean" "$HERE/Main3.lean" > /tmp/EvalT3Erased.lean
cat "$T2/Head.lean" "$HERE/EntryPts.lean" > /tmp/EvalT3EP.lean
rm -rf "$HERE/golden" /tmp/golden_ep_tmp
(cd "$LEAN" && lake env lean --load-dynlib=$DYN --run /tmp/EvalT3Erased.lean "$LEAN/tests/e2e" "$HERE/golden" 2>&1 | grep -E "error|files=" -A6 | head -${LINES_MAX:-40})
(cd "$LEAN" && lake env lean --load-dynlib=$DYN --run /tmp/EvalT3EP.lean /tmp/golden_ep_tmp 2>&1 | grep -E "error|cases=" -A6 | head -${LINES_MAX:-40})
for f in /tmp/golden_ep_tmp/*.tsv; do [ "$(basename $f)" != pool.tsv ] && cp "$f" "$HERE/golden/"; done
if [ -n "$STEP" ]; then
  cat "$T2/Head.lean" "$HERE/E2E.lean" > /tmp/EvalT3E2E.lean
  FILES=$(cd "$LEAN/tests/e2e" && find . -name '*.ndjson' -size -12k | sed 's|./||;s|.ndjson||' | sort | tr '\n' ' ')
  rm -rf "$HERE/golden_step"
  (cd "$LEAN" && lake env lean --load-dynlib=$DYN --run /tmp/EvalT3E2E.lean "$LEAN/tests/e2e" "$HERE/golden_step" $FILES 2>&1 | grep -E "error" -A6 | head -20)
fi
# whole small streams through checkDecls (E2ESmall.lean) -> golden_e2e_small/e2e.tsv
cat "$T2/Head.lean" "$HERE/E2ESmall.lean" > /tmp/EvalT3E2ESmall.lean
mkdir -p "$HERE/golden_e2e_small"
(cd "$LEAN" && lake env lean --load-dynlib=$DYN --run /tmp/EvalT3E2ESmall.lean "$HERE/golden_e2e_small/e2e.tsv" 2>&1 | grep -E "error|cases=" -A6 | head -20)
