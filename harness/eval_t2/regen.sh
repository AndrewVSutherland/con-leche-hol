#!/bin/sh
# Regenerate golden/ (inputs, Lean's outputs, provenance.tsv) from the Lean checkout.  usage: sh harness/eval_t2/regen.sh
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN=${LEAN:?set LEAN to a built checkout of con-leche at the commit of README.md}
cat "$HERE/Head.lean" "$HERE/Fixtures.lean" "$HERE/Cases.lean" "$HERE/Cases2.lean" "$HERE/Cases0.lean" "$HERE/Probes.lean" "$HERE/CasesProp.lean" "$HERE/Main.lean" > /tmp/EvalT2All.lean
rm -rf "$HERE/golden"
(cd "$LEAN" && lake env lean --load-dynlib=.lake/build/lib/libcon_x2dleche_ConLecheNative.so --run /tmp/EvalT2All.lean "$LEAN/tests/e2e" "$HERE/golden" 2>&1 | grep -E "error|files=|rror:" -A6 | head -${LINES_MAX:-60})
