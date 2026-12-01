#!/bin/sh
# Regenerate golden/ (inputs and Lean's outputs) from the Lean checkout.
# usage: sh harness/eval/regen.sh [--fixtures]   (--fixtures also re-translates tests/e2e into Fixtures.lean; needs python3)
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN=${LEAN:?set LEAN to a built checkout of con-leche at the commit of README.md}
if [ "$1" = "--fixtures" ]; then python3 "$HERE/ndjson2fx.py" "$LEAN/tests/e2e" "$HERE/Fixtures.lean"; fi
cat "$HERE/Head.lean" "$HERE/Fixtures.lean" "$HERE/Main.lean" > /tmp/EvalAll.lean
rm -rf "$HERE/golden"
(cd "$LEAN" && GOLDEN_DIR="$HERE/golden" lake env lean /tmp/EvalAll.lean 2>&1 | grep -E "error|cases," )
