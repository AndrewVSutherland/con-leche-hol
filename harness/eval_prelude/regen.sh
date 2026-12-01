#!/bin/sh
# Regenerate golden/ (inputs and the REAL Lean functions' outputs) from the Lean checkout.  usage: sh harness/eval_prelude/regen.sh   (~1 min)
# Needs the built con-leche checkout (Lean 4.36.0; no `lake build` is run).  The combined Lean file is written to gen/ inside this directory:
# a path that contains "/-" breaks Lean when it appears in a comment.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN=${LEAN:?set LEAN to a built checkout of con-leche at the commit of README.md}
DYN=".lake/build/lib/libcon_x2dleche_ConLecheNative.so"
mkdir -p "$HERE/gen"
cat "$HERE/Imports.lean" "$HERE/../eval_t2/Head.lean" "$HERE/Prelude.lean" > "$HERE/gen/EvalPrelude.lean"
rm -rf "$HERE/golden"
(cd "$LEAN" && lake env lean --load-dynlib=$DYN --run "$HERE/gen/EvalPrelude.lean" "$HERE/golden")
rm -rf "$HERE/gen"
