#!/bin/sh
# Regenerate golden/ (inputs and the REAL Lean core functions' results) from the Lean checkout.
# usage: LEAN=<built con-leche checkout, Lean 4.36.0> sh harness/eval_coremap3/regen.sh        (~15 s; no `lake build` is run)
# The combined Lean file is written to gen/ inside this directory: a path that contains "/-" breaks Lean when it appears in a comment.
# Lean's standard error goes to golden/LEAN_STDERR.txt: `Array.set!` with an index out of range prints "Error: index out of bounds" at run
# time (a panic message; the array is returned unchanged, which is also the value of the logical definition).  LEAN_BACKTRACE=0 keeps the
# run time's stack trace out of that file.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN=${LEAN:?set LEAN to a built checkout of con-leche (the commit of README.md)}
DYN=".lake/build/lib/libcon_x2dleche_ConLecheNative.so"
mkdir -p "$HERE/gen"
cat "$HERE/Imports.lean" "$HERE/../eval_t2/Head.lean" "$HERE/Probes3.lean" > "$HERE/gen/EvalCoremap3.lean"
rm -rf "$HERE/golden"
mkdir -p "$HERE/golden"
(cd "$LEAN" && LEAN_BACKTRACE=0 lake env lean --load-dynlib=$DYN --run "$HERE/gen/EvalCoremap3.lean" "$HERE/golden" 2> "$HERE/gen/stderr.txt") || { cat "$HERE/gen/stderr.txt"; exit 1; }
sort "$HERE/gen/stderr.txt" | uniq -c > "$HERE/golden/LEAN_STDERR.txt"
# the class instances the probe expressions resolve to (to compare with INSTANCES_CHECKER.txt, written by instances.py)
cp "$HERE/Instances.lean" "$HERE/gen/Instances.lean"
(cd "$LEAN" && lake env lean "$HERE/gen/Instances.lean") | sed "s|$HERE/gen/||" > "$HERE/golden/INSTANCES_PROBES.txt"
python3 "$HERE/instances.py" > "$HERE/INSTANCES_CHECKER.txt"
rm -rf "$HERE/gen"
