#!/bin/sh
# regen_check.sh LEAN_CHECKOUT [WORKDIR]  -- "the generated trusted theories are the generator's output on Lean's elaborated terms",
# runnable from a clean clone on any machine.  The exporters and generators read and write fixed paths (/root/con-leche-hol/...,
# /root/graph/T{2,3}.jsonl, /root/lean/con-leche); this script runs them on a copy with those paths redirected.
# LEAN_CHECKOUT: con-leche at the pinned commit (README.md), built:  lake build ConLeche.Model.PureChecker
# Steps, for T2 and T3:
#   1. rerun harness/t<N>/Export.lean with Lean and compare its output with the committed harness/t<N>/export.jsonl;
#   2. rebuild the declaration-range file from Lean's own declaration ranges (harness/Ranges.lean.in);
#   3. rerun the generator (harness/t2/gen.py, harness/t3/gen3.py) and compare every generated file with trusted_t<N>/;
# for T4: the same with the roots of harness/t4/roots.txt (the consistency theorems): what the generator ADDS to trusted_t3/ must be trusted_t4/;
# and for T3:  4. rerun harness/t3/Erasure.lean and compare with docs/check_t3/ERASED_EQUATIONS.txt.
# Everything runs on a copy in WORKDIR (default: a new directory under $HOME); the repository is not modified.
# exit 0 iff every comparison is "identical"; the frozen files that are NOT generated (hand-written) are listed.
set -u
[ $# -ge 1 ] || { sed -n 2,11p "$0"; exit 2; }
ROOT=$(cd "$(dirname "$0")/.." && pwd)
LEAN=$(cd "$1" && pwd) || exit 2
W=${2:-$(mktemp -d "$HOME/clh-regen.XXXXXX")}; mkdir -p "$W" && W=$(cd "$W" && pwd)
# the work path is pasted into Lean doc comments: it must not contain a comment opener
case "$W" in */-*) echo "WORKDIR must not contain '/-' (Lean comment opener): $W"; exit 2;; esac
rc=0
say() { printf '%s\n' "$*"; }
res() { if [ "$1" = 0 ]; then say "  [identical] $2"; else say "  [DIFFERS]   $2"; rc=1; fi; }

rm -rf "$W/copy"; mkdir -p "$W/copy"
(cd "$ROOT" && tar --exclude=.git --exclude=.hol --exclude='*Theory.*' --exclude='verify-logs-*' --exclude='cl-base-heap*' -cf - .) | tar -C "$W/copy" -xf -
C="$W/copy"
for f in harness/t2/gen.py harness/t3/gen3.py; do
  sed -i "s#/root/graph/T2.jsonl#$W/T2.jsonl#g; s#/root/graph/T3.jsonl#$W/T3.jsonl#g; s#/root/lean/con-leche#$LEAN#g" "$C/$f"
done

for N in 2 3; do
  say "== T$N =="
  E="$C/harness/t$N"
  sed "s#/root/con-leche-hol/#$C/#g" "$ROOT/harness/t$N/Export.lean" > "$W/Export$N.lean"
  rm -f "$E/export.jsonl"
  (cd "$LEAN" && lake env lean "$W/Export$N.lean") > "$W/export$N.log" 2>&1 || { say "  Lean failed on Export.lean (see $W/export$N.log)"; rc=1; }
  cmp -s "$E/export.jsonl" "$ROOT/harness/t$N/export.jsonl"; res $? "harness/t$N/export.jsonl = output of Export.lean on $(git -C "$LEAN" rev-parse --short HEAD 2>/dev/null)"
  { grep '^import' "$ROOT/harness/t$N/Export.lean"; sed "s#@OUT@#$W/T$N.jsonl#" "$ROOT/harness/Ranges.lean.in"; } > "$W/Ranges$N.lean"
  (cd "$LEAN" && lake env lean "$W/Ranges$N.lean") > "$W/ranges$N.log" 2>&1 || { say "  Lean failed on Ranges.lean (see $W/ranges$N.log)"; rc=1; }
  if [ "$N" = 2 ]; then gen=harness/t2/gen.py; else gen=harness/t3/gen3.py; fi
  rm -rf "$W/out$N"
  (cd "$C" && python3 "$gen" "$W/out$N") > "$W/gen$N.log" 2>&1 || { say "  generator failed (see $W/gen$N.log)"; rc=1; }
  say "  generator: $(tail -1 "$W/gen$N.log")"
  n=0; bad=""
  for f in "$W/out$N"/*; do [ -e "$f" ] || continue; b=$(basename "$f"); n=$((n + 1))
    cmp -s "$f" "$ROOT/trusted_t$N/$b" || bad="$bad $b"; done
  [ "$n" -gt 0 ] && [ -z "$bad" ]; res $? "trusted_t$N/: $n generated files = output of $gen${bad:+ (differ:$bad)}"
  hand=""; for f in "$ROOT/trusted_t$N"/*; do b=$(basename "$f"); [ -e "$W/out$N/$b" ] || hand="$hand $b"; done
  say "  not generated (hand-written or bookkeeping):$hand"
done
say "== T4 (consistency theorems): trusted_t4/ = what the T3 generator adds for the roots of harness/t4/roots.txt =="
cp "$ROOT/harness/t4/roots.txt" "$C/harness/t3/roots.txt"
{ cat "$ROOT/harness/t4/extra_imports.txt"; sed "s#/root/con-leche-hol/#$C/#g" "$ROOT/harness/t3/Export.lean"; } > "$W/Export4.lean"
rm -f "$C/harness/t3/export.jsonl"
(cd "$LEAN" && lake env lean "$W/Export4.lean") > "$W/export4.log" 2>&1 || { say "  Lean failed on Export.lean with the T4 roots (see $W/export4.log)"; rc=1; }
{ cat "$ROOT/harness/t4/extra_imports.txt"; grep '^import' "$ROOT/harness/t3/Export.lean"; sed "s#@OUT@#$W/T3.jsonl#" "$ROOT/harness/Ranges.lean.in"; } > "$W/Ranges4.lean"
(cd "$LEAN" && lake env lean "$W/Ranges4.lean") > "$W/ranges4.log" 2>&1 || { say "  Lean failed on Ranges.lean (see $W/ranges4.log)"; rc=1; }
rm -rf "$W/out4"
(cd "$C" && python3 harness/t3/gen3.py "$W/out4") > "$W/gen4.log" 2>&1 || { say "  generator failed (see $W/gen4.log)"; rc=1; }
say "  generator: $(tail -1 "$W/gen4.log")"
t4=$(python3 "$ROOT/harness/t4/t4_from_gen.py" "$W/out4" "$ROOT/trusted_t3" --check "$ROOT/trusted_t4" 2>&1); res $? "trusted_t4/CLT4_IsModelBasisScript.sml and the generated part of trusted_t4/TOP_STATEMENTS.txt: $(echo "$t4" | tail -1)"
say "  not generated: the two COMPOSED statements of trusted_t4/TOP_STATEMENTS.txt (harness/t4/composed_statements.txt, hand-written)"
say "== T3: the 21 Lean-proved erased equations =="
(cd "$LEAN" && lake env lean "$ROOT/harness/t3/Erasure.lean") > "$W/ERASED_EQUATIONS.txt" 2> "$W/erasure.log" || { say "  Lean failed on Erasure.lean (see $W/erasure.log)"; rc=1; }
cmp -s "$W/ERASED_EQUATIONS.txt" "$ROOT/docs/check_t3/ERASED_EQUATIONS.txt"; res $? "docs/check_t3/ERASED_EQUATIONS.txt = output of Erasure.lean ($(grep -c '^theorem' "$W/ERASED_EQUATIONS.txt") theorems; axioms: $(grep '^-- axioms' "$W/ERASED_EQUATIONS.txt" | sort -u | tr '\n' ' '))"
say "work directory: $W"
[ $rc = 0 ] && say "REGEN CHECK: PASS" || say "REGEN CHECK: FAIL"
exit $rc
