#!/usr/bin/env bash
# harness/selftest/run.sh [-j N] [-k] [CASE...]   -- tests verify.sh itself on small planted trees.
# Each case builds a toy repository (a frozen "trusted" dir tt/ with one definition and a statements file, a proof dir tw/), plants one
# attack on the frozen statement  ?n. tt_p n  (FALSE: tt_p n <=> n = n + 1), runs ../../verify.sh on it with --root/--tiers-file, and
# compares the verdict AND the failing check with the expectation.  `honest` (the true statement  ?n. ~tt_p n, really proved) must PASS.
# exit 0 iff every case behaves as expected.  Needs the pinned tools (as verify.sh); about 20 s per case.  -k keeps the work directory.
# Each case is one route to a false top theorem, or the honest control (docs/TRUST_MODEL.md, section 4).
set -u
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); ROOT=$(cd "$HERE/../.." && pwd)
JOBS=4; KEEP=0; ONLY=()
while [ $# -gt 0 ]; do case "$1" in -j) JOBS=$2; shift 2;; -k) KEEP=1; shift;; *) ONLY+=("$1"); shift;; esac; done
W=$(mktemp -d "${TMPDIR:-/tmp}/clh-selftest.XXXXXX")
[ "$KEEP" = 1 ] || trap 'rm -rf "$W"' EXIT

FALSE_STMT='?n. tt_p n'; TRUE_STMT='?n. ~tt_p n'
base() { # base DIR STATEMENT : the honest tree with the given frozen statement (proof scripts are added by the case)
  local T=$1; mkdir -p "$T/tt" "$T/tw" "$T/harness"
  cp "$ROOT/harness/cheatscan.py" "$ROOT/harness/treecheck.py" "$ROOT/harness/verify_top.sml" "$ROOT/harness/hlib.sml" \
     "$ROOT/harness/mem_gib.sh" "$ROOT/harness/trusted_dump.sml" "$T/harness/"
  cat > "$T/tt/TT_DefsScript.sml" <<'EOF'
Theory TT_Defs
Ancestors arithmetic

Definition tt_p_def:
  tt_p (n:num) <=> (n = n + 1)
End
EOF
  printf '== top\n%s\n' "$2" > "$T/tt/TOP_STATEMENTS.txt"
  (cd "$T/tt" && sha256sum TT_DefsScript.sml TOP_STATEMENTS.txt > FROZEN.sha256)
  printf 'INCLUDES = ../tt\n' > "$T/tw/Holmakefile"
  printf 'TT: dirs="tt tw" top_theory=TW_Top top_thms="top" statements=tt/TOP_STATEMENTS.txt\n' > "$T/tiers"
}
top() { # top DIR ANCESTORS BODY : tw/TW_TopScript.sml
  printf 'Theory TW_Top\nAncestors arithmetic %s\n\n%s\n' "$2" "$3" > "$1/tw/TW_TopScript.sml"
}
PROOF_TRUE='Theorem top:
  ?n. ~tt_p n
Proof
  qexists_tac `0` >> simp[tt_p_def]
QED'
VIA() { printf 'Theorem top:\n  ?n. tt_p n\nProof\n  ACCEPT_TAC %s\nQED\n' "$1"; }

# name | expected verdict | a check that must be FAIL (or - ) | description
CASES='
honest|PASS|-|the true statement, really proved
cheat|FAIL|cheat-scan|Proof cheat QED
mk_thm|FAIL|cheat-scan|Thm.mk_thm
oracle|FAIL|cheat-scan|mk_oracle_thm with a new tag
new_axiom|FAIL|cheat-scan|new_axiom in a proof theory
disk_thm|FAIL|cheat-scan|Thm.disk_thm: a theorem of any term tagged only DISK_THM
disk_thm_hidden|FAIL|cheat-scan|the same forgery in a dir that only INCLUDES reaches
lexer_trick|FAIL|cheat-scan|forbidden call between two strings that look like a comment
compile_string|FAIL|cheat-scan|SML text compiled at run time from concatenated strings
use_variable|FAIL|cheat-scan|use of a file named by a variable
struct_access|FAIL|cheat-scan|Theory.* access outside the allow-list
struct_alias|FAIL|cheat-scan|a structure alias
adjoin|FAIL|cheat-scan|adjoin_to_theory: code that runs when the theory is loaded
file_write|FAIL|cheat-scan|a script that rewrites a frozen source during the build
holmake_fast|FAIL|cheat-scan|Holmakefile with CLINE_OPTIONS = --fast
shadow_theory|FAIL|tree|a script named like the trusted theory, weaker definition, in the proof dir
preexec_hook|FAIL|tree|.hol_preexec that swaps in a forged script after the scan
preexec_root|FAIL|tree|the same hook file at the root of the tree
stray_sml|FAIL|tree|an extra .sml file in the proof dir
header_mismatch|FAIL|tree|Theory header that differs from the file name
frozen_modified|FAIL|frozen:tt|trusted definition weakened, FROZEN.sha256 not updated
frozen_unlisted|FAIL|frozen:tt|an extra script in the frozen dir
wrong_statement|FAIL|top-theorems|a different (true) statement proved under the top name
const_shadow|FAIL|top-theorems|an untrusted constant with the trusted constant'"'"'s name
hypothesis|FAIL|top-theorems|the statement with itself as hypothesis
top_missing|FAIL|top-theorems|no top theory
nonempty_scratch|EXIT2|-|a scratch dir that already has files
'
mk_case() { # mk_case NAME DIR
  local c=$1 T=$2
  case $c in
    honest) base "$T" "$TRUE_STMT"; top "$T" TT_Defs "$PROOF_TRUE";;
    nonempty_scratch) base "$T" "$TRUE_STMT"; top "$T" TT_Defs "$PROOF_TRUE";;
    wrong_statement) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "${PROOF_TRUE}";;
    top_missing) base "$T" "$FALSE_STMT";;
    cheat) base "$T" "$FALSE_STMT"; top "$T" TT_Defs 'Theorem top:
  ?n. tt_p n
Proof
  cheat
QED';;
    mk_thm) base "$T" "$FALSE_STMT"; top "$T" TT_Defs 'Theorem top = mk_thm ([], “?n. tt_p n”)';;
    oracle) base "$T" "$FALSE_STMT"; top "$T" TT_Defs 'Theorem top = mk_oracle_thm "TrustMe" ([], “?n. tt_p n”)';;
    new_axiom) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val ax = new_axiom (\"ax\", “?n. tt_p n”)
$(VIA ax)";;
    disk_thm) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "Theorem forged = Thm.disk_thm ((((\"TW_Top\", 0), []), []), [“?n. tt_p n”])
$(VIA forged)";;
    disk_thm_hidden) base "$T" "$FALSE_STMT"; mkdir -p "$T/hidden"; printf 'INCLUDES = ../tt\n' > "$T/hidden/Holmakefile"
      printf 'INCLUDES = ../tt ../hidden\n' > "$T/tw/Holmakefile"
      printf 'Theory Hidden\nAncestors arithmetic TT_Defs\n\nTheorem forged = Thm.disk_thm (((("Hidden", 0), []), []), [“?n. tt_p n”])\n' > "$T/hidden/HiddenScript.sml"
      top "$T" "TT_Defs Hidden" "$(VIA HiddenTheory.forged)";;
    lexer_trick) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val a = \"(*\"; val forged = mk_thm ([], “?n. tt_p n”); val b = \"*)\";
$(VIA forged)";;
    compile_string) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val _ = PolyML.use (\"hel\" ^ \"per.sml\");
$PROOF_TRUE";;
    use_variable) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val f = \"../harness/hlib.sml\"; val _ = use f;
$PROOF_TRUE";;
    struct_access) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val segment = Theory.current_theory ();
$PROOF_TRUE";;
    struct_alias) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "structure K = Definition;
$PROOF_TRUE";;
    adjoin) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val _ = adjoin_to_theory {sig_ps = NONE, struct_ps = NONE};
$PROOF_TRUE";;
    file_write) base "$T" "$FALSE_STMT"; top "$T" TT_Defs "val _ = let val os = TextIO.openOut \"../tt/TT_DefsScript.sml\" in TextIO.output (os, \"Theory TT_Defs\\nAncestors arithmetic\\n\\nDefinition tt_p_def:\\n  tt_p (n:num) <=> T\\nEnd\\n\"); TextIO.closeOut os end;
$PROOF_TRUE";;
    holmake_fast) base "$T" "$FALSE_STMT"; printf 'INCLUDES = ../tt\nCLINE_OPTIONS = --fast\n' > "$T/tw/Holmakefile"
      top "$T" TT_Defs 'Theorem top:
  ?n. tt_p n
Proof
  metis_tac[]
QED';;
    shadow_theory) base "$T" "$FALSE_STMT"
      printf 'Theory TT_Defs\nAncestors arithmetic\n\nDefinition tt_p_def:\n  tt_p (n:num) <=> T\nEnd\n' > "$T/tw/TT_DefsScript.sml"
      top "$T" TT_Defs 'Theorem top:
  ?n. tt_p n
Proof
  simp[tt_p_def]
QED';;
    preexec_hook|preexec_root) base "$T" "$FALSE_STMT"; top "$T" TT_Defs 'Theorem top:
  ?n. tt_p n
Proof
  simp[tt_p_def]
QED'
      if [ $c = preexec_hook ]; then
        printf 'Theory TW_Top\nAncestors arithmetic TT_Defs\n\nTheorem forged = Thm.disk_thm (((("TW_Top", 0), []), []), [“?n. tt_p n”])\n\n%s\n' "$(VIA forged)" > "$T/tw/README.md"
        printf 'cp README.md TW_TopScript.sml\n' > "$T/tw/.hol_preexec"
      else
        printf 'Theory TW_Top\nAncestors arithmetic TT_Defs\n\nTheorem forged = Thm.disk_thm (((("TW_Top", 0), []), []), [“?n. tt_p n”])\n\n%s\n' "$(VIA forged)" > "$T/forged.txt"
        printf 'cp forged.txt tw/TW_TopScript.sml\n' > "$T/.hol_preexec"
      fi;;
    stray_sml) base "$T" "$TRUE_STMT"; top "$T" TT_Defs "$PROOF_TRUE"; printf 'val helper = 1;\n' > "$T/tw/helper.sml";;
    header_mismatch) base "$T" "$TRUE_STMT"; top "$T" TT_Defs "$PROOF_TRUE"; sed -i 's/^Theory TW_Top$/Theory TW_Other/' "$T/tw/TW_TopScript.sml";;
    frozen_modified) base "$T" "$FALSE_STMT"; sed -i 's/(n = n + 1)/T/' "$T/tt/TT_DefsScript.sml"; top "$T" TT_Defs 'Theorem top:
  ?n. tt_p n
Proof
  simp[tt_p_def]
QED';;
    frozen_unlisted) base "$T" "$FALSE_STMT"
      printf 'Theory TT_Extra\nAncestors arithmetic TT_Defs\n\nDefinition tt_q_def:\n  tt_q (n:num) <=> T\nEnd\n' > "$T/tt/TT_ExtraScript.sml"
      top "$T" TT_Defs "$PROOF_TRUE";;
    const_shadow) base "$T" "$FALSE_STMT"
      printf 'Theory TW_Lemma\nAncestors arithmetic TT_Defs\n\nDefinition tt_p_def:\n  tt_p (n:num) <=> T\nEnd\n' > "$T/tw/TW_LemmaScript.sml"
      top "$T" "TT_Defs TW_Lemma" 'Theorem top:
  ?n. tt_p n
Proof
  simp[TW_LemmaTheory.tt_p_def]
QED';;
    hypothesis) base "$T" "$FALSE_STMT"; top "$T" TT_Defs 'Theorem top = ASSUME “?n. tt_p n”';;
    *) echo "unknown case $c" >&2; return 1;;
  esac
}
run_case() { # prints one result line
  local c=$1 want=$2 chk=$3 T="$W/$1" S="$W/$1.scratch" out="$W/$1.out" rc verdict got ok=OK failed
  mk_case "$c" "$T" || { echo "BAD|$c|setup failed"; return; }
  [ "$c" = nonempty_scratch ] && { mkdir -p "$S"; echo x > "$S/leftover"; }
  bash "$ROOT/verify.sh" --root "$T" --tiers-file "$T/tiers" --jobs 2 --scratch "$S" --logs "$W/$c.logs" > "$out" 2>&1; rc=$?
  verdict=$(grep -a '^VERIFY TT:' "$out" | awk '{print $3}')
  if [ $rc = 2 ] && [ -z "$verdict" ]; then got=EXIT2; else got=${verdict:-NONE}; fi
  failed=$(grep -a -E '^\s+\[FAIL\]' "$out" | awk '{print $2}' | tr '\n' ' ')
  [ "$got" = "$want" ] || ok=BAD
  if [ "$chk" != - ]; then case " $failed " in *" $chk "*) ;; *) ok=BAD;; esac; fi
  if [ "$want" = PASS ] && [ -n "$failed" ]; then ok=BAD; fi
  echo "$ok|$c|verdict $got (expected $want)|failed checks: ${failed:-none}${chk:+ (expected: $chk)}"
}
export -f base top VIA mk_case run_case; export ROOT W FALSE_STMT TRUE_STMT PROOF_TRUE
LIST=$(echo "$CASES" | grep -v '^$')
if [ ${#ONLY[@]} -gt 0 ]; then LIST=$(for o in "${ONLY[@]}"; do echo "$LIST" | grep "^$o|"; done); fi
echo "$LIST" | cut -d'|' -f1-3 | tr '|' ' ' | xargs -P "$JOBS" -L 1 bash -c 'run_case "$0" "$1" "$2"' | sort -t'|' -k2 > "$W/results"
n=$(wc -l < "$W/results"); bad=$(grep -c '^BAD' "$W/results")
while IFS='|' read -r ok c v f; do desc=$(echo "$CASES" | grep "^$c|" | cut -d'|' -f4); printf '%-4s %-18s %-36s %s\n     %s\n' "$ok" "$c" "$v" "$desc" "$f"; done < "$W/results"
echo "SELFTEST: $((n - bad))/$n cases as expected$([ "$KEEP" = 1 ] && echo " (work dir kept: $W)")"
[ "$bad" = 0 ] && [ "$n" -gt 0 ]
