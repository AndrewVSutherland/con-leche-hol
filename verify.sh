#!/usr/bin/env bash
# verify.sh -- check everything from a clean clone.  usage: ./verify.sh [--tier T1]... [--no-install] [--jobs N] [--keep]
#                                                              [--root DIR] [--tiers-file FILE] [--scratch DIR] [--logs DIR]
#   exit 0 iff every check of every selected tier (and the global checks) passes; last block: `VERIFY <tier>: PASS|FAIL`.
# Env: POLY_SEARCH (extra dirs to look for poly), HOLDIR (default /opt/HOL), PREFIX (default $HOME/clh-tools; Poly/ML -> $PREFIX/polyml, HOL4 -> $PREFIX/HOL).
set -u

# ---- TIERS: one line per tier; adding a tier = adding one line. dirs are built in this order, each with its own
# Holmakefile (INCLUDES = ../<previous>); a dir with FROZEN.sha256 must match it and contain no unlisted *Script.sml.
# Optional keys: evalrun=<script run after the build, exit 0 = pass; absent file = FAIL>, new_constants="N1 N2" = the ONLY
# `new_constant` declarations allowed, and only in dirs with FROZEN.sha256 (anywhere else, or any other constant = FAIL).
# needs="d1 d2": dirs of earlier tiers this tier builds on: built FIRST (once per run even if their tier is also selected) and checked
# (frozen/scan/build/CHEATED) like the tier's own dirs.  secondary_thms="N": statements of the top theory that need not be proved:
# absent = reported "not proved", present = fully checked like a required one.  expect=<file>: parser-free statements
# (terms built constant by constant; verify_top.sml compares them with the theorems of the same names).  gib_per_job=N: Holmake -j capped at min(--jobs, usable memory GiB / N) (usable = min(MemTotal, cgroup limit)).
TIERS='
T1: dirs="trusted fragment" top_theory=Frag_Top top_thms="model_exists IsModel_no_false no_false_constant no_empty_prop_inhabitant" statements=trusted/TOP_STATEMENTS.txt evalrun=harness/eval/run.sh expect=harness/expect/T1.sml
T2: dirs="trusted_t2 rules" top_theory=CL_Top statements=trusted_t2/TOP_STATEMENTS.txt evalrun=harness/eval_t2/run.sh new_constants="CL_natBigHash CL_mixHash CL_String_hash" top_thms="CL_Model_Rules_iotaNoCert_sem CL_Model_Rules_InferSemFull_global CL_Model_Rules_red_sound CL_Model_Rules_defeq_sound CL_Model_Rules_defEqExpand_sound CL_Model_Rules_unitLike_sound CL_Model_Rules_unitFields_sound CL_Model_Rules_defEqLams_sound CL_Model_Rules_infer_sound CL_Model_Rules_prop_pt_io CL_Model_Rules_formerSort_sound CL_Model_Rules_iotaCase_sound CL_Model_Rules_iotaCaseS_sound CL_Model_Rules_projGuard_sound CL_Model_Rules_guardRows_sound CL_Model_Rules_certsF_sound CL_Model_Rules_defEqList_sound CL_Model_Rules_red_sound_ty"
T3: needs="trusted_t2 rules" dirs="trusted_t3 checker" top_theory=CL3_Top top_thms="CL_model_exists CL_Cached_block_unique" expect=harness/expect/T3.sml statements=trusted_t3/TOP_STATEMENTS.txt evalrun=harness/eval_t3/run.sh gib_per_job=4 new_constants="CL_natBigHash CL_mixHash CL_String_hash CL_Expr_hasStrLitGo"
T4: needs="trusted_t2 rules trusted_t3 checker" dirs="trusted_t4 consistency" top_theory=CL4_Top top_thms="CL_IsModel_false_empty CL_IsModel_eq_eqv CL_IsModel_no_false_record CL_IsModel_no_False_constant CL_checkDecls_declaresFalse_of_constant CL_no_False_of_declaresFalse CL_no_False" expect=harness/expect/T4.sml statements=trusted_t4/TOP_STATEMENTS.txt gib_per_job=4 new_constants="CL_natBigHash CL_mixHash CL_String_hash CL_Expr_hasStrLitGo"
'
# ---- axioms the top theory's ancestry may contain: HOL4's standard ones, theory:name (everything else = FAIL).
# (the 4 axioms of `bool`; INFINITY_AX lives in `bool` in HOL4 trindemossen-2, no other standard theory declares one)
ALLOWED_AXIOMS="bool:BOOL_CASES_AX bool:ETA_AX bool:INFINITY_AX bool:SELECT_AX"

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
PROGRESS_SECS=${VERIFY_PROGRESS_SECS:-600}
ROOT=$HERE; WANT=(); INSTALL=1; JOBS=$(nproc 2>/dev/null || echo 4); KEEP=0; SCRATCH=""; TIERS_FILE=""; LOGS_DEST=""
while [ $# -gt 0 ]; do
  case "$1" in
    --tier) WANT+=("$2"); shift 2;;
    --no-install) INSTALL=0; shift;;
    --jobs) JOBS=$2; shift 2;;
    --keep) KEEP=1; shift;;
    --root) ROOT=$(cd "$2" && pwd); shift 2;;          # tree to verify (default: this checkout); for testing
    --tiers-file) TIERS=$(cat "$2"); shift 2;;          # replace the TIERS table; for testing
    --scratch) SCRATCH=$2; shift 2;;
    --logs) LOGS_DEST=$2; shift 2;;                     # where the evidence logs are copied (default ./verify-logs-<UTC> next to verify.sh)
    -h|--help) sed -n 2,6p "$0"; exit 0;;
    *) echo "unknown option $1" >&2; exit 2;;
  esac
done
. "$HERE/versions.env"
HOLDIR=${HOLDIR:-/opt/HOL}; PREFIX=${PREFIX:-$HOME/clh-tools}

OVERALL=0; SUMMARY=(); TIERRES=()
say() { printf '%s\n' "$*"; }
# rec TIERLIST-VAR STATUS NAME DETAIL : record one check line
declare -a CUR=()
rec() { local st=$1 name=$2 detail=${3:-}; CUR+=("$(printf '  [%s] %-22s %s' "$st" "$name" "$detail")"); [ "$st" = PASS ] || CURFAIL=1; }
CURFAIL=0

# ------------------------------------------------------------------ tools
git_head() { git -C "$1" rev-parse HEAD 2>/dev/null; }
poly_ok() { command -v poly >/dev/null 2>&1 && case "$(poly -v 2>&1 | head -1)" in "$POLY_VERSION_STRING"*"Git version $POLY_TAG"*) true;; *) false;; esac; }
find_poly() {
  for p in "$PREFIX/polyml/bin" ${POLY_SEARCH:-/opt/polyml/bin /usr/local/bin}; do
    [ -x "$p/poly" ] && PATH="$p:$PATH" && poly_ok && return 0
  done
  poly_ok
}
hol_ok() { [ -x "$HOLDIR/bin/Holmake" ] && [ "$(git_head "$HOLDIR")" = "$HOL_COMMIT" ]; }

install_tools() {
  local need="" SUDO=""; [ "$(id -u)" = 0 ] || SUDO=sudo
  dpkg -s $APT_PACKAGES >/dev/null 2>&1 || need="$need apt-packages"
  find_poly || need="$need Poly/ML"
  { [ -x "$PREFIX/HOL/bin/Holmake" ] && [ "$(git_head "$PREFIX/HOL")" = "$HOL_COMMIT" ]; } || need="$need HOL4"
  if [ -n "$need" ]; then say "== installing under $PREFIX:$need (Poly/ML $POLY_TAG, HOL4 $HOL_RELEASE) =="
  else say "reusing tools under $PREFIX (apt packages, Poly/ML $(command -v poly), HOL4 at $PREFIX/HOL: pinned versions found; nothing to build)"; fi
  if ! dpkg -s $APT_PACKAGES >/dev/null 2>&1; then
    $SUDO apt-get update && $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y $APT_PACKAGES || return 1
  fi
  mkdir -p "$PREFIX" || return 1
  if ! find_poly; then
    [ -d "$PREFIX/src/polyml/.git" ] || git clone "$POLY_URL" "$PREFIX/src/polyml" || return 1
    ( cd "$PREFIX/src/polyml" && git checkout -q "$POLY_COMMIT" && [ "$(git rev-parse HEAD)" = "$POLY_COMMIT" ] &&
      ./configure --prefix="$PREFIX/polyml" --enable-intinf-as-int && make -j"$JOBS" && make install ) || return 1
    PATH="$PREFIX/polyml/bin:$PATH"; poly_ok || { say "Poly/ML build does not report '$POLY_VERSION_STRING'"; return 1; }
  fi
  if [ ! -x "$PREFIX/HOL/bin/Holmake" ] || [ "$(git_head "$PREFIX/HOL")" != "$HOL_COMMIT" ]; then
    [ -d "$PREFIX/HOL/.git" ] || git clone "$HOL_URL" "$PREFIX/HOL" || return 1
    ( cd "$PREFIX/HOL" && git checkout -q "$HOL_COMMIT" && [ "$(git rev-parse HEAD)" = "$HOL_COMMIT" ] &&
      poly < tools/smart-configure.sml && bin/build -j"$JOBS" ) || return 1
  fi
  HOLDIR="$PREFIX/HOL"
}

TOOLS_STATUS=FAIL; TOOLS_DETAIL=""
setup_tools() {
  if hol_ok && find_poly; then say "reusing tools at $HOLDIR (HOL4 $HOL_COMMIT) and $(command -v poly) (pinned versions found; nothing to install)"
  elif [ "$INSTALL" = 1 ]; then install_tools || { TOOLS_DETAIL="install failed"; return 1; }
  else TOOLS_DETAIL="no pinned HOL4 at $HOLDIR (head=$(git_head "$HOLDIR")) / Poly/ML; rerun without --no-install"; return 1; fi
  hol_ok && find_poly || { TOOLS_DETAIL="tools missing or wrong after install"; return 1; }
  export HOLDIR PATH="$HOLDIR/bin:$PATH"
  TOOLS_DETAIL="HOL4 $HOL_RELEASE $(git_head "$HOLDIR") at $HOLDIR; $(poly -v 2>&1 | head -1 | sed 's/  *RTS.*(Git version/ (git/') at $(command -v poly); pinned Poly/ML commit $POLY_COMMIT (tag $POLY_TAG; the binary only reports the tag)"
  TOOLS_STATUS=PASS
}

# ------------------------------------------------------------------ helpers per tier
filelist() { # files to scan in a dir: sources only.  Generated files under .hol/ are excluded: a tier that needs dirs built by an earlier tier
  # (T3 after T2) would otherwise scan their generated *Theory.sml, which legitimately call the theory-file reader the `disk_thm` rule flags
  find "$1" -type f \( -name '*.sml' -o -name '*.ML' -o -name 'Holmakefile' -o -name '*.mk' \) -not -path '*/.hol/*' | sort
}
LOGDIR=""
# Holmake never runs .hol_preexec hooks (it would EXECUTE their text, found in the build dir or any parent directory, before building);
# the tree check also refuses such files.  HOL_NOCONFIG: the interactive `hol` of the checking sessions must not load a user's hol-config.
HMFLAGS="--no_preexecs"
export HOL_NOCONFIG=1
# sha256 of every source file of the scratch tree (everything but build products and logs)
srcsnap() { (cd "$SCRATCH" && find . -type f -not -path '*/.hol/*' -not -path './_logs/*' -not -path './_rebuild/*' -not -name 'cl-base-heap*' -print0 | sort -z | xargs -0 sha256sum); }

check_tier() {
  local tier=$1 dirs top_theory top_thms statements needs secondary_thms gib_per_job alldirs
  CUR=(); CURFAIL=0
  dirs="" top_theory="" top_thms="" statements="" evalrun="" new_constants="" needs="" secondary_thms="" gib_per_job="" expect=""
  eval "$2"
  alldirs="$needs $dirs"
  local d S=$SCRATCH

  # --- 1b. tree hygiene (harness/treecheck.py): expected files only, one theory per script and named like it, names unique across the
  # tier's dirs (no shadowing of a trusted theory), no hook/config files anywhere in the tree
  if tc=$(python3 "$ROOT/harness/treecheck.py" "$S" $alldirs 2>&1); then rec PASS "tree" "$tc"
  else rec FAIL "tree" "$(echo "$tc" | head -6 | sed 's/^/      /' | sed '1s/^ *//')"; fi

  # --- 2. frozen trusted files (verified on the scratch copy = what is built)
  for d in $alldirs; do
    if [ -f "$S/$d/FROZEN.sha256" ]; then
      if out=$(cd "$S/$d" && sha256sum -c FROZEN.sha256 2>&1); then n=$(wc -l < "$S/$d/FROZEN.sha256"); extra=""
        for f in "$S/$d"/*Script.sml; do [ -e "$f" ] || continue; b=$(basename "$f"); grep -q "  $b\$" "$S/$d/FROZEN.sha256" || extra="$extra $b"; done
        if [ -z "$extra" ]; then rec PASS "frozen:$d" "sha256sum -c: $n files OK, no unlisted *Script.sml"
        else rec FAIL "frozen:$d" "scripts not listed in FROZEN.sha256:$extra"; fi
      else rec FAIL "frozen:$d" "$(echo "$out" | grep -v ': OK$' | head -3 | tr '\n' ' ')"; fi
    fi
  done
  frozen_stmt=0
  for d in $alldirs; do [ -f "$S/$d/FROZEN.sha256" ] && grep -q "  $(basename "$statements")\$" "$S/$d/FROZEN.sha256" && [ "$(dirname "$statements")" = "$d" ] && frozen_stmt=1; done
  [ $frozen_stmt = 1 ] && rec PASS "statements-frozen" "$statements is covered by FROZEN.sha256" \
                       || rec FAIL "statements-frozen" "$statements is not listed in a FROZEN.sha256 of $dirs"

  # --- 3. forbidden-construct scan (strict: any hit fails; new_constant allowed only in FROZEN dirs, and only the listed ones)
  local scanfiles=() hits="" allowed="" fz
  for d in $alldirs; do
    fz=0; [ -f "$S/$d/FROZEN.sha256" ] && fz=1
    files=(); while IFS= read -r f; do files+=("$f"); scanfiles+=("$f"); done < <(filelist "$S/$d")
    if [ $fz = 1 ]; then scan=$(python3 "$ROOT/harness/cheatscan.py" --allow new_constant "${files[@]}" 2>&1); src=$?
    else scan=$(python3 "$ROOT/harness/cheatscan.py" "${files[@]}" 2>&1); src=$?; fi
    [ $src = 0 ] || hits="$hits"$'\n'"$(echo "$scan" | grep -v '^ALLOWED' | sed "s#$S/##" | head -8)  ($(echo "$scan" | grep -vc '^ALLOWED') hit lines in $d; first shown)"
    allowed="$allowed"$'\n'"$(echo "$scan" | grep '^ALLOWED' | sed "s#$S/##")"
    # Holmakefile may only set INCLUDES
    if [ -f "$S/$d/Holmakefile" ]; then
      bad=$(grep -v -E '^[[:space:]]*(#.*)?$|^[[:space:]]*INCLUDES[[:space:]]*=' "$S/$d/Holmakefile" | { if [ "$d" = checker ]; then grep -v -x -F 'HOLHEAP = ../harness/t3/baseheap/cl-base-heap'; else cat; fi; } | head -2)
      [ -z "$bad" ] || hits="$hits"$'\n'"$d/Holmakefile: line other than INCLUDES (or, in checker/, exactly 'HOLHEAP = ../harness/t3/baseheap/cl-base-heap'): $bad"
      # INCLUDES may only name dirs that this tier scans and builds (or the validated base-heap dir): Holmake also builds and loads theories
      # of INCLUDES dirs, and a dir outside $alldirs is neither scanned nor counted (harness/selftest case disk_thm_hidden)
      for inc in $(grep -E '^[[:space:]]*INCLUDES[[:space:]]*=' "$S/$d/Holmakefile" | sed -E 's/^[^=]*=//; s/#.*$//'); do
        rp=$(cd "$S/$d" && realpath -m --relative-to="$S" -- "$inc" 2>/dev/null)
        incok=0; for a in $alldirs harness/t3/baseheap; do [ -n "$rp" ] && [ "$rp" = "$a" ] && incok=1; done
        [ $incok = 1 ] || hits="$hits"$'\n'"$d/Holmakefile: INCLUDES entry '$inc' is not a scanned dir of this tier ($alldirs)"
      done
      if grep -q 'harness/t3/baseheap' "$S/$d/Holmakefile"; then   # the base heap's Holmakefile: strict template + theory list
        if [ -f "$S/harness/t3/baseheap/Holmakefile" ]; then
          bh=$(python3 "$ROOT/harness/t3/check_baseheap.py" "$S/harness/t3/baseheap/Holmakefile" 2>&1) || hits="$hits"$'\n'"harness/t3/baseheap/Holmakefile invalid: $(echo "$bh" | head -4 | sed "s#$S/##")"
          BASEHEAP_MSG=$bh
          bs=$(python3 "$ROOT/harness/cheatscan.py" "$S/harness/t3/baseheap/Holmakefile" 2>&1) || hits="$hits"$'\n'"$(echo "$bs" | sed "s#$S/##" | head -3)"
          # once this run has built checker (a later tier that needs it), the heap dir also holds the build's own products
          hb=""; case " $BUILT " in *" checker "*) hb=1;; esac
          extra=$(ls -A "$S/harness/t3/baseheap" | grep -v -x -F Holmakefile | { if [ -n "$hb" ]; then grep -v -x -F -e .hol -e cl-base-heap; else cat; fi; } | head -3 | tr '\n' ' ')
          [ -z "$extra" ] || hits="$hits"$'\n'"harness/t3/baseheap contains unexpected files: $extra"
        else hits="$hits"$'\n'"$d/Holmakefile refers to harness/t3/baseheap, which is missing in the scratch copy"; fi
      fi
    fi
  done
  nscripts=$(printf '%s\n' "${scanfiles[@]}" | grep -c 'Script\.sml$')
  found_consts=$(echo "$allowed" | grep -o 'new_constant *( *"[^"]*"' | sed 's/.*"\(.*\)"/\1/' | sort | tr '\n' ' ')
  nallowed=$(echo "$allowed" | grep -c '^ALLOWED')
  want_consts=$(echo $new_constants | tr ' ' '\n' | grep -v '^$' | sort | tr '\n' ' ')
  if [ "$found_consts" != "$want_consts" ] || [ "$nallowed" != "$(echo $want_consts | wc -w)" ]; then
    hits="$hits"$'\n'"new_constant declarations [${found_consts% }] (${nallowed} lines) differ from the expected list [${want_consts% }]"; fi
  if [ -z "$(echo "$hits" | tr -d '\n ')" ]; then
    rec PASS "cheat-scan" "${#scanfiles[@]} files ($nscripts scripts) in: $alldirs; no forbidden construct${BASEHEAP_MSG:+; $BASEHEAP_MSG}${want_consts:+; allowed new_constant (frozen dirs only): ${want_consts% }}"
  else rec FAIL "cheat-scan" "$(echo "$hits" | grep -v '^$' | head -9 | sed 's/^/      /' | sed '1s/^ *//')"; fi
  [ -z "$want_consts" ] || say "--- $tier allowed new_constant declarations (uninterpreted; frozen) ---
$(echo "$allowed" | grep '^ALLOWED' | cut -c9-)"

  # --- 4. clean build in scratch, in order
  local bfail="" t0 first=1
  for d in $alldirs; do
    case " $BUILT " in *" $d "*) continue;; esac
    BUILT="$BUILT $d"
    t0=$(date +%s); J=$JOBS
    if [ -n "$gib_per_job" ]; then
      mem=$(sh "$ROOT/harness/mem_gib.sh"); cap=$((mem / gib_per_job)); [ "$cap" -ge 1 ] || cap=1
      if [ "$J" -gt "$cap" ]; then J=$cap; fi
      say "tier $tier: dir $d: Holmake -j$J (memory ${mem} GiB / ${gib_per_job} GiB per HOL job = cap $cap; --jobs $JOBS)"
    fi
    heapnote=""
    if [ -f "$S/$d/Holmakefile" ] && grep -q 'harness/t3/baseheap' "$S/$d/Holmakefile"; then   # build the shared base heap explicitly first (its theories were built just before; --no_prereqs: never rebuild them here)
      (cd "$S/harness/t3/baseheap" && timeout 1800 Holmake $HMFLAGS -k --no_prereqs -j"$J") > "$LOGDIR/build-baseheap.log" 2>&1; hrc=$?
      heapnote=" heap(rc=$hrc,$([ -e "$S/harness/t3/baseheap/cl-base-heap" ] && echo built || echo MISSING))"
    fi
    nsc0=$(ls "$S/$d"/*Script.sml 2>/dev/null | wc -l)
    say "tier $tier: building $d ($nsc0 scripts, -j$J); a progress line follows every ${PROGRESS_SECS}s"
    (cd "$S/$d" && Holmake $HMFLAGS -k -j"$J") > "$LOGDIR/build-$d.log" 2>&1 &
    bp=$!; tl=$(date +%s)
    while kill -0 $bp 2>/dev/null; do
      sleep 2; now=$(date +%s)
      if [ $((now - tl)) -ge "$PROGRESS_SECS" ]; then tl=$now
        say "[progress $(date -u +%H:%M:%SZ)] tier $tier dir $d: $(ls "$S/$d"/.hol/objs/*Theory.uo 2>/dev/null | wc -l)/$nsc0 theories built, $(grep -a -c 'FAIL' "$LOGDIR/build-$d.log") failed so far, $(( (now - t0) / 60 )) min elapsed"
      fi
    done
    wait $bp; rc=$?
    ncheat=$(grep -c 'CHEAT' "$LOGDIR/build-$d.log")
    nsc=$(ls "$S/$d"/*Script.sml 2>/dev/null | wc -l); nb=0; missing=""
    for f in "$S/$d"/*Script.sml; do [ -e "$f" ] || continue; b=$(basename "$f" Script.sml)
      if [ -e "$S/$d/.hol/objs/${b}Theory.dat" ] && [ -e "$S/$d/.hol/objs/${b}Theory.uo" ]; then nb=$((nb+1)); else missing="$missing ${b}Theory"; fi; done
    failed=$(grep -a -E '^[A-Za-z0-9_]+Theory +.*FAIL' "$LOGDIR/build-$d.log" | awk '{print $1}' | sort -u); nfailed=$(echo -n "$failed" | grep -c .)
    nmissing=$(echo $missing | wc -w); fstr=""
    [ "$nfailed" -gt 0 ] && fstr=" FAILED=$nfailed [$(echo "$failed" | head -40 | tr '\n' ' ')$([ "$nfailed" -gt 40 ] && echo ...)]"
    DIRRES[$d]="j=$J rc=$rc cheated_lines=$ncheat built=$nb/$nsc $(( $(date +%s) - t0 ))s$heapnote$fstr${missing:+ not-built=$nmissing [$(echo $missing | cut -d' ' -f1-10)...]}"
    DIROK[$d]=0; [ $rc = 0 ] && [ $ncheat = 0 ] && [ $nb = $nsc ] && DIROK[$d]=1
    DIRCHEAT[$d]=$ncheat; DIRRC[$d]=$rc
    DIRTAIL[$d]=$(grep -E 'FAIL|CHEAT|rror' "$LOGDIR/build-$d.log" | head -5 | cut -c1-150 | tr '\n' '|')
  done
  bok=1; bd=""; cheat=0
  for d in $alldirs; do [ "${DIROK[$d]:-0}" = 1 ] || bok=0; bd="$bd $d[${DIRRES[$d]:-?}]"; [ "${DIRCHEAT[$d]:-0}" != 0 ] && cheat=1; done
  if [ $bok = 1 ]; then rec PASS "clean-build" "Holmake:$bd"
  else rec FAIL "clean-build" "$bd :: ${DIRTAIL[${dirs##* }]:-}"; fi
  [ $cheat = 0 ] && rec PASS "no-CHEATED" "no CHEAT line in the Holmake output" \
                 || rec FAIL "no-CHEATED" "Holmake printed CHEATED/CHEAT (oracle theorems); see $LOGDIR/build-*.log"

  # --- 5. top theorems, tags, axioms
  local lastdir=${dirs##* }
  # theory-name lists for the origin/grammar checks: TRUSTED = scripts listed in the FROZEN.sha256 of the tier's dirs; REPO = every *Script.sml of the scratch tree
  thy_of_script() { local h; h=$(grep -m1 -E '^Theory[[:space:]]+' "$1" | awk '{print $2}'); echo "${h:-$(basename "$1" Script.sml)}"; }
  : > "$LOGDIR/trusted_thys-$tier.txt"
  for d in $alldirs; do [ -f "$S/$d/FROZEN.sha256" ] || continue
    while read -r h fn; do case "$fn" in *Script.sml) [ -f "$S/$d/$fn" ] && thy_of_script "$S/$d/$fn" >> "$LOGDIR/trusted_thys-$tier.txt";; esac; done < "$S/$d/FROZEN.sha256"
  done
  if [ ! -e "$S/$lastdir/.hol/objs/${top_theory}Theory.uo" ]; then
    if [ ! -f "$S/$lastdir/${top_theory}Script.sml" ]; then
      rec FAIL "top-theorems" "${top_theory}Script.sml is MISSING in $lastdir (the top theory was never assembled)"
    else
      anc=$(awk '/^Ancestors/{f=1;next} /^Libs|^val |^Theorem|^Definition/{f=0} f' "$S/$lastdir/${top_theory}Script.sml" | tr -s ' \n' ' ')
      nb_anc=""
      for a in $anc; do
        ad=$(find "$S" -name "${a}Script.sml" -not -path '*/.hol/*' 2>/dev/null | head -1)
        [ -n "$ad" ] && [ ! -e "$(dirname "$ad")/.hol/objs/${a}Theory.uo" ] && nb_anc="$nb_anc $a"
      done
      ff=$(grep -a -E '^[A-Za-z0-9_]+Theory +.*FAIL' "$LOGDIR/build-$lastdir.log" 2>/dev/null | awk '{print $1}' | sort -u | head -6 | tr '\n' ' ')
      rec FAIL "top-theorems" "${top_theory}Script.sml present in $lastdir but ${top_theory}Theory was NOT BUILT; direct ancestors not built:${nb_anc:- none (it failed itself or was not reached)}; first FAILED theories in $lastdir: ${ff:-none recorded}"
    fi
  else
    find "$S" -name '*Script.sml' -not -path '*/.hol/*' | while read -r f; do thy_of_script "$f"; basename "$f" Script.sml; done | sort -u > "$LOGDIR/repo_thys-$tier.txt"
    VT_TRUSTED_FILE="$LOGDIR/trusted_thys-$tier.txt" VT_REPO_FILE="$LOGDIR/repo_thys-$tier.txt" VT_EXPECT="${expect:+$ROOT/$expect}" \
    VT_TOP=$top_theory VT_THMS="$top_thms" VT_SECONDARY="$secondary_thms" VT_STMTS="$S/$statements" VT_AXIOMS="$ALLOWED_AXIOMS" VT_HLIB="$ROOT/harness/hlib.sml" \
      bash -c "cd '$S/$lastdir' && hol < '$ROOT/harness/verify_top.sml'" > "$LOGDIR/top-$tier.raw" 2>&1
    sed -E 's/^((> |# )+)//' "$LOGDIR/top-$tier.raw" | grep -E '^(VCHECK|VSECONDARY|VEXPECT|VDEFTHYS|THEOREM|  pretty:|  raw:|ANCESTRY|AXIOM|VERSION|VDONE)' > "$LOGDIR/top-$tier.txt"
    if ! grep -q '^VDONE' "$LOGDIR/top-$tier.txt"; then rec FAIL "top-theorems" "top check did not finish (see $LOGDIR/top-$tier.raw)"
    else
      nf=$(grep -c $'^VCHECK\t[^\t]*\tFAIL' "$LOGDIR/top-$tier.txt"); np=$(grep -c $'^VCHECK\t[^\t]*\tPASS' "$LOGDIR/top-$tier.txt")
      for n in $top_thms; do
        for c in found no-hyps statement tags origin; do
          line=$(grep -F $'VCHECK\tthm:'"$n:$c"$'\t' "$LOGDIR/top-$tier.txt" | head -1)
          [ -n "$line" ] || { nf=$((nf+1)); line=$'VCHECK\t'"thm:$n:$c"$'\tMISSING\tcheck did not run'; }
        done
      done
      for c in trusted:given trusted:grammar trusted:ancestors ancestry:tags; do
        grep -q -F $'VCHECK\t'"$c"$'\t' "$LOGDIR/top-$tier.txt" || nf=$((nf+1))
      done
      if [ -n "$expect" ]; then grep -q -P $'^VCHECK\tthm:[^\t]*:handbuilt\tPASS' "$LOGDIR/top-$tier.txt" || nf=$((nf+1)); fi
      fails=$(grep -P $'^VCHECK\t[^\t]*\tFAIL' "$LOGDIR/top-$tier.txt" | cut -f2,4 | cut -c1-200 | head -4 | tr '\t\n' ': ')
      [ $nf = 0 ] && rec PASS "top-theorems" "$top_theory: $top_thms: no hypotheses, conclusion aconv statements-file term parsed with a trusted-only grammar, constants/types only from trusted or non-repository theories, tags exactly DISK_THM ($np checks)" \
                  || rec FAIL "top-theorems" "$nf failed: $fails"
      for n in $secondary_thms; do
        sl=$(grep -F $'VSECONDARY\t'"$n"$'\t' "$LOGDIR/top-$tier.txt" | head -1 | cut -f3)
        case "$sl" in
          ABSENT) rec PASS "secondary:$n" "not proved; not required";;
          PRESENT) rec PASS "secondary:$n" "proved: in $top_theory, fully checked like the primary theorems (see top-theorems)";;
          *) rec FAIL "secondary:$n" "secondary check did not run";;
        esac
      done
      ax=$(grep -P $'^VCHECK\taxioms:allow-list\t' "$LOGDIR/top-$tier.txt" | cut -f3,4)
      if [ -z "$ax" ]; then rec FAIL "axioms" "check missing"; else rec "${ax%%$'\t'*}" "axioms" "allow-list [$ALLOWED_AXIOMS]: ${ax#*$'\t'}"; fi
    fi
    say "--- $tier top theorems / tags / defining theories / axioms / version: complete evidence (also in the logs dir as top-$tier.txt) ---"
    cat "$LOGDIR/top-$tier.txt"
    grep -q '^VDONE' "$LOGDIR/top-$tier.txt" || { say "--- top check did not finish; last lines of the raw hol output ---"; tail -n 30 "$LOGDIR/top-$tier.raw"; }
  fi
  # --- 5b. trusted objects: every axiom, definition and theorem of the trusted theories, as the checking session loads them from the
  # build (started in the proof dir), must equal a fresh rebuild of the frozen sources in $S/_rebuild (raw dump, harness/trusted_dump.sml).
  # A proof script or hook that replaced a trusted theory file, or a theory that shadows one, makes the two dumps differ.
  local fdirs="" lastf=""
  for d in $alldirs; do [ -f "$S/$d/FROZEN.sha256" ] && { fdirs="$fdirs $d"; lastf=$d; }; done
  if [ -z "$fdirs" ] || [ ! -s "$LOGDIR/trusted_thys-$tier.txt" ]; then rec FAIL "trusted-objects" "no frozen trusted theories in:$alldirs"
  elif [ ! -d "$S/$lastdir/.hol/objs" ]; then rec FAIL "trusted-objects" "not run: $lastdir was not built"
  else
    for d in $fdirs; do
      case " $REBUILT " in *" $d "*) continue;; esac
      REBUILT="$REBUILT $d"; mkdir -p "$S/_rebuild/$d"
      (cd "$S/$d" && for f in *Script.sml Holmakefile; do [ -f "$f" ] && cp -p "$f" "$S/_rebuild/$d/"; done)
      (cd "$S/_rebuild/$d" && Holmake $HMFLAGS -k -j"$JOBS") > "$LOGDIR/rebuild-$d.log" 2>&1
    done
    (cd "$S/$lastdir" && TD_TRUSTED_FILE="$LOGDIR/trusted_thys-$tier.txt" TD_OUT="$LOGDIR/tdump-$tier.session.tsv" TD_HLIB="$ROOT/harness/hlib.sml" hol < "$ROOT/harness/trusted_dump.sml") > "$LOGDIR/tdump-$tier.session.log" 2>&1
    (cd "$S/_rebuild/$lastf" && TD_TRUSTED_FILE="$LOGDIR/trusted_thys-$tier.txt" TD_OUT="$LOGDIR/tdump-$tier.rebuild.tsv" TD_HLIB="$ROOT/harness/hlib.sml" hol < "$ROOT/harness/trusted_dump.sml") > "$LOGDIR/tdump-$tier.rebuild.log" 2>&1
    td1=$(grep -a -o 'TDDONE.*' "$LOGDIR/tdump-$tier.session.log" | head -1); td2=$(grep -a -o 'TDDONE.*' "$LOGDIR/tdump-$tier.rebuild.log" | head -1)
    # bytewise order (LC_ALL=C), so that the sha256 does not depend on the locale and runs on different machines can be compared
    h1=$(LC_ALL=C sort "$LOGDIR/tdump-$tier.session.tsv" 2>/dev/null | sha256sum | cut -d' ' -f1); h2=$(LC_ALL=C sort "$LOGDIR/tdump-$tier.rebuild.tsv" 2>/dev/null | sha256sum | cut -d' ' -f1)
    if [ -n "$td1" ] && [ "$td1" = "$td2" ] && [ -s "$LOGDIR/tdump-$tier.session.tsv" ] && [ "$h1" = "$h2" ]; then
      rec PASS "trusted-objects" "$(echo "$td1" | cut -f2,3 | tr '\t' ' ') (axioms, definitions, theorems) of the trusted theories: session dump = fresh rebuild of the frozen sources (sha256 $h1)"
      rm -f "$LOGDIR/tdump-$tier.session.tsv" "$LOGDIR/tdump-$tier.rebuild.tsv"
    else
      dn=$(diff <(LC_ALL=C sort "$LOGDIR/tdump-$tier.session.tsv" 2>/dev/null | cut -f1-3) <(LC_ALL=C sort "$LOGDIR/tdump-$tier.rebuild.tsv" 2>/dev/null | cut -f1-3) | grep '^[<>]' | head -3 | tr '\t\n' ' ;')
      rec FAIL "trusted-objects" "session [${td1:-dump did not finish}] vs rebuild [${td2:-dump did not finish}]; first differing entries: ${dn:-same names, different statements} (dumps kept in the logs dir)"
    fi
  fi

  # --- 6. evaluation tests of the tier (HOL side vs committed golden outputs), on the scratch build
  if [ -z "$evalrun" ]; then rec PASS "eval" "none configured for $tier"
  elif [ ! -f "$S/$evalrun" ]; then rec FAIL "eval" "$(basename "$(dirname "$evalrun")"): not present ($evalrun)"
  elif [ "${DIROK[${dirs%% *}]:-0}" != 1 ]; then rec FAIL "eval" "not run: ${dirs%% *} did not build cleanly"
  else
    et0=$(date +%s)
    ev=$(cd "$S" && HOLMAKE_LOG="$LOGDIR/eval_$tier.holmake.log" OUT="$LOGDIR/eval_$tier.mismatches.txt" LOG="$LOGDIR/eval_$tier.hol.log" sh "$evalrun" 2>&1); erc=$?
    et=$(( $(date +%s) - et0 ))
    say "--- $tier eval ($evalrun) ---"; echo "$ev" | tail -4
    [ $erc = 0 ] && rec PASS "eval" "$(echo "$ev" | grep TOTAL | tr -s ' ') -> $(echo "$ev" | tail -1) (eval step took ${et}s)" \
                 || rec FAIL "eval" "rc=$erc after ${et}s: $(echo "$ev" | tail -2 | tr '\n' ' ')"
  fi
  # --- 7. nothing (script, hook, test) changed a source file of the scratch tree during the build and the checks
  if srcsnap | cmp -s - "$LOGDIR/sources.sha256"; then rec PASS "sources-unchanged" "$(wc -l < "$LOGDIR/sources.sha256") source files of the scratch tree are byte-identical before the build and after the checks"
  else rec FAIL "sources-unchanged" "changed, added or removed: $(srcsnap | diff - "$LOGDIR/sources.sha256" | grep '^[<>]' | awk '{print $3}' | sort -u | head -4 | tr '\n' ' ')"; fi
  local st=PASS; [ $CURFAIL = 0 ] || st=FAIL
  TIERRES+=("$tier $st")
  SUMMARY+=("--- $tier ---")
  SUMMARY+=("${CUR[@]}")
  [ $st = PASS ] || OVERALL=1
}

# ------------------------------------------------------------------ main
say "verify.sh: root=$ROOT jobs=$JOBS"
say "host: $(. /etc/os-release 2>/dev/null; echo "${PRETTY_NAME:-unknown}") $(uname -m), $(nproc) cpus"
GFAIL=0
setup_tools; [ $TOOLS_STATUS = PASS ] || { OVERALL=1; GFAIL=1; }
say "tools: $TOOLS_DETAIL"

if [ $TOOLS_STATUS = PASS ]; then
  [ -n "$SCRATCH" ] || SCRATCH=$(mktemp -d "${TMPDIR:-/tmp}/clh-verify.XXXXXX"); mkdir -p "$SCRATCH"
  # a clean build needs an empty scratch dir: Holmake would silently reuse objects already there and `clean-build` would still say PASS
  if [ -n "$(ls -A "$SCRATCH" 2>/dev/null)" ]; then say "verify.sh: scratch directory $SCRATCH is not empty (a clean build needs an empty one)"; exit 2; fi
  LOGDIR="$SCRATCH/_logs"; mkdir -p "$LOGDIR"
  [ -n "$LOGS_DEST" ] || LOGS_DEST="$HERE/verify-logs-$(date -u +%Y%m%dT%H%M%SZ)"
  save_logs() { mkdir -p "$LOGS_DEST" && cp -r "$LOGDIR"/. "$LOGS_DEST"/ 2>/dev/null; }
  cleanup() { save_logs; [ "$KEEP" = 1 ] && say "scratch kept: $SCRATCH" || rm -rf "$SCRATCH"; }
  trap cleanup EXIT
  # sources only: never copy .hol dirs or generated *Theory.* files
  (cd "$ROOT" && tar --exclude=.git --exclude=.hol --exclude=__pycache__ --exclude='*Theory.sml' --exclude='*Theory.sig' \
      --exclude='*Theory.ui' --exclude='*Theory.uo' --exclude='*Theory.dat' --exclude='cl-base-heap*' -cf - .) | tar -C "$SCRATCH" -xf -
  say "scratch copy (sources only): $SCRATCH"
  declare -A DIRRES DIROK DIRCHEAT DIRRC DIRTAIL; BUILT=""; BASEHEAP_MSG=""; REBUILT=""
  srcsnap > "$LOGDIR/sources.sha256"
  # a .hol_preexec in a parent directory of the scratch dir would be found by Holmake too (not executed: --no_preexecs); refuse it anyway
  pd=$SCRATCH; while [ "$pd" != "/" ] && [ -n "$pd" ]; do pd=$(dirname "$pd"); [ -e "$pd/.hol_preexec" ] && { say "verify.sh: $pd/.hol_preexec exists (a Holmake hook above the scratch directory)"; exit 2; }; done
  while IFS= read -r line; do
    [ -n "${line// /}" ] || continue
    tier=${line%%:*}; rest=${line#*: }
    if [ ${#WANT[@]} -gt 0 ]; then case " ${WANT[*]} " in *" $tier "*) ;; *) continue;; esac; fi
    say "== tier $tier =="; check_tier "$tier" "$rest"
  done <<< "$TIERS"
  [ ${#TIERRES[@]} -gt 0 ] || { say "no tier selected"; OVERALL=1; }

  SUMMARY+=()
fi
GLOBAL="[$TOOLS_STATUS] tools                  $TOOLS_DETAIL"

[ -n "$LOGS_DEST" ] && declare -F save_logs >/dev/null && save_logs
say; say "==================== VERIFY SUMMARY ===================="
[ -n "$LOGS_DEST" ] && say "  evidence logs (top-<tier>.txt: every top theorem, tags, VDEFTHYS, axioms, version; build and eval logs): $LOGS_DEST"
say "  $GLOBAL"
printf '%s\n' "${SUMMARY[@]}"
for r in "${TIERRES[@]}"; do t=${r% *}; s=${r#* }; [ $GFAIL = 0 ] || { [ $s = PASS ] && s="FAIL (tools check failed)"; }; say "VERIFY $t: $s"; done
[ ${#TIERRES[@]} -gt 0 ] || say "VERIFY: FAIL (nothing verified)"
exit $OVERALL
