#!/usr/bin/env python3
"""cheatscan.py [--allow RULE]... [--rules] FILE...   exit 1 and print `file:line: [rule] text` for each escape hatch found in HOL4 script
code (outside SML comments, string literals and term quotations); exit 0 if clean, 2 on unreadable file.
Why each rule exists: docs/TRUST_MODEL.md. Heuristic text scan: a pass here does NOT prove soundness -- the authoritative
check is verify_top.sml (oracle tags + all axioms). Lexing is done two ways (strings inside comments honoured or not) and
the findings are unioned, so a comment/string-confusion trick cannot hide code from both.
Three layers (docs/TRUST_MODEL.md): (1) RAW: words that must not occur anywhere in a file, comments, strings and term text
included (no lexing at all); (2) the deny rules below on lexed code; (3) a closed world for structure access in lexed code: every
`Structure.member`, every `open`, must be on the allow-list, and scripts declare no structures."""
import re, sys

# (rule, regex on cleaned code, why).  Identifiers are matched with optional Qualifier. prefixes.
def ident(*names): return r"(?<![\w'])(?:[A-Za-z_][\w']*\.)*(?:%s)(?![\w'])" % "|".join(names)
RULES = [
 ("cheat",        ident("cheat", "CHEAT", "cheat_tac", "CHEAT_TAC"), "bossLib.cheat = mk_oracle_thm \"cheat\" (Theorem ... Proof cheat QED)"),
 ("mk_thm",       ident("mk_thm"), "Thm.mk_thm = oracle thm tagged MK_THM"),
 ("mk_oracle_thm",ident("mk_oracle_thm", "mk_axiom_thm"), "arbitrary oracle tag, incl. look-alike names"),
 ("new_axiom",    ident("new_axiom"), "asserts any proposition (tag dropped on disk: dependants look clean!)"),
 ("new_constant", ident("new_constant"), "uninterpreted constant (sound alone, but unconstrained; only allowed in frozen trusted dirs, listed)"),
 ("Axiom",        ident("Axiom"), "axiom declaration"),
 ("Tag",          r"(?<![\w'])Tag\s*\.", "Tag.read/merge/ax_tag... forge or launder tags"),
 ("add_tag",      ident("add_tag", "set_tag", "empty_tag"), "tag manipulation"),
 ("set_prover",   ident("set_prover", "restore_prover", "fastbuild", "holmakebuild", "default_prover"),
                  "replaces prove/Theorem prover: holmakebuild turns FAILED proofs into oracle 'tactic_failed', fastbuild = --fast"),
 ("oracle-tactic",r"(?<![\w'])(?:[A-Za-z_][\w']*\.)*\w*ORACLE\w*(?![\w'])|" + ident("SAT_PROVE", "SAT_ORACLE"),
                  "external-solver oracles (HolSmtLib Z3_ORACLE_*/CVC_ORACLE_*, HolSatLib minisat) give oracle thms"),
 ("unsafe",       ident("Unsafe", "RunCall"), "can forge/cast kernel values"),
 ("delete_binding",ident("delete_binding"), "removes stored theorems/axioms from the theory"),
 ("allow_rebind", ident("allow_rebind", "allow_rebinds", "allow_schema_definition"),
                  "Theorem foo[allow_rebind] / trace Theory.allow_rebinds overwrite an earlier binding; schema defs weaken statements"),
 ("use-file",     r"(?<![\w'])(?:(?:QUse|Meta|PolyML)\s*\.\s*)?(?:use|quse)\s*\(?\s*\"",
                  "loads SML code that this scan does not see (use \"file\")"),
 ("set_trace",    r"(?<![\w'])(?:Feedback\.)?(?:set_trace|set_ftrace)\s*\(?\s*\"(?:Theory\.allow_rebinds|Definition\.allow_schema_definition|[^\"]*(?:prover|cheat|oracle|valid)[^\"]*)\"",
                  "traces that weaken proof/binding checks"),
 ("interactive",  r"(?<![\w'])Globals\s*\.\s*interactive\s*:=", "changes error/warning policy of the scripts"),
 ("disk_thm",     ident("disk_thm", "ThyDataSexp", "SharingTables", "TheoryReader", "RawTheoryReader"),
                  "Thm.disk_thm (and the theory-file readers built on it) makes a theorem of ANY term tagged only DISK_THM: "
                  "Holmake prints OK, not CHEATED, and the tag check of verify_top.sml passes (harness/selftest case disk_thm)"),
 ("file-write",   ident("openOut", "openAppend", "BinIO", "Posix", "Unix", "FileSys", "Systeml", "systeml", "system"),
                  "a script that writes files or runs commands can replace built theory files (*Theory.dat) behind the kernel"),
 ("compile",      ident("PolyML", "QUse", "smlExecute", "smlOpen", "HolParser", "use", "quse") + r"|(?<![\w'])Meta\s*\.",
                  "compiles or loads SML text at run time (code this scan never sees, e.g. a string built by concatenation)"),
 ("theory-surgery", ident("export_theory", "new_theory", "delete_const", "delete_type", "scrub", "set_MLname", "incorporate_consts",
                  "incorporate_types", "link_parents", "adjoin_to_theory", "adjoin_after_completion", "register_hook", "loadPath"),
                  "exports early, edits the theory segment, or adds SML code that runs whenever the theory is loaded (also in the checking session)"),
 ("sml-structure", r"(?<![\w'])(?:structure|functor|signature|abstype)(?![\w'])", "a script that declares or aliases structures can rename a forbidden one"),
]
# ---- layer 1, RAW: no lexing.  The tag-free routes to a theorem or to code execution (docs/TRUST_MODEL.md, capability audit of the pinned HOL4).
RAW_DENY = ["disk_thm", "mk_axiom_thm", "mk_thm", "mk_oracle_thm", "new_axiom", "TheoryReader", "SharingTables", "ThyDataSexp", "RawTheoryReader",
            "PolyML", "RunCall", "Unsafe", "ObjMagic", "unsafeCast", "openOut", "openAppend", "BinIO", "Posix", "QUse", "smlExecute", "Systeml",
            "adjoin_to_theory", "adjoin_after_completion", "delete_binding", "export_theory", "new_theory", "cheat", "CHEAT", "cheat_tac", "CHEAT_TAC"]
RAW_RX = re.compile(r"(?<![\w'])(%s)(?![\w'])" % "|".join(RAW_DENY))
# ---- layer 3, closed world for structure access in lexed code.  Allowed first qualifiers: ML basis and HOL syntax/tactic structures with no
# way to make a theorem outside the kernel's rules, and any structure named *Theory / *Lib / *Syntax / *Simps (oracle libraries leave a tag,
# which the top-theorem check rejects).  `Theory` itself and everything else (Thm, Tag, Definition, TextIO, OS, ...) is not allowed, except the
# listed members.  The lists are exactly what the scripts of this repository use (census in docs/TRUST_MODEL.md).
STRUCT_OK = re.compile(r"^(?:Q|List|String|Int|Char|Option|Lib|Drule|Thm_cont|BasicProvers|Parse|Omega|TypeBase|Type|Term|HOLset|DefnBase|metisTools|"
                       r"[A-Za-z0-9_']+(?:Theory|Lib|Syntax|Simps))$")
STRUCT_MEMBERS = {"Thm": {"INST", "concl"}, "TextIO": {"flushOut", "stdOut"}, "HolKernel": {"find_term"}, "Feedback": {"set_trace"},
                  "Globals": {"linewidth", "max_print_depth"}, "DB": {"fetch", "find"}, "Portable": {"quote_to_string"},
                  "Time": {"now", "toString", "-"}}
OPEN_OK = re.compile(r"^[A-Za-z0-9_']+(?:Theory|Lib|Syntax|Simps)$")
QUAL_RX = re.compile(r"(?<![\w'.])([A-Za-z_][\w']*)\s*\.\s*([A-Za-z_][\w']*|[-+*/<>=!@#$%^&|~?:]+)")
OPEN_RX = re.compile(r"(?<![\w'])open(?![\w'])([^;\n]*)")
def struct_hits(text):
    out = []
    for m in QUAL_RX.finditer(text):
        a, b = m.group(1), m.group(2)
        if STRUCT_OK.match(a): continue
        if a in STRUCT_MEMBERS and b in STRUCT_MEMBERS[a]: continue
        out.append("%s.%s" % (a, b))
    for m in OPEN_RX.finditer(text):
        for w in m.group(1).split():
            if not OPEN_OK.match(w): out.append("open %s" % w)
    return out
# Holmakefile: --fast / CLINE_OPTIONS make every proof an oracle ("fast_proof")
MAKE_RULES = [("holmake-fast", re.compile(r"(?i)(?:--fast\b|\bfast\b|CLINE_OPTIONS|\bHOLHEAP\s*[+:?]?=|\bholpre_exec)"), "Holmakefile option that cheats/changes the build")]
# the T3 base heap (built from validated theories by harness/t3/baseheap) is the one allowed HOLHEAP value; references `$(HOLHEAP)` are fine
OK_HOLHEAP = re.compile(r"^\s*HOLHEAP\s*=\s*(?:\.\./harness/t3/baseheap/)?cl-base-heap\s*$")
STRING_NAMES = ("set_trace", "use-file")
COMPILED = [(n, re.compile(rx), why) for n, rx, why in RULES if n not in STRING_NAMES]
STRING_RULES = [(n, re.compile(rx), why) for n, rx, why in RULES if n in STRING_NAMES]   # need the string literal itself

STRUCT_OPEN = re.compile(r"^(?:Theorem|Triviality|Definition|Datatype|Inductive|CoInductive|Quote|Overload|Type|Termination|Theory)\b")

def blank(s):  # keep newlines so line numbers survive
    return re.sub(r"[^\n]", " ", s)

def strip_code(src, strings_in_comments, keep_strings=False):
    """blank out comments, strings, char literals; returns text of same length/line structure."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("(*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("(*", j): depth += 1; j += 2
                elif src.startswith("*)", j): depth -= 1; j += 2
                elif strings_in_comments and src[j] == '"':
                    j += 1
                    while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
                    j += 1
                else: j += 1
            out.append(blank(src[i:j])); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1] if keep_strings else blank(src[i:j + 1])); i = j + 1
        elif c == "#" and src.startswith('#"', i):
            j = i + 2
            while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
            out.append(blank(src[i:j + 1])); i = j + 1
        else:
            out.append(c); i += 1
    return "".join(out)

QUOTES = {"`": "`", "‘": "’", "“": "”"}
def strip_quotations(text):
    """blank term quotations `..` ‘..’ “..” (double-backtick too). returns (text, unbalanced?)"""
    out, i, n, bad = [], 0, len(text), False
    while i < n:
        c = text[i]
        if c in QUOTES:
            if c == "`" and text.startswith("``", i): close, k = "``", 2
            else: close, k = QUOTES[c], 1
            j = text.find(close, i + k)
            if j < 0: bad = True; out.append(text[i:]); break
            out.append(blank(text[i:j + len(close)])); i = j + len(close)
        else: out.append(c); i += 1
    return "".join(out), bad

HDR = re.compile(r"^(Theorem|Triviality|Definition|Datatype|Inductive|CoInductive|Quote)\b")
EQFORM = re.compile(r"^(?:Theorem|Triviality)\s+[\w']+\s*(?:\[[^\]]*\])?\s*=")   # `Theorem foo = <SML expr>`: all code
def blank_structured(lines):
    """blank the term/statement text of Theorem/Definition/Datatype/Inductive/Quote blocks (not SML);
    attribute lists before the ':', Proof..QED tactic code and Termination..End code stay scanned."""
    res, mode = [], None
    for s in lines:
        if mode is None:
            m = HDR.match(s)
            if m and ":" in s and not EQFORM.match(s):
                k = s.index(":")      # first colon: end of `Theorem name[attrs]` header
                res.append(s[:k + 1] + blank(s[k + 1:]))
                mode = "Proof" if m.group(1) in ("Theorem", "Triviality") else "End"
            else: res.append(s)
        elif mode == "code":            # Termination tactic: code until End
            res.append(s)
            if re.match(r"^End\b", s): mode = None
        elif re.match(r"^%s\b" % mode, s):
            res.append(s); mode = None
        elif mode == "End" and re.match(r"^Termination\b", s):
            res.append(s); mode = "code"
        else: res.append(blank(s))
    return res

def scan_sml(path, src):
    hits, notes = {}, []
    for sic in (False, True):
        code = strip_code(src, sic)
        lines = blank_structured(code.split("\n"))
        code, bad = strip_quotations("\n".join(lines))
        if bad: notes.append("unbalanced term quotation (rest of file unscanned in this lexing)")
        for ln, text in enumerate(code.split("\n"), 1):
            for name, rx, why in COMPILED:
                m = rx.search(text)
                if m: hits.setdefault((ln, name), (src.split("\n")[ln - 1].strip(), why))
            sh = struct_hits(text)
            if sh: hits.setdefault((ln, "struct-access"), (", ".join(sh) + "  <-  " + src.split("\n")[ln - 1].strip(),
                                                          "structure access or `open` outside the allow-list"))
    for ln, text in enumerate(src.split("\n"), 1):          # layer 1: raw text, no lexing
        m = RAW_RX.search(text)
        if m: hits.setdefault((ln, "raw:" + m.group(1)), (text.strip(), "forbidden word anywhere in the file (comments and term text included)"))
    code = strip_code(src, False, keep_strings=True)
    for ln, text in enumerate(code.split("\n"), 1):
        for name, rx, why in STRING_RULES:
            if rx.search(text): hits.setdefault((ln, name), (src.split("\n")[ln - 1].strip(), why))
    for nt in set(notes): hits[(1, "unbalanced-quotation")] = (nt, "cannot tell code from term text")
    return hits

def scan_make(path, src):
    hits = {}
    for ln, text in enumerate(src.split("\n"), 1):
        m = RAW_RX.search(text)
        if m: hits[(ln, "raw:" + m.group(1))] = (text.strip(), "forbidden word anywhere in the file")
    for ln, text in enumerate(src.split("\n"), 1):
        text = text.split("#")[0]
        if OK_HOLHEAP.match(text): continue
        for name, rx, why in MAKE_RULES:
            if rx.search(text): hits[(ln, name)] = (text.strip(), why)
    return hits

def main(argv):
    allow = set()
    while argv and argv[0] == "--allow":      # --allow RULE: hits of RULE are printed as `ALLOWED ...` and do not fail
        allow.add(argv[1]); argv = argv[2:]
    if argv and argv[0] == "--rules":
        for n, rx, why in RULES: print("%-16s %s" % (n, why))
        for n, rx, why in MAKE_RULES: print("%-16s %s (Holmakefile)" % (n, why))
        print("%-16s %s" % ("raw:<word>", "no lexing; words: " + " ".join(RAW_DENY)))
        print("%-16s %s" % ("struct-access", "closed world: allowed qualifiers " + STRUCT_OK.pattern + " ; members " + repr(sorted((k, sorted(v)) for k, v in STRUCT_MEMBERS.items()))))
        return 0
    if not argv: print(__doc__); return 2
    rc = 0
    for p in argv:
        try: src = open(p, encoding="utf-8", errors="replace").read()
        except OSError as e: print("%s: cannot read: %s" % (p, e)); rc = max(rc, 2); continue
        base = p.rsplit("/", 1)[-1]
        hits = scan_make(p, src) if base == "Holmakefile" or base.endswith(".mk") else scan_sml(p, src)
        for (ln, name), (text, why) in sorted(hits.items()):
            if name in allow: print("ALLOWED %s:%d: [%s] %s" % (p, ln, name, text[:200]))
            else: print("%s:%d: [%s] %s" % (p, ln, name, text[:160])); rc = max(rc, 1)
    return rc
sys.exit(main(sys.argv[1:]))
