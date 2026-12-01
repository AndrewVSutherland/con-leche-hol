#!/usr/bin/env python3
"""treecheck.py SCRATCH DIR...   -- static checks of the tree that verify.sh builds (used by verify.sh; exit 1 and one line per problem).
DIR... are the directories a tier scans and builds, relative to SCRATCH.  Why each check exists: docs/TRUST_MODEL.md (each one closes a
planted attack of harness/selftest).

1. Only these files may be in a built directory: <Name>Script.sml, Holmakefile, FROZEN.sha256, TOP_STATEMENTS.txt, README.md,
   .gitignore; no sub-directory except the build's own .hol/.  (A stray .sml, hol-config, heap, object or data file is code or
   input that the scan and the frozen list do not cover.)
2. Every script starts its theory with `Theory <Name>` where <Name> is the file's own name, and declares one theory.
3. A theory name occurs once in DIR...: a script named like a frozen trusted theory in a proof directory would shadow it for every
   later theory and for the checking session (same theory name, same constant names, other definitions).
4. Nowhere in SCRATCH: .hol_preexec (Holmake EXECUTES its text before building, also from parent directories), .holpath,
   .HOLMK, .holobjs, hol-config files."""
import os, re, sys

ALLOWED = {"Holmakefile", "FROZEN.sha256", "TOP_STATEMENTS.txt", "README.md", ".gitignore"}
SPECIAL = {".hol_preexec", ".holpath", ".HOLMK", ".holobjs", "hol-config.sml", "hol-config.ML", ".hol-config", ".hol-config.sml", ".hol-config.ML"}
SCRIPT = re.compile(r"^([A-Za-z][A-Za-z0-9_]*)Script\.sml$")
HEADER = re.compile(r"^Theory[ \t]+([A-Za-z][A-Za-z0-9_]*)[ \t]*(?:\[[^\]\n]*\])?[ \t]*$", re.M)
ANYHDR = re.compile(r"^[ \t]*Theory(?![\w'])", re.M)

def main(argv):
    if len(argv) < 2: print(__doc__); return 2
    root, dirs = argv[0], argv[1:]
    errs, seen = [], {}
    for d in dirs:
        p = os.path.join(root, d)
        if not os.path.isdir(p): errs.append("%s: not a directory" % d); continue
        for f in sorted(os.listdir(p)):
            q = os.path.join(p, f)
            if os.path.islink(q): errs.append("%s/%s: symbolic link" % (d, f)); continue
            if os.path.isdir(q):
                if f != ".hol": errs.append("%s/%s/: unexpected sub-directory" % (d, f))
                continue
            m = SCRIPT.match(f)
            if not m:
                if f not in ALLOWED: errs.append("%s/%s: unexpected file (allowed: *Script.sml %s)" % (d, f, " ".join(sorted(ALLOWED))))
                continue
            name = m.group(1)
            if name in seen: errs.append("theory %s occurs twice: %s/%s and %s/%s (shadowing)" % (name, seen[name], f, d, f))
            seen[name] = d
            try: src = open(q, encoding="utf-8").read()
            except (OSError, UnicodeDecodeError) as e: errs.append("%s/%s: unreadable (%s)" % (d, f, e)); continue
            hs = HEADER.findall(src)
            if len(ANYHDR.findall(src)) != 1 or hs != [name]:
                errs.append("%s/%s: must contain exactly one line `Theory %s` (found %s)" % (d, f, name, hs or "none"))
    for dp, dn, fn in os.walk(root):
        if os.path.basename(dp) == "_logs": dn[:] = []; continue
        for x in list(dn) + fn:
            if x in SPECIAL: errs.append("%s: %s is not allowed anywhere in the tree" % (os.path.relpath(os.path.join(dp, x), root), x))
        dn[:] = [x for x in dn if x != ".hol"]
    for e in errs: print(e)
    if not errs: print("tree OK: %d scripts in %d dirs, one theory each, names unique, only expected files, no hook/config files" % (len(seen), len(dirs)))
    return 1 if errs else 0
sys.exit(main(sys.argv[1:]))
