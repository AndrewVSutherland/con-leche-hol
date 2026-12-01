#!/usr/bin/env python3
"""check_baseheap.py [harness/t3/baseheap/Holmakefile]  -- strict validation of the T3 base-heap Holmakefile (used by verify.sh).
The file must be exactly the fixed template below with BARE_THYS entries `../../../(trusted_t2|trusted_t3|rules)/<Name>Theory`, each
naming an existing <Name>Script.sml, no duplicates. Exit 0 and one summary line if OK; else the offending lines and exit 1."""
import sys, os, re
path = sys.argv[1] if len(sys.argv) > 1 else "harness/t3/baseheap/Holmakefile"
base = os.path.dirname(os.path.abspath(path))
L = open(path, encoding="utf-8").read().split("\n")
if L and L[-1] == "": L.pop()
HEAD = ["INCLUDES = ../../../trusted_t2 ../../../trusted_t3 ../../../rules", "", "ifdef POLY", "HOLHEAP = cl-base-heap",
        "EXTRA_CLEANS = $(HOLHEAP) $(HOLHEAP).o"]
TAIL = ["DEPS = $(patsubst %,%.uo,$(BARE_THYS))", "$(HOLHEAP): $(DEPS)",
        "\t$(protect $(HOLDIR)/bin/buildheap) -o $(HOLHEAP) $(BARE_THYS)", "endif"]
errs = []
def err(n, m): errs.append("%s:%d: %s" % (path, n, m))
for i, h in enumerate(HEAD):
    if i >= len(L) or L[i] != h: err(i + 1, "expected fixed line: %r" % h)
if len(L) < len(HEAD) + 1 + len(TAIL): sys.exit("\n".join(errs + ["file too short"]) or "file too short")
if L[-len(TAIL):] != TAIL: err(len(L) - len(TAIL) + 1, "tail is not the fixed template %r" % TAIL)
entries = []
body = L[len(HEAD):len(L) - len(TAIL)]
ent = re.compile(r"^(?:BARE_THYS = |  )\.\./\.\./\.\./(trusted_t2|trusted_t3|rules)/([A-Za-z0-9_]+)Theory( \\)?$")
for k, l in enumerate(body):
    n = len(HEAD) + k + 1
    m = ent.match(l)
    if not m: err(n, "not a BARE_THYS entry: %r" % l); continue
    if (k == 0) != l.startswith("BARE_THYS = "): err(n, "BARE_THYS must start at its first line only")
    if (k == len(body) - 1) == bool(m.group(3)): err(n, "line continuation (' \\') must be on every entry but the last")
    d, name = m.group(1), m.group(2)
    if not os.path.exists(os.path.join(base, "../../..", d, name + "Script.sml")): err(n, "no %s/%sScript.sml" % (d, name))
    if (d, name) in entries: err(n, "duplicate entry %s/%s" % (d, name))
    entries.append((d, name))
if not entries: err(len(HEAD) + 1, "empty BARE_THYS")
if errs: print("\n".join(errs[:20])); sys.exit(1)
c = {}
for d, _ in entries: c[d] = c.get(d, 0) + 1
print("baseheap Holmakefile OK: %d theories (%s)" % (len(entries), ", ".join("%s %d" % kv for kv in sorted(c.items()))))
