#!/usr/bin/env python3
"""Per-function table from a rows file (run.sh's $LOG.rows), grouped by the Lean module area.  usage: report_table.py ROWS"""
import sys, collections
ROOT = __file__.rsplit("/harness/", 1)[0]
mod = {}
for l in open(ROOT + "/docs/names_T2.tsv"):
    r = l.rstrip("\n").split("\t")
    if r[2] == "def": mod[r[1]] = r[4]
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.startswith("ROW")]
grp = collections.OrderedDict()
for _, fn, n, bad, _t in rows:
    m = mod.get(fn)
    area = "probes of coremap entries (Lean core vs HOL library)" if fn.startswith("PROBE_") else "opaque-hash calibration (model vs Lean's native hash)" if fn in ("CL_mixHash", "CL_String_hash", "CL_natBigHash") else (m.split("_")[0] + "/" + (m.split("_")[1] if len(m.split("_")) > 1 else "")) if m else "?"
    grp.setdefault(area, []).append((fn.replace("CL_", "", 1), int(n), int(bad)))
tot = sum(int(r[2]) for r in rows); bad = sum(int(r[3]) for r in rows if not r[1].startswith("PROBE_KNOWN"))
for a in sorted(grp):
    print("- **%s** (%d): %s" % (a, len(grp[a]), ", ".join("%s %d%s" % (f, n, "" if b == 0 else " (%d MISMATCH)" % b) for f, n, b in sorted(grp[a]))))
print("\nTOTAL %d cases in %d golden files, %d mismatches (excluding KNOWN groups)" % (tot, len(rows), bad))
