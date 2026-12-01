#!/usr/bin/env python3
"""Classify the `def`s with flag S of docs/names_T2.tsv: evaluated (has a golden file) or not evaluable (reason).  usage: notevaluable.py"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "../.."))
g = set(f[:-4] for f in os.listdir(HERE + "/golden") if f.endswith(".tsv"))
sig = {}; cur = None
for l in open(ROOT + "/docs/signatures_T2.txt"):
    m = re.match(r"^(\S+) : (.*)", l)
    if m: cur = m.group(1); sig[cur] = m.group(2)
    elif cur: sig[cur] += " " + l.strip()
ok = []; no = {}
for l in open(ROOT + "/docs/names_T2.tsv"):
    r = l.rstrip("\n").split("\t")
    if r[2] != "def" or r[3] != "S": continue
    s = sig[r[0]].replace("ConLeche.", ""); n = r[0].replace("ConLeche.", "")
    if r[1] in g: ok.append(n); continue
    if "Decidable" in s: why = "decEq instance: no HOL object (plan §a7: `=` is HOL's)"
    elif "SetTheory" in s or "SetModel" in s or "{V" in s or "Type w" in s: why = "mentions the set universe V (type variable / SetTheory record)"
    elif s.split("→")[-1].strip().startswith("Prop") or s.endswith("Prop"): why = "Prop-valued (relation/predicate with ∀/∃ over lists, indices, Env or the model)"
    else: why = "other: " + s[:80]
    no.setdefault(why, []).append(n)
print("evaluated: %d   not evaluable: %d" % (len(ok), sum(len(v) for v in no.values())))
for why, ns in no.items(): print("\n- %s (%d): %s" % (why, len(ns), ", ".join(ns)))
