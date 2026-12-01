#!/usr/bin/env python3
"""coremap coverage: for every HOL term of harness/t2/coremap.py (Lean-core constant -> HOL), which trusted definitions use it directly
and how many golden cases evaluate a definition that uses it.   usage: coverage.py > table (markdown)"""
import re, os, glob, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "../.."))
defs = {}
for f in glob.glob(ROOT + "/trusted_t2/CLT_*Script.sml"):
    s = open(f).read()
    for m in re.finditer(r"Definition (\w+)_def:(.*?)\nEnd", s, re.S):
        defs[m.group(1)] = m.group(2)
cases = {}
for f in glob.glob(HERE + "/golden/*.tsv"):
    n = os.path.basename(f)[:-4]
    if n != "pool": cases[n] = sum(1 for _ in open(f))
# (coremap.py entry -> regex over HOL source)
T = [("List.zip", r"\bZIP\b"), ("List.foldl", r"\bFOLDL\b"), ("List.foldr", r"\bFOLDR\b"), ("List.find?", r"\bFIND\b"),
     ("Min.min (Nat)", r"\bMIN\b"), ("Max.max (Nat) / Nat.max", r"\bMAX\b"), ("Max.max (UInt64)", r"CL_UInt64_max"),
     ("Nat.gcd", r"\bgcd\b"), ("HPow (Nat) `**`", r"\*\*"), ("HDiv Nat `DIV`", r"\bDIV\b"), ("HMod Nat `MOD`", r"\bMOD\b"),
     ("HDiv UInt64 word_div", r"\bword_div\b"), ("HMod UInt64 word_mod", r"\bword_mod\b"),
     ("UInt32 xor/or/shifts", r"\bword_(xor|or|lsl|lsr)\b"), ("UInt64 <= / < (word_ls/lo)", r"\bword_l[so]\b|<=\+|<\+"),
     ("UInt64.ofNat n2w", r"\bn2w\b"), ("UInt64.toNat w2n", r"\bw2n\b"), ("toUInt32/toUInt64 w2w", r"\bw2w\b"),
     ("Nat.land/lor/xor", r"CL_Nat_(land|lor|xor)\b"), ("Nat.shiftLeft/Right", r"CL_Nat_shift(Left|Right)\b"),
     ("List.drop", r"\bDROP\b"), ("List.take", r"\bTAKE\b"), ("List.all (EVERY)", r"\bEVERY\b"), ("List.contains/mem (MEM)", r"\bMEM\b"),
     ("List.length", r"\bLENGTH\b"), ("List.map", r"\bMAP\b"), ("List.getD (CL_List_getD)", r"CL_List_getD"),
     ("List.range (COUNT_LIST)", r"\bCOUNT_LIST\b"), ("List.reverse", r"\bREVERSE\b"), ("List.isEmpty (NULL)", r"\bNULL\b"),
     ("List ++", r"\+\+"), ("xs[i]? (oEL)", r"\boEL\b"), ("Option.map", r"\bOPTION_MAP\b"), ("Option.isSome", r"\bIS_SOME\b"),
     ("Prod.fst/snd", r"\b(FST|SND)\b"), ("HashMap.insert `|+`", r"\|\+"), ("HashMap getElem? FLOOKUP", r"\bFLOOKUP\b"),
     ("HashMap {} FEMPTY", r"\bFEMPTY\b"), ("Char.toNat", r"CL_Char_toNat"), ("mixHash", r"CL_mixHash\b"), ("String.hash", r"CL_String_hash"),
     ("Nat `-` (truncated), `/`", r" - ")]
# transitive closure: an evaluated definition exercises an entry if it, or something it (transitively) calls, uses it
names = set(defs)
calls = {d: set(t for t in re.findall(r"CL_\w+", b) if t in names and t != d) for d, b in defs.items()}
def reaches(d, targets, seen=None):
    seen = seen if seen is not None else set()
    if d in targets: return True
    seen.add(d)
    return any(reaches(c, targets, seen) for c in calls[d] if c not in seen)
PROBES = {"List.zip": "PROBE_zip (equal and unequal lengths)", "List.foldl": "PROBE_foldl", "List.foldr": "PROBE_foldr", "List.find?": "PROBE_find",
 "Min.min (Nat)": "PROBE_nat", "Max.max (Nat) / Nat.max": "PROBE_nat", "Nat.gcd": "PROBE_nat", "HPow (Nat) `**`": "PROBE_nat", "HDiv Nat `DIV`": "PROBE_nat",
 "HMod Nat `MOD`": "PROBE_nat", "HDiv UInt64 word_div": "PROBE_word64", "HMod UInt64 word_mod": "PROBE_word64", "UInt32 xor/or/shifts": "PROBE_word32",
 "UInt64 <= / < (word_ls/lo)": "PROBE_word64", "UInt64.ofNat n2w": "PROBE_word64", "UInt64.toNat w2n": "PROBE_word64", "toUInt32/toUInt64 w2w": "PROBE_word32/64",
 "Max.max (UInt64)": "PROBE_word64", "Nat.land/lor/xor": "PROBE_nat", "Nat.shiftLeft/Right": "PROBE_nat", "List.drop": "PROBE_take_drop", "List.take": "PROBE_take_drop",
 "List.all (EVERY)": "PROBE_list", "List.contains/mem (MEM)": "PROBE_list", "List.length": "PROBE_list", "List.map": "PROBE_list", "List.getD (CL_List_getD)": "PROBE_getD",
 "List.range (COUNT_LIST)": "PROBE_range", "List.reverse": "PROBE_list", "List.isEmpty (NULL)": "PROBE_list", "List ++": "PROBE_list", "xs[i]? (oEL)": "PROBE_getD",
 "Option.map": "PROBE_option", "Option.isSome": "PROBE_option", "Prod.fst/snd": "PROBE_option", "HashMap.insert `|+`": "PROBE_hashmap",
 "HashMap getElem? FLOOKUP": "PROBE_hashmap", "HashMap {} FEMPTY": "PROBE_hashmap", "Nat `-` (truncated), `/`": "PROBE_nat", "mixHash": "CL_mixHash", "String.hash": "CL_String_hash"}
print("| coremap entry (HOL) | trusted defs using it | evaluated defs reaching it (e.g.) | probe group | status |\n|---|---|---|---|---|")
for name, rx in T:
    users = set(d for d, b in defs.items() if re.search(rx, b))
    ev = [(d, cases[d]) for d in cases if d in defs and reaches(d, users)]
    st = "covered by defs" if ev else ("probe only" if users else "unused")
    top = ", ".join(d.replace("CL_", "") for d, c in sorted(ev, key=lambda x: -x[1])[:2])
    print("| %s | %d | %d (%s) | %s | %s |" % (name, len(users), len(ev), top, PROBES.get(name, "-"), st))
sys.exit(0)
print("| coremap entry (HOL) | trusted defs using it | evaluated defs (cases) | status |\n|---|---|---|---|")
for name, rx in T:
    users = sorted(d for d, b in defs.items() if re.search(rx, b))
    ev = [(d, cases[d]) for d in users if d in cases]
    st = "covered" if ev else ("NOT COVERED" if users else "unused by a def")
    top = ", ".join("%s %d" % (d.replace("CL_", ""), c) for d, c in sorted(ev, key=lambda x: -x[1])[:3])
    print("| %s | %d | %d (%s) | %s |" % (name, len(users), len(ev), top, st))
