#!/usr/bin/env python3
"""Deliberately WRONG translations, to test the probes (sanity.sh): each is evaluated against the same golden file as the table's term.
usage: python3 mkwrong.py > wrong.tsv        (binders and result type of each probe are copied from templates.tsv)"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'templates.tsv'))]
hdr, rows = rows[0], rows[1:]
T = {r[0]: dict(zip(hdr, r)) for r in rows}
WRONG = [
    # (probe id, what is wrong, the wrong HOL term)
    ('Array.set!', 'index off by one', 'LUPDATE a3 (a2 + 1) a1'),
    ('Array.set!', 'naive splice: TAKE i ++ [v] ++ DROP (i+1) (appends when i >= size)', 'TAKE a2 a1 ++ [a3] ++ DROP (a2 + 1) a1'),
    ('Array.push', 'cons instead of snoc', 'a2 :: a1'),
    ('Array.range', 'one element too many', 'COUNT_LIST (a0 + 1)'),
    ('Array.replicate', 'one element too many', 'REPLICATE (a1 + 1) a2'),
    ('List.replicate@Char', 'one element too few', 'REPLICATE (a1 - 1) a2'),
    ('Array.foldl', 'elements folded in reverse order', 'FOLDL a2 a3 (REVERSE a4)'),
    ('GetElem.getElem@Array', 'index counted from the end', 'EL (LENGTH a5 - 1 - a6) a5'),
    ('GetElem.getElem@List', 'index off by one (with a default)', 'CL_List_getD a5 (a6 + 1) 424242'),
    ('Char.ofNat', 'no validity check (surrogates and values >= 0x110000 kept)', 'CL_Char_ofNatAux a0'),
    ('Char.ofNat', 'argument truncated to 32 bits first', 'CL_Char_ofNat (a0 MOD 4294967296)'),
    ('Char.ofNat', 'invalid code points become U+FFFD instead of U+0000',
     'if a0 < 55296 \\/ 57343 < a0 /\\ a0 < 1114112 then CL_Char_ofNatAux a0 else CL_Char_ofNatAux 65533'),
    ('Char.ofNat', 'bound of the range above the surrogates off by one (0xE000 rejected)',
     'if a0 < 55296 \\/ 57344 < a0 /\\ a0 < 1114112 then CL_Char_ofNatAux a0 else CL_Char_ofNatAux 0'),
    ('String.length', 'UTF-8 byte length instead of the number of characters',
     'SUM (MAP (\\c. if CL_Char_toNat c < 128 then 1 else if CL_Char_toNat c < 2048 then 2 else if CL_Char_toNat c < 65536 then 3 else 4) a0)'),
    ('String.startsWith', 'arguments swapped (s is a prefix of the pattern)', 'a1 <<= a2'),
    ('String.foldl', 'characters folded in reverse order', 'FOLDL a1 a2 (REVERSE a3)'),
    ('HAppend.hAppend@String', 'operands swapped', 'a5 ++ a4'),
    ('LE.le@UInt32', 'signed comparison', 'word_le a2 a3'),
    ('LT.lt@UInt32', 'signed comparison', 'word_lt a2 a3'),
    ('LE.le@UInt64', 'signed comparison', 'word_le a2 a3'),
    ('LE.le@Nat', 'strict instead of non-strict', 'a2 < a3'),
    ('LT.lt@Int', 'comparison of absolute values', 'ABS a2 < ABS a3'),
    ('Std.HashMap.getD@Nat', 'key and default swapped', 'CL_HashMap_getD a4 a6 a5'),
    ('Std.HashMap.size@Nat', 'largest key + 1 instead of the number of keys', 'if a4 = FEMPTY then 0 else MAX_SET (FDOM a4) + 1'),
    ('Std.HashMap.isEmpty@Nat', 'at most one key', 'CARD (FDOM a4) <= 1'),
    ('Std.HashSet.insert@Nat', 'insertion dropped', 'a3'),
    ('Std.HashSet.contains@Expr', 'non-emptiness of the set instead of membership', '~(a3 = FEMPTY)'),
    ('List.mapIdx', 'index and element swapped', 'MAPi (\\i x. a2 x i) a3'),
    ('List.any', 'all instead of any', 'EVERY a2 a1'),
    ('List.flatMap', 'results in reverse order', 'FLAT (REVERSE (MAP a2 a3))'),
    ('List.zipIdx', 'indices start one too high', 'CL_List_zipIdx a1 (a2 + 1)'),
    ('Nat.toDigits', 'base and number swapped', 'CL_Nat_toDigits a1 a0'),
    ('Option.getD', 'the default is always returned', 'a2'),
    ('Char.val', '16-bit truncation', '(w2w (n2w (CL_Char_toNat a0) : word16) : word32)'),
    ('ToString.toString@Nat', 'hexadecimal', 'CL_Nat_toDigits 16 a2'),
    ('Bind.bind@Option.const', 'the function is applied when the option is none', 'a5 7'),
    ('guard@Option', 'branches swapped', 'if a2 then NONE else SOME ()'),
]
print('\t'.join(['id', 'variant', 'template', 'binders', 'restype']))
for id, what, tm in WRONG:
    print('\t'.join([id, what, tm, T[id]['binders'], T[id]['restype']]))
