#!/usr/bin/env python3
"""t4_from_gen.py GEN_OUT TRUSTED_T3 (--write|--check) TRUSTED_T4
trusted_t4/ is exactly what harness/t3/gen3.py ADDS to trusted_t3/ when the roots of harness/t4/roots.txt (the consistency theorems
of ConLeche/Semantics/IsModelBasis.lean and NoFalse.lean) are exported together with ConLeche.model_exists:
  CLT4_IsModelBasisScript.sml = a fixed header + the definitions the generator appends to CLT3_IsModelScript.sml;
  TOP_STATEMENTS.txt          = a fixed header + the statements the generator inserts into TOP_STATEMENTS.txt
                                + harness/t4/composed_statements.txt (hand-written, marked as such).
Every other generated file must be identical to trusted_t3/ (the closure of model_exists is unchanged), and the generated
CLT3_IsModelScript.sml must be the frozen one followed by the appended block.  --write creates the two files; --check compares them
(exit 0 = identical).  GEN_OUT is the output directory of gen3.py on the extended export (harness/regen_check.sh does all of it)."""
import sys, os, difflib
gen, t3, mode, t4 = sys.argv[1:5]
here = os.path.dirname(os.path.abspath(__file__))
rd = lambda p: open(p, encoding='utf-8').read()
errs = []
for f in sorted(os.listdir(gen)):
    if f in ('CLT3_IsModelScript.sml', 'TOP_STATEMENTS.txt'): continue
    if not os.path.exists(os.path.join(t3, f)) or rd(os.path.join(gen, f)) != rd(os.path.join(t3, f)):
        errs.append('generated %s differs from trusted_t3 (closure of model_exists changed?)' % f)
old, new = rd(os.path.join(t3, 'CLT3_IsModelScript.sml')), rd(os.path.join(gen, 'CLT3_IsModelScript.sml'))
if not new.startswith(old): errs.append('generated CLT3_IsModelScript.sml is not the frozen file plus an appended block')
block = new[len(old):]
hdr = old.split('\n')
anc = [l for l in hdr if l.startswith('Ancestors ')][0]
theory = ('Theory CLT4_IsModelBasis\n' + anc + ' CLT3_IsModel\nLibs intLib wordsLib\n\n'
          'val _ = (intLib.deprecate_int (); numLib.prefer_num ());\n' + block)
o, n = rd(os.path.join(t3, 'TOP_STATEMENTS.txt')).split('\n'), rd(os.path.join(gen, 'TOP_STATEMENTS.txt')).split('\n')
ins = []
for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, o, n, autojunk=False).get_opcodes():
    if tag == 'insert': ins += n[j1:j2]
    elif tag != 'equal': errs.append('generated TOP_STATEMENTS.txt changes or deletes lines of the frozen one')
top = ('# Top statements of T4 as HOL4 terms over trusted_t2/CLT_*, trusted_t3/CLT3_* and trusted_t4/CLT4_IsModelBasis.\n'
       '# Format: `== NAME` starts a statement; the term follows up to the next `==`; lines starting with `#` are comments.\n'
       '# GENERATED part (harness/t3/gen3.py on the roots of harness/t4/roots.txt, from the elaborated Lean statements;\n'
       '# `[SetTheory V]` is the hypothesis `CL_SetTheory L`): the five Lean theorems below.\n#\n'
       + '\n'.join(ins).strip('\n') + '\n' + rd(os.path.join(here, 'composed_statements.txt')))
want = {'CLT4_IsModelBasisScript.sml': theory, 'TOP_STATEMENTS.txt': top}
if mode == '--write':
    os.makedirs(t4, exist_ok=True)
    for f, s in want.items(): open(os.path.join(t4, f), 'w', encoding='utf-8').write(s)
else:
    for f, s in want.items():
        p = os.path.join(t4, f)
        if not os.path.exists(p) or rd(p) != s: errs.append('%s is not the generator\'s addition' % p)
if errs: print('\n'.join(errs)); sys.exit(1)
print('trusted_t4: %d generated definitions, %d generated statements (%s)' % (block.count('\nDefinition '), sum(l.startswith('== ') for l in ins), mode[2:]))
