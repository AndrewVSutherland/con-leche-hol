#!/usr/bin/env python3
"""RESULT_TABLE.md from templates.tsv and the output of the last run (out/rows.tsv, out/uses.tsv, out/templates_parsed.tsv).
usage: python3 table.py > RESULT_TABLE.md"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
def tsv(f):
    return [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, f)) if l.strip()]
T = tsv('templates.tsv'); hdr, T = T[0], [dict(zip(T[0], r)) for r in T[1:]]
rows = {r[1]: r for r in tsv('out/rows.tsv')}
parsed = {r[1]: r for r in tsv('out/templates_parsed.tsv')}
uses = {}
for r in tsv('out/uses.tsv'):
    if r[0] == 'USES':
        uses[(r[1], r[4] if len(r) > 4 else '')] = (r[2], r[3])
def md(s):
    return s.replace('|', '\\|')
print('# harness/eval_coremap3: result of the last run\n')
print('One row per entry and branch of `harness/t3/coremap3.py` (`templates.tsv`). "HOL term": what the generator emits, a<i> = the translation of')
print('the Lean argument at position i. "Lean uses": occurrences of the branch in the elaborated terms of the T3 declarations of')
print('`harness/t3/export.jsonl` (not frozen in T2); a subterm that Lean repeats in an instance argument or a `match` motive is counted each time,')
print('so this is an upper bound of the translated occurrences. "HOL uses": stored definitions/theorems of the 58 `CLT3_*` theories that contain')
print('an instance of the term / number of instances (constants compared by theory and name, types not compared; derived equations are stored')
print('theorems too; `*` = the term has only list/unit constructors, so the count is not specific; `-` = the term is a bare argument).')
print('"prelude": the term is one definition (or constructor) of `CLT3_Prelude` applied to the arguments; `harness/eval_prelude` evaluates')
print('that constant on more cases. Here the same constant is evaluated through the table\'s term, i.e. with the table\'s argument order.\n')
print('| # | probe (Lean constant @ instance) | branch | HOL term | Lean uses | HOL uses | cases | mismatches | prelude |')
print('|---|---|---|---|---|---|---|---|---|')
n = m = 0
GENERIC = {'list$CONS list$NIL', 'list$NIL', 'one$one', ''}
for i, t in enumerate(T):
    r = rows.get(t['id'])
    p = parsed.get(t['id'])
    consts = p[4] if p else ''
    u = uses.get((t['template'], consts), ('-', '-'))
    us = '-' if u[0] == '-' else '%s / %s%s' % (u[0], u[1], '*' if consts in GENERIC else '')
    cs = consts.split()
    prel = 'yes' if cs and all(c.startswith('CLT3_Prelude$') for c in cs) and len(cs) == 1 else ''
    nc, nm = (int(r[3]), int(r[4])) if r else (0, 0)
    n += nc; m += nm
    print('| %d | `%s` | %s | `%s` | %s | %s | %d | %d | %s |' % (i + 1, t['id'], md(t['branch']), md(t['template']), t['occ'], us, nc, nm, prel))
print('| | **total** | | | | | **%d** | **%d** | |' % (n, m))
print()
np_ = sum(1 for t in T if (lambda cs: len(cs) == 1 and cs[0].startswith('CLT3_Prelude$'))(parsed[t['id']][4].split()))
print('%d rows over the %d Lean constants of the table; %d rows are a single `CLT3_Prelude` definition (also evaluated by `harness/eval_prelude`).' %
      (len(T), len(set(t['lean'] for t in T)), np_))
print()
print('Branches of the table without a row (not evaluated): `Bind.bind` / `Pure.pure` / `MonadExcept.throw` at the monads `fueled` and `pair`')
print('(`CL_FueledM_*`, `CL_PairM_*`) and `List.mapM` at `Except` (`CL_List_mapM_exc`). These HOL constants are defined in `harness/t3/lemmas/`')
print('(the untrusted layer), not in `trusted_t2`/`trusted_t3`; `coremap3.monad` returns `fueled`/`pair` only through a generator with a `monad_of` method, and')
print('`mktemplates.py` checks that every occurrence of every entry in the T3 declarations of `export.jsonl` falls under the branch of a row above.')
