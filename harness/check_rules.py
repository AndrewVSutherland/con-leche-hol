#!/usr/bin/env python3
"""Independent check of trusted/FragT_RulesScript.sml against whitepaper/Fragment/Rules.lean.

usage: check_rules.py RULES.lean FragT_RulesScript.sml

It shares no code with rules2hol.py.  For every constructor of the Lean mutual block and the HOL rule of the
same name it compares, premise by premise and for the conclusion:
  * the number of bound variables and their types,
  * the number of premises (Lean: top-level `→`; HOL: top-level `/\\` before `==>`),
  * the kind of each premise (relation name, `∀ p ∈ …` + relation name, membership, equation, boolean test,
    negated boolean test),
  * the multiset of bound-variable occurrences (after the ASCII renaming of names),
  * the multiset of numerals (HOL may only have extra `0`s: the default argument of liftN/inst),
  * the multiset of record fields / functions, through the fixed dictionary WORDS below.
Prints one line per rule and a summary; exit status 0 iff all rules agree."""
import re, sys, collections

RELS = ['DefEqLams', 'DefEqIn', 'DefEq', 'Infer', 'Red']
REN = {'₀': '0', '₁': '1', '₂': '2', '₃': '3', 'Γ': 'Gamma'}
DOUBLE = {'S', 'T', 'F', 'K', 'I', 'W', 'C', 'O', 'o'}
TYPES = {'List Expr': 'Expr list', 'List Level': 'Level list', 'List Name': 'Name list',
         'List RecRule': 'RecRule list', 'Nat': 'num'}
# Lean word -> HOL word (functions, methods, fields, constructors), compared as multisets per premise
WORDS = {'find?': 'Env_findQ', 'value?': 'ConstInfo_valueQ', 'length': 'LENGTH', 'hasPis': 'Expr_hasPis',
         'getD': 'List_getD', 'instL': 'Expr_instL', 'take': 'TAKE', 'drop': 'DROP', 'zip': 'ZIP',
         'map': 'MAP', 'inst': 'Expr_inst|inst', 'liftN': 'Expr_liftN', 'usesVar': 'Expr_usesVar',
         'subst': 'Level_subst', 'bvar': 'Expr_bvar', 'sort': 'Expr_sort|sort', 'const': 'Expr_const',
         'app': 'Expr_app', 'lam': 'Expr_lam', 'pi': 'Expr_pi', 'letE': 'Expr_letE', 'mkAppN': 'Expr_mkAppN',
         'piResidual': 'Expr_piResidual', 'piDomains': 'Expr_piDomains', 'instChain': 'Expr_instChain',
         'some': 'SOME', 'none': 'NONE', 'eqList': 'Level_eqList', 'eq': 'eq', 'le': 'le',
         'zero': 'Level_zero', 'succ': 'Level_succ', 'imax': 'Level_imax', 'recursor': 'ConstKind_recursor',
         'ctor': 'ConstKind_ctor|ctor', 'induct': 'ConstKind_induct', 'kind': 'kind', 'lparams': 'lparams',
         'type': 'type', 'nfields': 'nfields', 'rhs': 'rhs', 'k': 'k', 'PROJ1': 'FST', 'PROJ2': 'SND'}
HOL_SKIP = {'lo', 'toIndBase', 'MEM', 'oEL'}        # the oracle argument; IndSpec's parent field; ∈ ; [i]?
LEAN_SKIP = {'Level', 'LevelOracle', 'true', 'false', 'fun'}


def ren(n):
    n = ''.join(REN.get(c, c) for c in n)
    return n + n[-1] if n in DOUBLE else n


def strip_lean(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return re.sub(r'--.*', '', s)


def split_top(s, sep):
    out, depth, cur, i = [], 0, '', 0
    while i < len(s):
        c = s[i]
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur.strip())
            cur = ''
            i += len(sep)
            continue
        cur += c
        i += 1
    out.append(cur.strip())
    return out


def lean_rules(path):
    s = strip_lean(open(path).read())
    s = s[s.index('\nmutual'):]
    s = s[:re.search(r'^end\s*$', s, flags=re.M).start()]
    rel = None
    rules = collections.OrderedDict()
    for ch in re.split(r'^(?=inductive |  \| )', s, flags=re.M):
        m = re.match(r'inductive (\w+)', ch)
        if m:
            rel = m.group(1)
            continue
        m = re.match(r'  \| (\w+)', ch)
        if not m:
            continue
        rest = ' '.join(ch[m.end():].split())
        binders = []
        while rest.startswith('{'):
            j = rest.index('}')
            names, ty = rest[1:j].split(':')
            binders += [(ren(x), TYPES.get(ty.strip(), ty.strip())) for x in names.split()]
            rest = rest[j + 1:].strip()
        assert rest.startswith(':')
        parts = split_top(rest[1:], '→')
        rules[rel + '_' + m.group(1)] = (binders, parts[:-1], parts[-1])
    return rules


def hol_rules(path):
    s = open(path).read()
    s = s[s.index('Inductive Red:'):]
    s = s[:re.search(r'^End\s*$', s, flags=re.M).start()]
    rules = collections.OrderedDict()
    for ch in re.split(r'^\[', s, flags=re.M)[1:]:
        name, body = ch.split(':]', 1)
        body = ' '.join(body.split())
        assert body.startswith('(!') and body.endswith(')'), name
        body = body[2:-1]
        binders = []
        while body.startswith('('):
            j = body.index(')')
            x, ty = body[1:j].split(' : ')
            binders.append((x, ty))
            body = body[j + 1:].strip()
        assert body.startswith('.'), name
        parts = split_top(body[1:], '==>')
        assert len(parts) in (1, 2), name
        prem = split_top(parts[0], '/\\') if len(parts) == 2 else []
        rules[name] = (binders, prem, parts[-1])
    return rules


def lean_sig(p, bound):
    """(kind, variables, numerals, words) of a Lean premise / conclusion"""
    p = re.sub(r"(?<=[\w')])\.([12])\b", r' PROJ\1 ', p)          # p.1, p.2
    bound = bound | {ren(x) for x in re.findall(r'fun (\w+) =>', p)}
    if p.startswith('(∀'):
        m = re.match(r'∀ (\w+) ∈ (.*), (.*)$', p[1:-1])
        v = ren(m.group(1))
        k, vs, ns, ws = lean_sig(m.group(3), bound | {v})
        k2, vs2, ns2, ws2 = lean_sig(m.group(2) + ' = x', bound | {v, 'x'})
        vs2 = vs2 - collections.Counter(['x'])
        return ('forall:' + k, vs + vs2 + collections.Counter([v]), ns + ns2, ws + ws2)
    toks = re.findall(r"[A-Za-zΓ_][A-Za-z0-9_'₀-₉]*\??|[0-9]+", p)
    head = toks[0]
    if head in RELS:
        kind = head
    elif p.endswith('= true'):
        kind = 'bool'
    elif p.endswith('= false'):
        kind = 'not'
    elif ' ∈ ' in p:
        kind = 'mem'
    else:
        assert '=' in p, p
        kind = 'eq'
    vs, ns, ws = collections.Counter(), collections.Counter(), collections.Counter()
    for i, t in enumerate(toks):
        if i == 0 and t in RELS:
            continue
        if re.fullmatch(r'[0-9]+', t):
            ns[t] += 1
        elif ren(t) in bound:
            vs[ren(t)] += 1
        elif t in LEAN_SKIP:
            continue
        else:
            assert t in WORDS, 'unknown Lean word %r in %r' % (t, p)
            ws[t] += 1
    return (kind, vs, ns, ws)


def hol_sig(p, bound):
    bound = bound | set(re.findall(r'\\(\w+)\.', p))
    if p.startswith('(!'):
        m = re.match(r"\(!(\w+)\. MEM (\w+) \((.*)\) ==> (.*)\)$", p)
        v = m.group(1)
        assert m.group(2) == v
        k, vs, ns, ws = hol_sig(m.group(4), bound | {v})
        k2, vs2, ns2, ws2 = hol_sig('x = ' + m.group(3), bound | {v, 'x'})
        vs2 = vs2 - collections.Counter(['x'])
        return ('forall:' + k, vs + vs2 + collections.Counter([v]), ns + ns2, ws + ws2)
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+", p)
    head = toks[0]
    if head in RELS:
        kind = head
    elif p.startswith('~'):
        kind = 'not'
    elif head == 'MEM':
        kind = 'mem'
    elif len(split_top(p, ' = ')) == 2:
        kind = 'eq'
    else:
        kind = 'bool'
    vs, ns, ws = collections.Counter(), collections.Counter(), collections.Counter()
    for i, t in enumerate(toks):
        if i == 0 and t in RELS:
            continue
        if re.fullmatch(r'[0-9]+', t):
            ns[t] += 1
        elif t in bound:
            vs[t] += 1
        elif t in HOL_SKIP:
            continue
        else:
            ws[t] += 1
    return (kind, vs, ns, ws)


def same_words(lw, hw):
    """Lean words map to HOL words through WORDS ('a|b' = either spelling, decided by count)"""
    hw = collections.Counter(hw)
    for w, n in lw.items():
        alts = WORDS[w].split('|')
        for _ in range(n):
            for a in alts:
                if hw[a] > 0:
                    hw[a] -= 1
                    break
            else:
                return False
    return not +hw


def main():
    L, H = lean_rules(sys.argv[1]), hol_rules(sys.argv[2])
    ok = list(L) == list(H)
    if not ok:
        print('RULE NAMES/ORDER DIFFER', [n for n in L if n not in H], [n for n in H if n not in L])
    per = collections.Counter()
    for name in L:
        lb, lp, lc = L[name]
        if name not in H:
            continue
        hb, hp, hc = H[name]
        errs = []
        if lb != hb:
            errs.append('binders differ: %s vs %s' % (lb, hb))
        if len(lp) != len(hp):
            errs.append('premise count %d vs %d' % (len(lp), len(hp)))
        bound = {x for x, _ in lb} | {'env'}
        for i, (a, b) in enumerate(list(zip(lp, hp)) + [(lc, hc)]):
            ka, va, na, wa = lean_sig(a, bound)
            kb, vb, nb, wb = hol_sig(b, bound)
            where = 'conclusion' if i == len(lp) else 'premise %d' % (i + 1)
            if ka != kb:
                errs.append('%s: kind %s vs %s' % (where, ka, kb))
            if va != vb:
                errs.append('%s: variables %s vs %s' % (where, dict(va - vb), dict(vb - va)))
            extra = nb - na
            if (na - nb) or any(k != '0' for k in extra):
                errs.append('%s: numerals %s vs %s' % (where, dict(na), dict(nb)))
            if not same_words(wa, wb):
                errs.append('%s: words %s vs %s' % (where, dict(wa), dict(wb)))
        rel = name.split('_')[0]
        per[rel] += 1
        print('%-24s binders %2d  premises %2d  %s' % (name, len(lb), len(lp), 'OK' if not errs else 'MISMATCH'))
        for e in errs:
            print('    ' + e)
        ok = ok and not errs
    print('rules per relation: ' + ', '.join('%s %d' % (r, per[r]) for r in ['Red', 'DefEq', 'DefEqLams', 'DefEqIn', 'Infer']),
          '; total', sum(per.values()))
    print('ALL RULES AGREE' if ok else 'DIFFERENCES FOUND')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
