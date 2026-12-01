#!/usr/bin/env python3
"""Generate the trusted HOL4 theories of T3 (what T2 lacks) from Lean's elaborated terms.
usage: gen3.py OUTDIR     reads harness/t3/export.jsonl (harness/t3/Export.lean), docs/names_T3.tsv, /root/graph/T3.jsonl,
                          docs/check_t2/pairing.tsv (frozen T2 declarations).  Extends harness/t2/gen.py; see STATEMENT_MAP_T3.md."""
import sys, os, json, re, collections
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 't2')); sys.path.insert(0, os.path.join(HERE, '..'))
import gen as G2
from gen import Gen, Cx, fvs, subst, flat, lay, sanitize, sanitize_field
import coremap, coremap3, manual, manual3
from coremap import head
from holname import clname, theory
coremap.CORE.update(coremap3.CORE3)
manual.BADVARS |= manual3.BADVARS
G2.manual = manual
G2.RECPREC = 1999
G2.DOLIFT = 'r'
G2.LETPREC = 451
sys.setrecursionlimit(100000)

BIND = {'CL_StateT_bind', 'CL_Except_bind'}
_af = os.path.join(HERE, 'annotate.txt')
ANNOTATE = set(open(_af).read().split()) if os.path.exists(_af) else set()

class Gen3(Gen):
    def __init__(self):
        rows = [json.loads(l) for l in open(os.path.join(HERE, 'export.jsonl'))]
        self.decls = collections.OrderedDict((r['name'], r) for r in rows if 'name' in r)
        self.matchers = {r['matcher']: r for r in rows if 'matcher' in r}
        self.beq = [r for r in rows if 'beq' in r]
        self.hol = {}           # the first line of a Lean name is its own HOL name (later lines: monad instances of the untrusted layer)
        for l in open(os.path.join(ROOT, 'docs/names_T3.tsv')):
            self.hol.setdefault(l.split('\t')[0], l.split('\t')[1])
        for n in self.decls:
            self.hol.setdefault(n, clname(n))
        self.src = {}
        for l in open('/root/graph/T3.jsonl'):
            d = json.loads(l); self.src[d['name']] = d
        self.t2 = {}
        for l in open(os.path.join(ROOT, 'docs/check_t2/pairing.tsv')):
            r = l.rstrip('\n').split('\t'); self.t2[r[0]] = r
        self.ctors, self.projs = {}, {}
        for d in self.decls.values():
            if d['kind'] == 'inductive':
                d['cls'] = self.classify(d)
                for i, c in enumerate(d['ctors']):
                    self.ctors[c['name']] = (d, i)
                for f, p in zip(d['fields'], d['projs']):
                    self.projs[p] = (d, f)
        self.refs = collections.defaultdict(set)
        self.cur = None
        self.open = None
        self.erased = {}
        self.guards = []
        self.amb = set()

    def classify(self, d):
        c = Gen.classify(self, d)
        if c == 'model' and d['name'] not in self.t2:
            return 'record'          # data fields kept, proof fields dropped (FEnv)
        return c

    def restype(self, d):
        t = d['type']
        while t[0] == 'pi':
            t = t[4]
        return t

    def is_tyabbrev(self, n):
        return n in self.decls and self.decls[n]['kind'] == 'def' and self.restype(self.decls[n]) == ['sort', 'Type']

    def ty2(self, j):
        par = lambda r, lim: '(%s)' % r[0] if r[1] >= lim else r[0]
        k = j[0]
        h = head(j); args = j[2:] if k == 'a' else []
        if k == 'a' and j[1][0] == 'v':                  # `m α` for a monad parameter m: StateT CState (Except CheckError) α
            return self.ty2(['a', ['c', 'ConLeche.Cached.CheckCM']] + args)
        if h == 'Except':
            return ('(%s, %s) CL_Except' % (self.ty2(args[0])[0], self.ty2(args[1])[0]), 1)
        if h == 'StateT':
            inner = self.ty2(['a', args[1], ['a', ['c', 'Prod'], args[2], args[0]]] if args[1][0] != 'a'
                             else args[1] + [['a', ['c', 'Prod'], args[2], args[0]]])
            return ('%s -> %s' % (par(self.ty2(args[0]), 3), inner[0]), 3)
        if h == 'Std.HashMap':
            return ('(%s |-> %s)' % (par(self.ty2(args[0]), 2), par(self.ty2(args[1]), 2)), 0)
        if h == 'Std.HashSet':
            return ('(%s |-> unit)' % par(self.ty2(args[0]), 2), 0)     # finite by type, as HashMap: a finite map to the one-element type
        if h == 'Sum':
            return ('%s + %s' % (par(self.ty2(args[0]), 2), par(self.ty2(args[1]), 2)), 2)
        if h == 'PUnit':
            return ('unit', 0)
        if h is not None and self.is_tyabbrev(h):
            self.refs[self.cur].add(h)
            bs, _, rhs = self.eqn(self.decls[h])
            m = {b[0]: a for b, a in zip(bs, args)}
            body = subst(rhs, m)
            rest = args[len(bs):]
            if rest:
                body = (body + rest) if body[0] == 'a' else ['a', body] + rest
            return self.ty2(body)
        if h in self.decls and self.decls[h]['kind'] == 'inductive' and self.decls[h]['cls'] in ('record', 'datatype') \
                and self.decls[h]['numParams'] > 0:
            d = self.decls[h]; self.refs[self.cur].add(h)
            tys = [self.ty2(a) for a, p in zip(args, d['params']) if not (a[0] == 'v' and sanitize(a[2]) == 'm') and a[0] != 'pi'
                   and not self.is_monad(a)]
            pre = ('(%s) ' % ', '.join(t[0] for t in tys)) if len(tys) > 1 else (par(tys[0], 2) + ' ' if tys else '')
            return (pre + self.hol[h], 1 if tys else 0)
        return Gen.ty2(self, j)

    def skip_binder(self, tyj):
        return head(tyj) in ('Monad', 'MonadExceptOf')

    def is_monad(self, a):
        return head(a) in ('StateT', 'ConLeche.Cached.CheckCM', 'Except', 'ConLeche.CheckM')

    def keep(self, p, a=None):
        k = p['kind']
        if k in ('inst:Monad', 'inst:MonadExceptOf'):
            return False
        return Gen.keep(self, p, a)

    def default(self, inst, cx):
        h = head(inst); a = inst[2:] if inst[0] == 'a' else []
        if h == 'instInhabitedList':
            return ('list', [])
        if h == 'instInhabitedOption':
            return ('const', 'NONE')
        if h == 'instInhabitedProd':
            return ('tuple', [self.default(a[2], cx), self.default(a[3], cx)])
        return Gen.default(self, inst, cx)

    def tostring_fn(self, inst, cx):
        h = head(inst); a = inst[2:] if inst[0] == 'a' else []
        if h == 'instToStringNat':
            return ('const', 'CL_Nat_repr')
        if h == 'instToStringString':
            return ('const', 'I')
        if h == 'instToStringBool':
            return ('const', 'CL_Bool_toString')
        if h == 'instToStringList':
            return ('app', ('const', 'CL_List_toString'), [self.tostring_fn(a[1], cx)])
        d = self.decls[h]
        rhs = self.eqn(d)[2]
        assert head(rhs) == 'ToString.mk', rhs[:2]
        return self.t(rhs[3], cx)

    def app_hook(self, n, args, cx):
        if cx.pattern and n == 'OfNat.ofNat' and len(args) == 3 and args[0] == ['c', 'Nat'] and 0 < int(args[1][1]) <= 16:
            r = ('num', '0')           # a numeral pattern k > 0 is written SUC (… 0): HOL4's clause compiler needs constructors
            for _ in range(int(args[1][1])):
                r = ('app', ('const', 'SUC'), [r])
            return r
        if n in self.ctors:
            d, i = self.ctors[n]
            if d['cls'] == 'record' and not cx.pattern:
                rest = args[d['numParams']:]
                fs = self.fields(d)
                if len(rest) == len(fs):
                    self.refs[self.cur].add(d['name'])
                    r = ('rec', [(sanitize_field(f[1]), self.t(a, cx)) for f, a in zip(fs, rest) if not f[3]])
                    # field names shared with another record: HOL4 would pick a record type by the names alone
                    if self.hol[d['name']] in self.amb and d['numParams'] == 0:
                        r = ('annot', r, self.hol[d['name']])
                    return r
                if any(f[3] for f in fs):
                    raise ValueError('partial application of a constructor with proof fields: %s' % n)
        if self.open and n in self.open['members']:
            o = self.open
            if len(args) < 4:
                raise ValueError('block member %s applied to fewer than (mode fe eager lv)' % n)
            if not (args[3][0] == 'v' and args[3][1] == o['lvid']):
                raise ValueError('block member %s called at a fuel that is not the caller\'s: %s' % (n, str(args[3])[:60]))
            for a, vid in zip(args[:2], o['fixed']):
                if not (a[0] == 'v' and a[1] == vid):
                    raise ValueError('block member %s called with another mode/fe' % n)
            self.refs[self.cur].add(n)
            ta = [self.t(a, cx) for a in args]
            if n in o['entries']:
                r = ('sel', ('app', o['KK'], [ta[2]]), o['entries'][n])
                return ('app', r, ta[4:]) if ta[4:] else r
            return ('app', ('const', self.hol[n] + '_open'), [o['KK']] + ta)
        return None

    def consttype(self, d, skip=0):
        """HOL type of the constant of a definition, from the Lean signature"""
        t = d['type']; out = []
        for i, p in enumerate(d['params']):
            if t[0] != 'pi':
                break
            if i >= skip and (p['kind'] == 'val' or p['kind'] == 'inst:' + G2.CLASS):
                out.append(self.ty2(t[3]))
            t = t[4]
        out.append(self.ty2(t))
        return ' -> '.join(('(%s)' % x[0] if x[1] >= 3 else x[0]) for x in out[:-1]) + (' -> ' if len(out) > 1 else '') + out[-1][0]

# ---------- layout of bind chains: one `<-` per line, no drift to the right
_lay = G2.lay
def lay3(n, ind, p=0):
    if n[0] == 'app' and n[1][0] == 'const' and n[1][1] in BIND and len(n[2]) == 2 and n[2][1][0] == 'binder' and n[2][1][1] == '\\':
        f = flat(n, p)
        if len(f) + ind <= G2.WIDTH:
            return [f]
        need = p > 2000
        i2 = ind + (1 if need else 0)
        m = lay3(n[2][0], i2 + 2, 2001)
        lam = n[2][1]
        vs = ' '.join(G2.bvar(v, ty, False) for v, ty in lam[2])
        m[0] = n[1][1] + ' ' + m[0]
        m[-1] += ' (\\%s.' % vs
        body = lay3(lam[3], i2, 0)
        body[0] = ' ' * i2 + body[0]
        body[-1] += ')'
        return G2.paren_fix(m + body, need)
    return _lay(n, ind, p)
G2.lay = lay3
lay = lay3

def amap(n, f):
    """rebuild an AST bottom-up through f"""
    if isinstance(n, tuple):
        return f(tuple(amap(x, f) for x in n))
    if isinstance(n, list):
        return [amap(x, f) for x in n]
    return n

def avars(n, acc):
    if isinstance(n, tuple):
        if n and n[0] == 'var' and len(n) == 2 and isinstance(n[1], str):
            acc.append(n[1])
        for x in n:
            avars(x, acc)
    elif isinstance(n, list):
        for x in n:
            avars(x, acc)
    return acc

def clauses_text(clauses, single_ok=True):
    multi = len(clauses) > 1
    body = []
    for i, c in enumerate(clauses):
        if multi or not single_ok:
            ls = lay(c, 2, 401)
        else:
            l = lay(c[2], 2, 451); r = lay(c[3], 4, 0)
            ls = [l[0] + ' ' + c[1] + ' ' + r[0]] if len(l) == 1 and len(r) == 1 and len(l[0]) + len(r[0]) + 6 <= G2.WIDTH \
                else l[:-1] + [l[-1] + ' ' + c[1]] + ['    ' + r[0]] + r[1:]
        ls[0] = '  ' + ls[0]
        if i < len(clauses) - 1:
            ls[-1] += ' /\\'
        body += ls
    return '\n'.join(body)

def sccs(nodes, edges):
    idx, low, st, on, comps = {}, {}, [], set(), []
    def sc(v):
        idx[v] = low[v] = len(idx); st.append(v); on.add(v)
        for w in edges[v]:
            if w not in idx:
                sc(w); low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            c = []
            while True:
                w = st.pop(); on.discard(w); c.append(w)
                if w == v:
                    break
            comps.append(c)
    for v in nodes:
        if v not in idx:
            sc(v)
    return comps

def consts_of(j, acc):
    if isinstance(j, list):
        if j and j[0] == 'c' and isinstance(j[1], str):
            acc.add(j[1])
        for x in j:
            consts_of(x, acc)
    return acc

def main(outdir):
    G = Gen3()
    D = G.decls
    recs = [d for d in D.values() if d['kind'] == 'inductive' and d['cls'] == 'record']
    cnt = collections.Counter(f for d in recs for f in d['fields'])
    amb = [G.hol[d['name']] for d in recs if any(cnt[f] > 1 for f in d['fields'])]
    G2.ANNOT_RE = re.compile('|'.join(['word', 'int'] + [r'\b%s\b' % a for a in amb]))
    G.amb = set(amb)
    # dependency order
    edges = {}
    for n, d in D.items():
        a = set()
        if d['kind'] == 'def':
            consts_of(d['eqn'], a)
        elif d['kind'] == 'inductive':
            for c in d['ctors']:
                consts_of(c['type'], a)
        consts_of(d['type'], a)
        e = set()
        for x in a:
            if x in G.ctors:
                x = G.ctors[x][0]['name']
            elif x in G.projs:
                x = G.projs[x][0]['name']
            if x in D and x != n:
                e.add(x)
        edges[n] = sorted(e)
    comps = sccs(list(D), edges)
    comp_of = {n: tuple(sorted(c)) for c in comps for n in c}
    order = [n for c in comps for n in sorted(c)]
    frozen = set(G.t2)
    # erasures
    for n in order:
        d = D[n]
        if n in frozen:
            continue
        if d['kind'] == 'def':
            h = head(G.restype(d))
            if h in ('Decidable', 'DecidableEq'):
                G.erased[n] = 'decision procedure for equality (type `Decidable (a = b)`): HOL `=`'
            elif h in ('BEq', 'Hashable', 'ToString'):
                G.erased[n] = 'instance `%s`: its function is written at each use' % h
            elif G.restype(d) == ['sort', 'Type']:
                G.erased[n] = 'type abbreviation: unfolded at each use'
            elif n.endswith('.default') and n[:-8] in D:
                G.erased[n] = 'auxiliary constant of the derived `Inhabited` instance, inlined'
                manual.INLINE.add(n)
    thy_of = {}
    for n in order:
        if n in frozen:
            thy_of[n] = G.t2[n][1]
            continue
        src = n if n in G.src else n.rsplit('.', 1)[0]
        G.src.setdefault(n, G.src[src])
        thy_of[n] = 'CLT3_' + theory(G.src[n]['file'])[3:]
    block = max(comps, key=len)
    blockset = set(block)
    entries = collections.OrderedDict((e, f) for e, f in manual3.ENTRIES)
    assert all(e in blockset for e in entries)
    items = collections.defaultdict(list)
    explicit, pairing, fails, done = [], [], [], set()
    ptr = lambda names: '(* Lean: %s *)' % ' ; '.join('%s  %s:%d-%d' % (x, G.src[x]['file'], G.src[x]['line_start'], G.src[x]['line_end']) for x in names)

    def emit_block():
        """the checker's mutual block: stratified definition by recursion on the fuel, Lean's equations derived (STATEMENT_MAP_T3.md, section 2)"""
        thy = thy_of[block[0]]
        txt = []
        members = sorted(blockset, key=lambda n: G.src[n]['line_start'])
        nonent = [m for m in members if m not in entries]
        G.cur = block[0]
        # 1. the record of entry points
        fields = []
        for e, f in entries.items():
            fields.append('%s : %s' % (f, G.consttype(D[e], skip=4)))
        txt.append('(* The five entry points of the mutual block at one fuel level (scaffolding of the stratified definition) *)\n'
                   'Datatype:\n  CL_Cached_Knot = <|\n    %s\n  |>\nEnd\n' % ' ;\n    '.join(fields))
        # 2. open definitions, in dependency order of the block without its entry points
        e2 = {m: [x for x in edges[m] if x in blockset and x not in entries] for m in nonent}
        KK = ('var', 'KK')
        for comp in sccs(nonent, e2):
            comp = sorted(comp, key=lambda n: G.src[n]['line_start'])
            cls = []
            for m in comp:
                d = D[m]; G.cur = m
                bs = G.eqn(d)[0]
                names = [sanitize(b[1]) for b in bs[:4]]
                assert names[:3] == ['mode', 'fe', 'eager'] and names[3] == 'lv', (m, names)
                G.open = {'members': blockset, 'entries': entries, 'KK': KK, 'lvid': bs[3][0], 'fixed': [bs[0][0], bs[1][0]]}
                cx0 = Cx(used={'KK'})
                cls += G.definition(d, const=('const', G.hol[m] + '_open'), lead=[('pvar', KK, 'bool -> CL_Cached_Knot', True)], cx0=cx0,
                                    noclause=True)
                G.open = None
            term = manual3.TERMINATION.get(comp[0])
            txt.append('%s\nDefinition %s_open_def:\n%s\n%sEnd\n' % (ptr(comp), G.hol[comp[0]], clauses_text(cls),
                                                                    ('Termination\n%s\n' % term) if term else ''))
        # 3. the knot, by primitive recursion on the fuel
        rows0, rows1 = [], []
        for e, f in entries.items():
            d = D[e]; G.cur = e
            bs, _, rhs = G.eqn(d)
            assert rhs[0] == 'a' and rhs[1][1] in G.matchers, e
            discrs, rows, extra, _ = G.match_rows(rhs[1][1], rhs[2:])
            assert len(rows) == 2 and not extra and discrs[0] == ['v', bs[3][0], bs[3][1]], e
            cx, _ = G.params_cx(bs[:3])
            for k, (binders, pats, r) in enumerate(rows):
                c2 = cx; vs = []
                lvid = None
                if k == 1:
                    assert head(pats[0]) == 'Nat.succ' and pats[0][2][0] == 'v', pats[0]
                    lvid = pats[0][2][1]
                    c2, _ = c2.bind(lvid, 'lv')
                for pat in pats[1:]:
                    assert pat[0] == 'v', pat
                    c2, v = c2.bind(pat[1], pat[2])
                    vs.append((v, None))
                if k == 1:
                    G.open = {'members': blockset, 'entries': entries, 'lvid': lvid, 'fixed': [bs[0][0], bs[1][0]],
                              'KK': ('app', ('const', 'CL_Cached_knot'), [c2.names[bs[0][0]], c2.names[bs[1][0]], c2.names[lvid]])}
                body = G.t(r, c2)
                G.open = None
                (rows0 if k == 0 else rows1).append((f, ('binder', '\\', vs, body)))
        mk = lambda lvpat, rs: ('infix', '=', ('app', ('const', 'CL_Cached_knot'), [('var', 'mode'), ('var', 'fe'), lvpat]),
                                ('binder', '\\', [(('var', 'eager'), None)], ('rec', rs)))
        knot = [mk(('num', '0'), rows0), mk(('app', ('const', 'SUC'), [('var', 'lv')]), rows1)]
        txt.append('(* The entry points at every fuel level: at `SUC lv` they run the bodies over the entry points at `lv` *)\n'
                   'Definition CL_Cached_knot_def:\n%s\nEnd\n' % clauses_text(knot))
        # 4. the Lean-named constants
        finals = []
        for m in members:
            hn = G.hol[m]
            if m in entries:
                rhs = '(CL_Cached_knot mode fe lv eager).%s' % entries[m]
            else:
                rhs = '%s_open (CL_Cached_knot mode fe lv) mode fe eager lv' % hn
            txt.append('Definition %s_viaKnot:\n  (%s : %s) mode fe eager lv =\n    %s\nEnd\n' % (hn, hn, G.consttype(D[m]), rhs))
            finals.append(hn + '_viaKnot')
        txt.append('val CL_Cached_block_finals = [%s];\n' % ', '.join(finals))
        # 5. Lean's unfolding equations, derived
        uniq_cls, dump = [], []
        xname = {G.hol[m]: 'X_' + G.hol[m][len('CL_Cached_'):] for m in members}
        for m in members:
            d = D[m]; G.cur = m; hn = G.hol[m]
            # one equation with `case` (Lean's `f.eq_def`): overlapping clauses would not be a true theorem
            cls = G.definition(d, noclause=True)
            if m in entries:
                lvname = cls[0][2][2][3][1][1]
                tac = 'Cases_on ‘%s’ >> REWRITE_TAC (CL_Cached_knot_def :: CL_Cached_block_finals) >> simp []' % lvname
            else:
                opn = G.hol[[c for c in sccs(nonent, e2) if m in c][0] and sorted([c for c in sccs(nonent, e2) if m in c][0], key=lambda n: G.src[n]['line_start'])[0]] + '_open_def'
                tac = manual3.EQ_TACTIC.get(m, 'rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>\n'
                      '  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [%s])) >> REWRITE_TAC []' % opn)
            txt.append('%s\nTheorem %s_def:\n%s\nProof\n  %s\nQED\n' % (ptr([m]), hn, clauses_text(cls, single_ok=False), tac))
            src = G.src[m]
            lean = '\n'.join(open(os.path.join('/root/lean/con-leche', src['file'])).read().split('\n')[src['line_start'] - 1:src['line_end']])
            dump.append('## %s  (%s:%d-%d)\n\nLean:\n```lean\n%s\n```\nHOL4 (theorem `%s_def`, derived):\n```\n%s\n```\n' % (
                m, src['file'], src['line_start'], src['line_end'], lean, hn, clauses_text(cls, single_ok=False)))
            wild = [0]
            def ren(t):
                if t[0] == 'const' and t[1] in xname:
                    return ('var', xname[t[1]])
                if t[0] == 'var' and len(t) == 2 and t[1] == '_':
                    wild[0] += 1
                    return ('var', 'w%d' % wild[0])
                return t
            for c in cls:
                c2 = amap(c, ren)
                vs = sorted(set(v for v in avars(c2, []) if not v.startswith('X_')))
                uniq_cls.append(('binder', '!', [(('var', v), None) for v in vs], c2) if vs else c2)
            explicit.append((thy, hn + '_def', 'def', '\n'.join(flat(c, 0, True) for c in cls)))
            pairing.append((m, thy, hn, 'derived equation (mutual block, stratified definition)')); done.add(m)
            G.refs[block[0]] |= G.refs[m]
        items[thy].append((members, '\n'.join(txt)))
        open(os.path.join(ROOT, 'docs/check_t3/BLOCK_EQUATIONS.md'), 'w').write(
            '# The %d members of the checker\'s mutual block: Lean source and the derived HOL4 equation\n\n' % len(members) + '\n'.join(dump))
        hyp = uniq_cls[-1]
        for c in reversed(uniq_cls[:-1]):
            hyp = ('infix', '/\\', c, hyp)
        eqs = [('infix', '=', ('var', xname[G.hol[m]]), ('const', G.hol[m])) for m in members]
        concl = eqs[-1]
        for c in reversed(eqs[:-1]):
            concl = ('infix', '/\\', c, concl)
        xs = [(('var', xname[G.hol[m]]), G.consttype(D[m])) for m in members]
        # every X is annotated with the type of the constant it stands for
        body = '\n'.join(lay(('infix', '==>', hyp, concl), 2, 0))
        hdr = '!' + '\n '.join('(%s : %s)' % (v[1], ty) for v, ty in xs) + '.\n  '
        G.unique = ('# SECONDARY (not a Lean theorem): uniqueness of the solution of the %d recursion equations of the checker\'s mutual block\n'
                    '# (Cached/CoreC.lean:444-2027).  trusted_t3 defines the block by recursion on the fuel and derives these equations\n'
                    '# (theorems CL_Cached_*I_def); this statement says that the equations determine the functions.  To be proved in HOL.\n'
                    '== CL_Cached_block_unique\n' % len(members)) + hdr + body + '\n'

        open(os.path.join(ROOT, 'docs/check_t3/block_members.txt'), 'w').write('\n'.join(members) + '\n')

    os.makedirs(os.path.join(ROOT, 'docs/check_t3'), exist_ok=True)
    for n in order:
        if n in done:
            continue
        d = D[n]
        if n in frozen:
            pairing.append((n, thy_of[n], G.t2[n][2], 'T2 (frozen): ' + G.t2[n][3])); done.add(n); continue
        thy = thy_of[n]; G.cur = n
        try:
            if n in G.erased:
                pairing.append((n, thy, '-', 'erased: ' + G.erased[n])); done.add(n); continue
            if n in blockset:
                emit_block(); continue
            if d['kind'] == 'theorem':
                ast = G.statement(d)
                items['TOP'].append((n, '# Lean: %s  %s:%d-%d\n== %s\n%s\n' % (n, G.src[n]['file'], G.src[n]['line_start'],
                                    G.src[n]['line_end'], G.hol[n], '\n'.join(lay(ast, 0, 0)))))
                pairing.append((n, 'TOP_STATEMENTS', G.hol[n], 'statement')); done.add(n); continue
            if d['kind'] == 'opaque':
                txt = '%s\nval _ = new_constant("%s", “:%s”);\n' % (ptr([n]), G.hol[n], G.consttype(d))
                items[thy].append(([n], txt)); pairing.append((n, thy, G.hol[n], 'uninterpreted constant')); done.add(n); continue
            if d['kind'] == 'def':
                grp = [m for m in comp_of[n] if D[m]['kind'] == 'def']
                grp = sorted(grp, key=lambda m: G.src[m]['line_start'])
                clauses = []
                for m in grp:
                    G.cur = m
                    # constants whose type HOL would infer too general carry Lean's type (list: harness/t3/annotate.txt,
                    # from the TYPES check, which must then report 0 mismatches)
                    cst = ('annot', ('const', G.cname(m)), G.consttype(D[m])) if G.hol[m] in ANNOTATE else None
                    clauses += G.definition(D[m], const=cst)
                    G.refs[n] |= G.refs[m]
                hn = G.hol[n]
                term = manual3.TERMINATION.get(n)
                pre = manual3.BEFORE.get(n, '')
                kind = 'Definition'
                if d.get('erased'):
                    kind = 'Definition of the Lean-proved equation %s.eq_erased' % n
                txt = '%s%s\nDefinition %s_def:\n%s\n%sEnd\n' % (pre, ptr(grp), hn, clauses_text(clauses), ('Termination\n%s\n' % term) if term else '')
                items[thy].append((grp, txt))
                explicit.append((thy, hn + '_def', 'def', '\n'.join(flat(c, 0, True) for c in clauses)))
                for m in grp:
                    pairing.append((m, thy, G.hol[m], kind + (' (mutual)' if len(grp) > 1 else ''))); done.add(m)
                continue
            cls = d['cls']; hn = G.hol[n]
            if cls == 'record':
                tv = [sanitize(p['name']) for p in d['params'][:d['numParams']] if p['kind'] == 'type' and sanitize(p['name']) != 'm']
                fs = ['%s : %s' % (sanitize_field(f[1]), G.ty(f[2])) for f in G.fields(d) if not f[3]]
                dropped = [f[1] for f in G.fields(d) if f[3]]
                txt = '%s\nDatatype:\n  %s = <|\n    %s\n  |>\nEnd\n' % (ptr([n]), hn, ' ;\n    '.join(fs))
                items[thy].append(([n], txt))
                pairing.append((n, thy, 'type ' + hn, 'Datatype' + (' (proof fields dropped: %s)' % ', '.join(dropped) if dropped else ''))); done.add(n)
                continue
            if cls == 'datatype':
                cs = []
                for c in d['ctors']:
                    t = c['type']; tys = []
                    for _ in range(d['numParams']):
                        t = t[4]
                    while t[0] == 'pi':
                        tys.append(G.ty(t[3])); t = t[4]
                    cs.append(' '.join([G.cname(c['name'])] + [x if re.fullmatch(r"[\w']+", x) else '(%s)' % x for x in tys]))
                txt = '%s\nDatatype:\n  %s =\n    %s\nEnd\n' % (ptr([n]), hn, '\n  | '.join(cs))
                items[thy].append(([n], txt)); pairing.append((n, thy, 'type ' + hn, 'Datatype')); done.add(n)
                continue
            raise ValueError('inductive of class %s' % cls)
        except Exception as e:
            fails.append((n, '%s: %s' % (type(e).__name__, e)))
            done.add(n)
    # write theories
    os.makedirs(outdir, exist_ok=True)
    thys = [t for t in items if t != 'TOP']
    anc = {}
    for thy in thys:
        a = set()
        for names, _ in items[thy]:
            for n in names:
                for r in G.refs[n]:
                    if r in thy_of and thy_of[r] != thy:
                        a.add(thy_of[r])
        anc[thy] = a
    for thy in thys:
        base = 'list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude'
        s = 'Theory %s\nAncestors %s%s\nLibs intLib wordsLib\n\nval _ = (intLib.deprecate_int (); numLib.prefer_num ());\n\n' % (
            thy, base, ''.join(' ' + x for x in sorted(anc[thy])))
        s += '\n'.join(t for _, t in items[thy])
        fn = os.path.join(outdir, thy + 'Script.sml')
        if not os.path.exists(fn) or open(fn).read() != s:      # keep timestamps of unchanged theories (Holmake)
            open(fn, 'w').write(s)
    open(os.path.join(outdir, 'TOP_STATEMENTS.txt'), 'w').write(manual3.TOP_HEADER + '\n'.join(t for _, t in items['TOP']) + '\n' + getattr(G, 'unique', ''))
    chk = os.path.join(ROOT, 'docs/check_t3')
    with open(os.path.join(chk, 'explicit_terms.txt'), 'w') as f:
        for thy, th, kind, s in explicit:
            f.write('== %s %s %s\n%s\n' % (thy, th, kind, s))
    with open(os.path.join(chk, 'pairing.tsv'), 'w') as f:
        for row in pairing:
            f.write('\t'.join(row) + '\n')
    with open(os.path.join(chk, 'theories.txt'), 'w') as f:
        out, seen = [], set()
        def visit(t):
            if t in seen or t not in anc:
                return
            seen.add(t)
            for a in sorted(anc[t]):
                visit(a)
            out.append(t)
        for t in thys:
            visit(t)
        f.write('\n'.join(out) + '\n')
    open(os.path.join(chk, 'varnames.txt'), 'w').write('\n'.join(sorted(G2.VARNAMES)) + '\n')
    with open(os.path.join(chk, 'LAWFUL_BEQ.txt'), 'w') as f:
        for b in G.beq:
            f.write('%s\t%s\tLawfulBEq %s\n' % (b['beq'], b['inst'], 'proved by instance resolution in Lean' if b['lawful'] else 'NOT FOUND'))
    # the name list goes to ERASED_NAMES.txt: ERASED_EQUATIONS.txt is the output of Erasure.lean (the 21 theorems as Lean prints them,
    # with their axioms, harness/regen_check.sh)
    with open(os.path.join(chk, 'ERASED_NAMES.txt'), 'w') as f:
        for n, d in D.items():
            if d.get('erased'):
                f.write('%s\t%s.eq_erased\n' % (n, n))
    print('declarations: %d   frozen T2: %d   paired: %d   failures: %d   theories: %d' % (
        len(order), len([n for n in order if n in frozen]), len(pairing), len(fails), len(thys)))
    c = collections.Counter(re.sub(r"'[^']*'|\S*ConLeche\S*|\d+", '_', e)[:90] for _, e in fails)
    for k, v in c.most_common(40):
        print(v, k)
    json.dump(fails, open('/tmp/gen3_fails.json', 'w'), indent=0)

if __name__ == '__main__':
    main(sys.argv[1])
