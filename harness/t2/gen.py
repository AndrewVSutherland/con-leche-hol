#!/usr/bin/env python3
"""Generate the trusted HOL4 theories of T2 from Lean's elaborated terms.
usage: gen.py OUTDIR      (reads harness/t2/export.jsonl, /root/graph/T2.jsonl, docs/names_T2.tsv)
Writes OUTDIR/CLT_*Script.sml, OUTDIR/TOP_STATEMENTS.txt, docs/check_t2/{explicit_terms.txt,pairing.tsv,expected_types.tsv is NOT
written here: see check_types_t2.py}.  Hand-written inputs: CLT_PreludeScript.sml, harness/t2/manual.py (termination, layout)."""
import sys, os, json, re, collections
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
from coremap import CORE, TYPES, head
from holname import SUB, theory
import manual

WIDTH = 108
LETPREC = 1      # context precedence of a let-bound value (T3 sets 451: `let x = a = b in` needs parentheses)
DOLIFT = 'ok'    # name of an anonymous `← e` result (T2: used for Bool conditions only)
RECPREC = 0       # context precedence of a record field value (T3 sets 1999: `f := a /\ b` needs parentheses in HOL4)
VARNAMES = set()
WILD = [0]
ANNOT_RE = re.compile(r'word|int')   # binder types that are always written (extended in main: records sharing a field name)
CLASS = 'ConLeche.SetTheory'
PREC = {'IN': (425, 'N'), 'INSERT': (490, 'R'), '<<=': (450, 'N'), '<=>': (100, 'N'), '==>': (200, 'R'), '\\/': (300, 'R'), '/\\': (400, 'R'), '=': (450, 'N'), '<>': (450, 'N'),
        '<': (450, 'N'), '<=': (450, 'N'), '>': (450, 'N'), '>=': (450, 'N'), '++': (480, 'L'), '::': (490, 'R'),
        '+': (500, 'L'), '-': (500, 'L'), '*': (600, 'L'), 'DIV': (600, 'L'), 'MOD': (600, 'L'), '|+': (600, 'L'),
        '**': (700, 'R')}

def sanitize(n):
    n = n.split('._@')[0].replace('✝', '')
    if n.startswith('__do_lift'):
        n = DOLIFT
    n = ''.join(SUB.get(c, c) for c in n)
    n = re.sub(r"[^A-Za-z0-9_']", '_', n)
    if not n or not (n[0].isalpha()) or n == '_':
        n = 'x' + n.strip('_')
    while n in manual.BADVARS:
        n = n + n[-1]
    return n

def fvs(j, acc=None):
    if acc is None:
        acc = set()
    if isinstance(j, list) and j:
        if j[0] == 'v':
            acc.add(j[1])
        else:
            for x in j:
                fvs(x, acc)
    return acc

def subst(j, m):
    if isinstance(j, list) and j:
        if j[0] == 'v':
            return m.get(j[1], j)
        return [subst(x, m) for x in j]
    return j

class Cx:
    def __init__(self, names=None, used=None, pattern=False):
        self.names = names or {}; self.used = used or set(); self.pattern = pattern
    def bind(self, vid, name, ast=None):
        c = Cx(dict(self.names), set(self.used), self.pattern)
        if ast is None:
            base, k, nm = sanitize(name), 0, None
            nm = base
            while nm in c.used:
                k += 1; nm = '%s%d' % (base, k)
            ast = ('var', nm); c.used.add(nm); VARNAMES.add(nm)
        c.names[vid] = ast
        return c, ast
    def pat(self):
        return Cx(self.names, self.used, True)

class Gen:
    def __init__(self):
        rows = [json.loads(l) for l in open(os.path.join(HERE, 'export.jsonl'))]
        self.decls = collections.OrderedDict((r['name'], r) for r in rows if 'name' in r)
        self.matchers = {r['matcher']: r for r in rows if 'matcher' in r}
        self.beq = [r for r in rows if 'beq' in r]
        self.hol = {l.split('\t')[0]: l.split('\t')[1] for l in open(os.path.join(ROOT, 'docs/names_T2.tsv'))}
        self.src = {}
        for l in open('/root/graph/T2.jsonl'):
            d = json.loads(l); self.src[d['name']] = d
        self.ctors, self.projs = {}, {}
        for d in self.decls.values():
            if d['kind'] == 'inductive':
                d['cls'] = self.classify(d)
                for i, c in enumerate(d['ctors']):
                    self.ctors[c['name']] = (d, i)
                for f, p in zip(d['fields'], d['projs']):
                    self.projs[p] = (d, f)
        self.refs = collections.defaultdict(set)   # decl -> project decls referenced
        self.guards = []
        self.cur = None

    # ---------- classification
    def classify(self, d):
        if d['isClass']:
            return 'class'
        if d['isStructure']:
            if d['isProp']:
                return 'propstruct'
            return 'model' if any(k for (_, _, _, k) in self.fields(d)) else 'record'
        return 'relation' if d['isProp'] else 'datatype'

    def fields(self, d):
        """[(varid, fieldname, type sexpr, isProp)] of a structure, from its constructor type"""
        t = d['ctors'][0]['type']
        for _ in range(d['numParams']):
            t = t[4]
        out = []
        for f in d['fields']:
            assert t[0] == 'pi'
            out.append((t[1], f, t[3], t[6])); t = t[4]
        return out

    def cname(self, n):
        if n in self.ctors:
            d, i = self.ctors[n]
            self.refs[self.cur].add(d['name'])
            return self.hol[d['name']] + '_' + sanitize_field(n.split('.')[-1])
        self.refs[self.cur].add(n)
        return self.hol[n]

    # ---------- types
    def ty(self, j):
        return self.ty2(j)[0]

    def ty2(self, j):
        """-> (HOL type, level): 0 atom, 1 postfix application, 2 product / finite map, 3 function"""
        par = lambda r, lim: '(%s)' % r[0] if r[1] >= lim else r[0]
        k = j[0]
        if k == 'sort':
            return ('bool', 0)
        if k == 'v':
            return ("'" + sanitize(j[2]), 0)
        if k == 'pi':
            if j[7]:
                raise ValueError('dependent type')
            return ('%s -> %s' % (par(self.ty2(j[3]), 3), self.ty2(j[4])[0]), 3)
        h = head(j); args = j[2:] if k == 'a' else []
        if h == 'optParam':
            return self.ty2(args[0])
        if h in TYPES:
            return (TYPES[h], 0)
        if h in ('List', 'Array'):
            return (par(self.ty2(args[0]), 2) + ' list', 1)
        if h == 'Option':
            return (par(self.ty2(args[0]), 2) + ' option', 1)
        if h == 'Prod':
            return ('%s # %s' % (par(self.ty2(args[0]), 2), par(self.ty2(args[1]), 2)), 2)
        if h == 'Std.HashMap':
            return ('%s |-> %s' % (par(self.ty2(args[0]), 2), par(self.ty2(args[1]), 2)), 2)
        if h in self.decls and self.decls[h]['kind'] == 'inductive':
            d = self.decls[h]; self.refs[self.cur].add(h)
            if d['cls'] == 'class':
                return ("%s %s_ops" % (par(self.ty2(args[0]), 2), self.hol[h]), 1)
            if d['cls'] == 'model':
                data = [f for f in self.fields(d) if not f[3]]
                assert len(data) == 1
                return self.ty2(data[0][2])
            if d['cls'] in ('record', 'datatype'):
                assert d['numParams'] == 0
                return (self.hol[h], 0)
        raise ValueError('type %s' % json.dumps(j)[:200])

    def tyo(self, j):
        try:
            return self.ty(j)
        except (ValueError, AssertionError, KeyError, IndexError):
            return None

    def structkind(self, tyj):
        h = head(tyj)
        if h in self.decls and self.decls[h]['kind'] == 'inductive' and self.decls[h]['cls'] in ('class', 'model'):
            return self.decls[h]
        return None

    # ---------- terms
    def strip_lam(self, j):
        assert j[0] == 'lam', j[:2]
        return j[4]

    def t(self, j, cx):
        k = j[0]
        if k == 'v':
            if j[1] not in cx.names:
                raise ValueError('unbound or erased variable %s' % j[2])
            return cx.names[j[1]]
        if k == 'nat':
            return ('num', j[1])
        if k == 'str':
            if cx.pattern:           # a string literal in a pattern: a variable, compared on the right (see `guarded`)
                nm = 'str%d' % (len(self.guards) + 1)
                while nm in cx.used:
                    nm += "'"
                cx.used.add(nm)
                self.guards.append(('infix', '=', ('var', nm), self.strlit(j[1])))
                return ('var', nm)
            return self.strlit(j[1])
        if k == 'c':
            return self.app(j, [], cx)
        if k == 'a':
            f, args = j[1], j[2:]
            if f[0] == 'lam':
                return self.t(self.beta(f, args), cx)
            if f[0] == 'c':
                return self.app(f, args, cx)
            return ('app', self.t(f, cx), [self.t(a, cx) for a in args])
        if k == 'lam':
            return self.binder('\\', j, cx)
        if k == 'pi':
            return self.pi(j, cx)
        if k == 'let':
            c2, v = cx.bind(j[1], j[2])
            return ('let', v, self.t(j[4], cx), self.t(j[5], c2))
        if k == 'proj':
            d = self.decls[j[1]]
            return self.project(d, d['fields'][j[2]], j[3], [], cx)
        raise ValueError('term %s' % json.dumps(j)[:200])

    def beta(self, f, args):
        while f[0] == 'lam' and args:
            f = subst(f[4], {f[1]: args[0]}); args = args[1:]
        return ['a', f] + list(args) if args else f

    def strlit(self, s):
        if all(32 <= ord(c) < 127 and c not in '"\\`^' for c in s):
            return ('app', ('const', 'CL_Str'), [('raw', '"%s"' % s)])
        return ('list', [('app', ('const', 'CL_Char_ofNat'), [('num', str(ord(c)))]) for c in s])

    def binder(self, sym, lam, cx):
        if lam[0] != 'lam':          # eta-expand
            vid = 'eta%d' % len(cx.used)
            lam = ['lam', vid, 'x', ['c', '?'], ['a', lam, ['v', vid, 'x']], 'd', False]
        vid, name, tyj, body = lam[1], lam[2], lam[3], lam[4]
        # fun x => match x with | (a, b) => rhs   ==>   \(a,b). rhs
        if sym == '\\' and body[0] == 'a' and body[1][0] == 'c' and body[1][1] in self.matchers:
            rows = self.match_rows(body[1][1], body[2:])
            if rows and len(rows[0]) == 4 and len(rows[1]) == 1 and rows[0][0] == [['v', vid, name]] and not rows[0][3] \
                    and vid not in fvs(rows[1][0][2]) and head(rows[1][0][1][0]) == 'Prod.mk':
                pats, binders, rhs = rows[1][0][1], rows[1][0][0], rows[1][0][2]
                c2 = cx
                used = fvs(rhs)
                for (bid, bname, _) in binders:
                    c2, _ = c2.bind(bid, bname) if bid in used else c2.bind(bid, bname, ('var', '_'))
                return ('binder', '\\', [(self.t(pats[0], c2.pat()), None)], self.t(rhs, c2))
        if lam[6] and sym == '\\':
            raise ValueError('lambda over a proof')
        sk = self.structkind(tyj)
        c2, v = cx.bind(vid, 'L' if (sk and sk['cls'] == 'class') else name)
        b = self.t(body, c2)
        if sk:
            hyp = self.structpred(tyj, v, c2)
            b = ('infix', '==>' if sym == '!' else '/\\', hyp, b)
        return self.mkbinder(sym, v, self.tyo(tyj), b)

    def mkbinder(self, sym, v, ty, b):
        if b[0] == 'binder' and b[1] == sym and sym != '@':
            return ('binder', sym, [(v, ty)] + b[2], b[3])
        return ('binder', sym, [(v, ty)], b)

    def structpred(self, tyj, v, cx):
        d = self.decls[head(tyj)]
        args = [self.t(a, cx) for a, p in zip(tyj[2:], d['params']) if self.keep(p, a)]
        return ('app', ('const', self.cname(d['name'])), args + [v])

    def keep(self, p, a=None):
        k = p['kind']
        if k == 'type' or k == 'proof':
            return False
        if k.startswith('inst:'):
            if k != 'inst:' + CLASS:
                raise ValueError('instance argument of class %s' % k)
            return True
        return True

    def pi(self, j, cx):
        vid, name, tyj, body, isP, dep = j[1], j[2], j[3], j[4], j[6], j[7]
        if tyj == ['sort', 'Type'] or (tyj[0] == 'pi' and not isP and self.restype_sort(tyj)):
            assert True
            c2, _ = cx.bind(vid, name)
            return self.t(body, c2)
        if isP:
            if dep and vid in fvs(body):
                raise ValueError('dependent hypothesis %s' % name)
            return ('infix', '==>', self.t(tyj, cx), self.t(body, cx))
        return self.binder('!', ['lam', vid, name, tyj, body, j[5], False], cx)

    def restype_sort(self, t):
        while t[0] == 'pi':
            t = t[4]
        return t == ['sort', 'Type']

    def app_hook(self, n, args, cx):
        return None

    def app(self, f, args, cx):
        n = f[1]
        r = self.app_hook(n, args, cx)
        if r is not None:
            return r
        if n in self.matchers:
            return self.match_app(n, args, cx)
        if n in CORE:
            ar, h = CORE[n]
            if cx.pattern and n == 'HAdd.hAdd' and len(args) == 6 and head(args[5]) == 'OfNat.ofNat':
                r = self.t(args[4], cx)
                for _ in range(int(args[5][3][1])):
                    r = ('app', ('const', 'SUC'), [r])
                return r
            if len(args) < ar:
                ids = ['eta%d_%d' % (len(cx.used), i) for i in range(ar - len(args))]
                j = ['a', f] + list(args) + [['v', i, 'x'] for i in ids]
                for i in reversed(ids):
                    j = ['lam', i, 'x', ['c', '?'], j, 'd', False]
                return self.t(j, cx)
            r = h(self, args[:ar], cx)
            return ('app', r, [self.t(a, cx) for a in args[ar:]]) if len(args) > ar else r
        if n in self.ctors:
            d, i = self.ctors[n]
            rest = args[d['numParams']:]
            self.refs[self.cur].add(d['name'])
            if d['cls'] == 'record':
                fs = self.fields(d)
                if len(rest) == len(fs) and not cx.pattern:
                    return ('rec', [(sanitize_field(f[1]), self.t(a, cx)) for f, a in zip(fs, rest)])
                return ('app', ('const', self.cname(d['name'])), [self.t(a, cx) for a in rest])
            if d['cls'] != 'datatype':
                raise ValueError('constructor of %s %s' % (d['cls'], n))
            c = ('const', self.cname(n))
            return ('app', c, [self.t(a, cx) for a in rest]) if rest else c
        if n in self.projs:
            d, fld = self.projs[n]
            np = d['numParams']
            if len(args) <= np:
                raise ValueError('unapplied projection %s' % n)
            return self.project(d, fld, args[np], args[np + 1:], cx)
        if n in manual.INLINE:
            d = self.decls[n]
            return self.t(self.eqn(d)[2], cx)
        if n in self.decls:
            d = self.decls[n]
            if d['kind'] == 'theorem' or n in self.erased:
                raise ValueError('reference to erased/proof constant %s' % n)
            ps = d['params']
            if len(args) > len(ps):
                ps = ps + [{'kind': 'val'}] * (len(args) - len(ps))
            out = [self.t(a, cx) for a, p in zip(args, ps) if self.keep(p)]
            c = ('const', self.cname(n))
            return ('app', c, out) if out else c
        raise KeyError('unknown constant %s' % n)

    def project(self, d, fld, selfj, rest, cx):
        isprop = dict((f[1], f[3]) for f in self.fields(d))[fld]
        if isprop:
            raise ValueError('projection to a proof field %s' % fld)
        base = self.t(selfj, cx)
        self.refs[self.cur].add(d['name'])
        r = base if d['cls'] == 'model' else ('sel', base, sanitize_field(fld))
        return ('app', r, [self.t(a, cx) for a in rest]) if rest else r

    def option_bind(self, x, f, cx):
        if f[0] != 'lam':
            return ('case', self.t(x, cx), [(('const', 'NONE'), ('const', 'NONE')),
                                             (('app', ('const', 'SOME'), [('var', 'v')]), ('app', self.t(f, cx), [('var', 'v')]))])
        c2, v = cx.bind(f[1], f[2]) if f[1] in fvs(f[4]) else cx.bind(f[1], f[2], ('var', '_'))
        return ('case', self.t(x, cx), [(('const', 'NONE'), ('const', 'NONE')),
                                         (('app', ('const', 'SOME'), [v]), self.t(f[4], c2))])

    def hash(self, inst, x, cx):
        h = head(inst)
        if h == 'instHashableNat':
            return ('annot', ('app', ('const', 'n2w'), [self.t(x, cx)]), 'word64')
        if h == 'instHashableString':
            return ('app', ('const', 'CL_String_hash'), [self.t(x, cx)])
        d = self.decls[h]
        rhs = self.eqn(d)[2]
        assert head(rhs) == 'Hashable.mk', rhs[:2]
        return self.t(['a', rhs[3], x], cx)

    def default(self, inst, cx):
        h = head(inst)
        if h == 'instInhabitedNat':
            return ('num', '0')
        return ('const', self.cname(h))

    # ---------- matchers
    def match_rows(self, name, args):
        """-> (discrs, [(binders, pats, rhs)], extra args, _)"""
        m = self.matchers[name]
        np, nd, na = m['numParams'], m['numDiscrs'], len(m['altNumParams'])
        if len(args) < np + 1 + nd + na:
            raise ValueError('matcher %s under-applied' % name)
        discrs = args[np + 1: np + 1 + nd]; alts = args[np + 1 + nd: np + 1 + nd + na]; extra = args[np + 1 + nd + na:]
        t = m['type']
        for _ in range(np + 1 + nd):
            t = t[4]
        rows = []
        for alt in alts:
            at = t[3]; t = t[4]
            binders, mp = [], {}
            while at[0] == 'pi':
                if alt[0] == 'lam':
                    vid, vname, body = alt[1], alt[2], alt[4]
                    alt = body
                else:
                    vid, vname = 'm%d_%s' % (len(rows), at[1]), at[2]
                    alt = ['a', alt, ['v', vid, vname]]
                mp[at[1]] = ['v', vid, vname]
                if not at[6]:        # a hypothesis (`match h : e with`, `x@p`) is not bound: a use of it is an error
                    binders.append((vid, vname, at[3]))
                at = at[4]
            assert at[0] == 'a' and at[1][0] == 'v', at
            pats = [subst(p, mp) for p in at[2:]]
            if alt[0] == 'a' and alt[1][0] == 'lam':
                alt = self.beta(alt[1], alt[2:])
            # named pattern  x@p : `namedPattern α x p h`; the alias x is replaced by the pattern on the right
            for i, pt in enumerate(pats):
                pats[i], alias = self.unalias(pt)
                if alias:
                    alt = subst(alt, alias)
            rows.append((binders, pats, alt))
        return (discrs, rows, extra, [])

    def unalias(self, p):
        alias = {}
        def go(q):
            if isinstance(q, list) and q:
                if q[0] == 'a' and q[1] == ['c', 'namedPattern']:
                    inner = go(q[4])
                    alias[q[3][1]] = inner
                    return inner
                return [go(x) for x in q]
            return q
        r = go(p)
        return r, alias

    def row(self, binders, pats, rhs, cx, extra_used=()):
        used = fvs(rhs) | set(extra_used)
        c2 = cx
        for (bid, bname, _) in binders:
            if bid in used:
                c2, _ = c2.bind(bid, bname)
            else:
                c2, _ = c2.bind(bid, bname, ('var', '_'))
        tys = dict((c2.names[b[0]][1], self.tyo(b[2])) for b in binders if c2.names[b[0]][0] == 'var')
        self.guards = []
        ps = [annot_pat(self.t(p, c2.pat()), tys) for p in pats]
        c2.guards = self.guards
        self.guards = []
        return ps, c2

    def guarded(self, i, rows, c2, rhs, cx):
        """row i has string-literal patterns: `if guards then rhs else <the catch-all row that follows>`"""
        gs = getattr(c2, 'guards', [])
        if not gs:
            return rhs
        rest = rows[i + 1:]
        if len(rest) != 1 or any(p[0] != 'v' for p in rest[0][1]) or (fvs(rest[0][2]) & set(b[0] for b in rest[0][0])):
            raise ValueError('string literal pattern: only supported before one final catch-all row')
        g = gs[-1]
        for x in reversed(gs[:-1]):
            g = ('infix', '/\\', x, g)
        return ('if', g, rhs, self.t(rest[0][2], cx))

    def match_app(self, name, args, cx):
        discrs, rows, extra, _ = self.match_rows(name, args)
        out = []
        for i, (binders, pats, rhs) in enumerate(rows):
            ps, c2 = self.row(binders, pats, rhs, cx)
            out.append((ps[0] if len(ps) == 1 else ('tuple', ps), self.guarded(i, rows, c2, self.t(rhs, c2), cx)))
        sc = [self.t(d, cx) for d in discrs]
        scr = sc[0] if len(sc) == 1 else ('tuple', sc)
        if len(out) == 1 and out[0][0][0] in ('tuple', 'var'):
            r = ('let', out[0][0], scr, out[0][1])
        else:
            r = ('case', scr, out)
        return ('app', r, [self.t(a, cx) for a in extra]) if extra else r

    # ---------- declarations
    def eqn(self, d):
        """-> (binders [(vid, name, type, isProp)], lhs args sexpr, rhs sexpr)"""
        t = d['eqn']; bs = []
        while t[0] == 'pi':
            bs.append((t[1], t[2], t[3], t[6])); t = t[4]
        assert head(t) == 'Eq', t[:2]
        lhs, rhs = t[3], t[4]
        return bs, (lhs[2:] if lhs[0] == 'a' else []), rhs

    def params_cx(self, bs, cx=None):
        """bind parameters; -> (cx, [(vid, var ast, hol type)]) for the kept ones"""
        cx = cx or Cx()
        kept = []
        for (vid, name, tyj, isP) in bs:
            if self.restype_sort(tyj):
                cx, _ = cx.bind(vid, name)
                continue
            if isP or self.skip_binder(tyj):
                continue
            sk = self.structkind(tyj)
            cx, v = cx.bind(vid, 'L' if (sk and sk['cls'] == 'class') else name)
            kept.append((vid, v, self.tyo(tyj)))
        return cx, kept

    def skip_binder(self, tyj):
        return False

    def lhsvar(self, v, ty):
        return ('pvar', v, ty, self.cur in manual.FULL_ANNOT)

    def definition(self, d, const=None, lead=(), cx0=None, noclause=False):
        """-> list of clause ASTs ('infix', op, lhs, rhs); `const`/`lead` (leading arguments) override the defined constant"""
        bs, lhsargs, rhs = self.eqn(d)
        cx, kept = self.params_cx(bs, cx0)
        const = const or ('const', self.cname(d['name']))
        rt = d['type']
        while rt[0] == 'pi':
            rt = rt[4]
        op = '<=>' if rt in (['sort', 'Prop'], ['c', 'Bool']) and len(kept) == len([p for p in d['params'] if p['kind'] in ('val', 'inst:' + CLASS)]) else '='
        mk = lambda args, r: ('infix', op, ('app', const, list(lead) + args) if (args or lead) else const, r)
        ids = [k[0] for k in kept]
        if rhs[0] == 'a' and rhs[1][0] == 'c' and rhs[1][1] in self.matchers and d['name'] not in manual.NO_CLAUSES and not noclause:
            discrs, rows, extra, _ = self.match_rows(rhs[1][1], rhs[2:])
            dv = [x[1] for x in discrs if x[0] == 'v']
            if len(dv) == len(discrs) and len(set(dv)) == len(dv) and all(x in ids for x in dv) and not extra:
                others = set(ids) - set(dv)
                out = []
                names = dict((b[0], b[1]) for b in bs)
                cxr = Cx(dict(cx.names), set(cx.used) - set(cx.names[x][1] for x in dv))
                for ri, (binders, pats, r) in enumerate(rows):
                    # a discriminant used on the right: the row's variable takes its name, or the pattern is substituted
                    binders = list(binders)
                    for dvid, pat in zip(dv, pats):
                        if dvid in fvs(r):
                            if pat[0] == 'v':
                                r = subst(r, {dvid: ['v', pat[1], names[dvid]]})
                                binders = [(b[0], names[dvid], b[2]) if b[0] == pat[1] else b for b in binders]
                            else:
                                r = subst(r, {dvid: pat})
                    ps, c2 = self.row(binders, pats, r, cxr)
                    pm = dict(zip(dv, ps))
                    args = [pm[vid] if vid in pm else self.lhsvar(v, ty) for (vid, v, ty) in kept]
                    out.append(mk(args, self.guarded(ri, rows, c2, self.t(r, c2), cx)))
                return out
        return [mk([self.lhsvar(v, ty) for (_, v, ty) in kept], self.t(rhs, cx))]

    def rule(self, d, c):
        """inductive relation constructor -> (label, AST)"""
        t = c['type']; cx = Cx(); np = d['numParams']
        bs = []
        for _ in range(np):
            bs.append((t[1], t[2], t[3], t[6])); t = t[4]
        cx, _ = self.params_cx(bs)
        vars_, prems = [], []
        while t[0] == 'pi':
            vid, name, tyj, body, isP, dep = t[1], t[2], t[3], t[4], t[6], t[7]
            if isP:
                assert vid not in fvs(body), 'dependent premise'
                prems.append(self.t(tyj, cx))
            else:
                assert not prems or True
                cx, v = cx.bind(vid, name)
                vars_.append((v, self.tyo(tyj)))
            t = body
        concl = self.t(t, cx)
        body = concl
        if prems:
            h = prems[-1]
            for p in reversed(prems[:-1]):
                h = ('infix', '/\\', p, h)
            body = ('infix', '==>', h, concl)
        ast = ('binder', '!', vars_, body) if vars_ else body
        return self.hol[d['name']] + '_' + sanitize_field(c['name'].split('.')[-1]), ast

    def struct_pred(self, d):
        """class / model / propstruct -> (datatype fields or None, clause AST)"""
        t = d['ctors'][0]['type']; bs = []
        for _ in range(d['numParams']):
            bs.append((t[1], t[2], t[3], t[6])); t = t[4]
        cx, kept = self.params_cx(bs)
        args = [self.lhsvar(v, ty) for (_, v, ty) in kept]
        conj, rec = [], None
        fs = self.fields(d)
        if d['cls'] == 'class':
            cx, L = cx.bind('L', 'L')
            rec = []
            for (vid, f, tyj, isP) in fs:
                if isP:
                    conj.append(self.t(tyj, cx))
                else:
                    rec.append((sanitize_field(f), self.ty(tyj)))
                    cx.names[vid] = ('sel', L, sanitize_field(f))
            args = [self.lhsvar(L, None)]
        else:
            for (vid, f, tyj, isP) in fs:
                if isP:
                    conj.append(self.t(tyj, cx))
                else:
                    cx, v = cx.bind(vid, f)
                    args.append(self.lhsvar(v, self.tyo(tyj)))
        body = conj[-1]
        for p in reversed(conj[:-1]):
            body = ('infix', '/\\', p, body)
        const = ('const', self.hol[d['name']])
        return rec, ('infix', '<=>', ('app', const, args) if args else const, body)

    def statement(self, d):
        """theorem type -> AST (class/model binders become hypotheses)"""
        return self.t(d['type'], Cx())

def annot_pat(n, tys):
    """pattern variables whose type HOL cannot infer from a project constructor get it written (see ANNOT_RE)"""
    if n[0] == 'var' and tys.get(n[1]) and n[1] != '_':
        return ('pvar', n, tys[n[1]])
    if n[0] == 'app' and not n[1][1].startswith('CL_'):
        return ('app', n[1], [annot_pat(x, tys) for x in n[2]])
    if n[0] in ('tuple', 'list'):
        return (n[0], [annot_pat(x, tys) for x in n[1]])
    if n[0] == 'infix':
        return ('infix', n[1], annot_pat(n[2], tys), annot_pat(n[3], tys))
    return n

def sanitize_field(f):
    f = ''.join(SUB.get(c, c) for c in f)
    return manual.FIELD_RENAME.get(f, f)

# ---------- rendering
def atom(n):
    return n[0] in ('var', 'const', 'num', 'raw', 'list', 'tuple', 'rec', 'annot', 'pvar') or (n[0] == 'sel' and atom(n[1]))

def flat(n, p=0, ex=False):
    k = n[0]
    if k == 'var' and n[1] == '_' and ex:        # explicit rendering: every wildcard is its own variable
        WILD[0] += 1
        return 'wild%d' % WILD[0]
    if k in ('var', 'const', 'num', 'raw'):
        return n[1]
    if k == 'pvar':
        v, ty = n[1], n[2]
        if ty and (ex or ANNOT_RE.search(ty) or (len(n) > 3 and n[3])):
            return '(%s:%s)' % (v[1], ty)
        return v[1]
    if k == 'annot':
        return '(%s : %s)' % (flat(n[1], 0, ex), n[2])
    if k == 'list':
        return '[' + '; '.join(flat(x, 0, ex) for x in n[1]) + ']'
    if k == 'tuple':
        return '(' + ', '.join(flat(x, 0, ex) for x in n[1]) + ')'
    if k == 'rec':
        return '<| ' + ' ; '.join('%s := %s' % (f, flat(v, RECPREC, ex)) for f, v in n[1]) + ' |>'
    if k == 'sel':
        b = flat(n[1], 3000, ex)
        return '%s.%s' % (b if n[1][0] in ('var', 'sel') else ('(%s)' % flat(n[1], 0, ex)), n[2])
    if k == 'app':
        s = ' '.join([flat(n[1], 2000, ex)] + [flat(a, 2001, ex) for a in n[2]])
        return '(%s)' % s if p > 2000 else s
    if k == 'not':
        s = '~' + flat(n[1], 901, ex)
        return '(%s)' % s if p > 900 else s
    if k == 'infix':
        q, a = PREC[n[1]]
        s = '%s %s %s' % (flat(n[2], q if a == 'L' else q + 1, ex), n[1], flat(n[3], q if a == 'R' else q + 1, ex))
        return '(%s)' % s if (p > q or (ex and p > 0)) else s
    if k == 'binder':
        vs = ' '.join(bvar(v, ty, ex) for v, ty in n[2])
        s = '%s%s. %s' % (n[1], vs, flat(n[3], 0, ex))
    elif k == 'if':
        s = 'if %s then %s else %s' % (flat(n[1], 0, ex), flat(n[2], 0, ex), flat(n[3], 0, ex))
    elif k == 'case':
        s = 'case %s of %s' % (flat(n[1], 0, ex), ' | '.join('%s => %s' % (flat(pt, 0, ex), flat(r, 1, ex)) for pt, r in n[2]))
    elif k == 'let':
        s = 'let %s = %s in %s' % (flat(n[1], 0, ex), flat(n[2], LETPREC, ex), flat(n[3], 0, ex))
    else:
        raise ValueError(k)
    return '(%s)' % s if p > 0 else s

def bvar(v, ty, ex):
    s = flat(v, 0, ex)
    if ty and (ex or ANNOT_RE.search(ty)) and v[0] == 'var':
        return '(%s:%s)' % (s, ty)
    return s

def lay(n, ind, p=0):
    """-> lines; the first without indentation, the others indented absolutely"""
    f = flat(n, p)
    if len(f) + ind <= WIDTH or atom(n) and n[0] not in ('rec', 'list', 'tuple'):
        return [f]
    k = n[0]; sp = ' ' * ind
    def paren(lines, need):
        if not need:
            return lines
        lines = [l if i == 0 else ' ' + l for i, l in enumerate(lines)]
        lines[0] = '(' + lines[0]; lines[-1] += ')'
        return lines
    if k == 'infix':
        op = n[1]; q, a = PREC[op]
        need = p > q
        i2 = ind + (1 if need else 0)
        if op in ('/\\', '\\/', '==>'):
            xs = [n[2]]; r = n[3]
            while r[0] == 'infix' and r[1] == op:
                xs.append(r[2]); r = r[3]
            xs.append(r)
            out = []
            for i, x in enumerate(xs):
                ls = lay(x, i2, q + 1 if i < len(xs) - 1 else q)
                if out:
                    ls[0] = ' ' * i2 + ls[0]
                if i < len(xs) - 1:
                    ls[-1] += ' ' + op
                out += ls
            return paren_fix(out, need)
        l = lay(n[2], i2, q if a == 'L' else q + 1)
        r = lay(n[3], i2 + 2, q if a == 'R' else q + 1)
        l[-1] += ' ' + op
        r[0] = ' ' * (i2 + 2) + r[0]
        return paren_fix(l + r, need)
    if k == 'not':
        ls = lay(n[1], ind + 1, 901)
        ls[0] = '~' + ls[0]
        return ls
    if k == 'app':
        need = p > 2000
        i2 = ind + 2 + (1 if need else 0)
        out = [flat(n[1], 2000)]
        for a in n[2]:
            ls = lay(a, i2, 2001)
            if len(out[-1]) + 1 + len(ls[0]) + ind <= WIDTH and len(ls) == 1 and len(out) == 1:
                out[-1] += ' ' + ls[0]
            else:
                ls[0] = ' ' * i2 + ls[0]; out += ls
        return paren_fix(out, need)
    if k == 'rec':
        out = []
        for i, (fl, v) in enumerate(n[1]):
            ls = lay(v, ind + 5 + len(fl), RECPREC)
            ls[0] = ('<| ' if i == 0 else sp + '   ') + '%s := ' % fl + ls[0]
            ls[-1] += ' ;' if i < len(n[1]) - 1 else ' |>'
            out += ls
        return out
    if k in ('list', 'tuple'):
        o, c, s = ('[', ']', ';') if k == 'list' else ('(', ')', ',')
        out = []
        for i, x in enumerate(n[1]):
            ls = lay(x, ind + 1, 0)
            ls[0] = (o if i == 0 else sp + ' ') + ls[0]
            ls[-1] += s if i < len(n[1]) - 1 else c
            out += ls
        return out
    need = p > 0
    i2 = ind + (1 if need else 0)
    if k == 'binder':
        vs = ' '.join(bvar(v, ty, False) for v, ty in n[2])
        b = lay(n[3], i2 + 2, 0)
        b[0] = ' ' * (i2 + 2) + b[0]
        return paren_fix(['%s%s.' % (n[1], vs)] + b, need)
    if k == 'if':
        out = []
        cur = n; first = True
        while True:
            c = lay(cur[1], i2 + 3, 0)
            c[0] = ('if ' if first else ' ' * i2 + 'else if ') + c[0]; c[-1] += ' then'
            a = lay(cur[2], i2 + 2, 0); a[0] = ' ' * (i2 + 2) + a[0]
            out += c + a
            first = False
            if cur[3][0] == 'if':
                cur = cur[3]
            else:
                b = lay(cur[3], i2 + 2, 0); b[0] = ' ' * (i2 + 2) + b[0]
                out += [' ' * i2 + 'else'] + b
                break
        return paren_fix(out, need)
    if k == 'case':
        out = ['case %s of' % flat(n[1], 0)]
        for i, (pt, r) in enumerate(n[2]):
            hd = ' ' * i2 + ('  ' if i == 0 else '| ') + flat(pt, 0) + ' =>'
            ls = lay(r, i2 + 6, 1)
            if len(hd) + 1 + len(ls[0]) <= WIDTH and len(ls) == 1:
                out.append(hd + ' ' + ls[0])
            else:
                ls[0] = ' ' * (i2 + 6) + ls[0]
                out += [hd] + ls
        return paren_fix(out, need)
    if k == 'let':
        v = lay(n[2], i2 + 6, LETPREC)
        v[0] = 'let %s = ' % flat(n[1], 0) + v[0]; v[-1] += ' in'
        b = lay(n[3], i2, 0); b[0] = ' ' * i2 + b[0]
        return paren_fix(v + b, need)
    return [f]

def paren_fix(lines, need):
    if need:
        lines[0] = '(' + lines[0]; lines[-1] += ')'
    return lines

# ---------- driver
def main(outdir):
    G = Gen()
    G.erased = {}
    global ANNOT_RE
    recs = [d for d in G.decls.values() if d['kind'] == 'inductive' and d['cls'] == 'record']
    cnt = collections.Counter(f for d in recs for f in d['fields'])
    amb = [G.hol[d['name']] for d in recs if any(cnt[f] > 1 for f in d['fields'])]
    ANNOT_RE = re.compile('|'.join(['word', 'int'] + [r'\b%s\b' % a for a in amb]))
    order = [l.strip() for l in open(os.path.join(HERE, 'decls.txt')) if l.strip()]
    def restype(d):
        t = d['type']
        while t[0] == 'pi':
            t = t[4]
        return head(t)
    for n in order:
        d = G.decls[n]
        if d['kind'] == 'def':
            h = restype(d)
            if h in ('Decidable', 'DecidableEq'):
                G.erased[n] = 'decision procedure for equality (type `Decidable (a = b)`): HOL `=`'
            elif h in ('BEq', 'Hashable'):
                G.erased[n] = 'instance `%s`: its function is written at each use' % h
    for n in manual.INLINE:
        G.erased[n] = 'auxiliary constant of the derived `Inhabited` instance, inlined'
    for n in manual.COMPUTED:
        pass
    thy_of = {n: theory(G.src[n]['file'], True) for n in order if n in G.src}
    for n in order:
        if n not in thy_of:      # compiler-generated companions: same file as their parent
            par = n.rsplit('.', 1)[0]
            thy_of[n] = thy_of[par]; G.src[n] = dict(G.src[par])
    items = collections.defaultdict(list)     # theory -> [(names, text)]
    explicit = []                              # (theory, theorem name, kind, term text)
    pairing = []
    done = set()
    # mutual groups of definitions (SCCs through references)
    groups = {}
    for grp in manual.MUTUAL:
        for n in grp:
            groups[n] = grp
    fails = []
    for n in order:
        if n in done:
            continue
        d = G.decls[n]; thy = thy_of[n]
        G.cur = n
        ptr = lambda names: '(* Lean: %s *)' % ' ; '.join('%s  %s:%d-%d' % (x, G.src[x]['file'], G.src[x]['line_start'], G.src[x]['line_end']) for x in names)
        try:
            if n in G.erased:
                pairing.append((n, thy, '-', 'erased: ' + G.erased[n])); done.add(n); continue
            if d['kind'] == 'theorem':
                ast = G.statement(d)
                items['TOP'].append((n, '# Lean: %s  %s:%d-%d\n== %s\n%s\n' % (n, G.src[n]['file'], G.src[n]['line_start'],
                                    G.src[n]['line_end'], G.hol[n], '\n'.join(lay(ast, 0, 0)))))
                pairing.append((n, 'TOP_STATEMENTS', G.hol[n], 'statement')); done.add(n); continue
            if d['kind'] == 'opaque':
                txt = '%s\nval _ = new_constant("%s", “:%s”);\n' % (ptr([n]), G.hol[n], G.ty(d['type']))
                items[thy].append(([n], txt)); pairing.append((n, thy, G.hol[n], 'uninterpreted constant')); done.add(n); continue
            if d['kind'] == 'def':
                grp = groups.get(n, [n])
                clauses = []
                for m in grp:
                    G.cur = m
                    clauses += G.definition(G.decls[m])
                    G.refs[n] |= G.refs[m]
                multi = len(clauses) > 1
                body = []
                for i, c in enumerate(clauses):
                    if multi:
                        ls = lay(c, 2, 401)
                    else:
                        l = lay(c[2], 2, 451); r = lay(c[3], 4, 0)
                        ls = [l[0] + ' ' + c[1] + ' ' + r[0]] if len(l) == 1 and len(r) == 1 and len(l[0]) + len(r[0]) + 6 <= WIDTH \
                            else l[:-1] + [l[-1] + ' ' + c[1]] + ['    ' + r[0]] + r[1:]
                    ls[0] = '  ' + ls[0]
                    if i < len(clauses) - 1:
                        ls[-1] += ' /\\'
                    body += ls
                hn = G.hol[n]
                term = manual.TERMINATION.get(n)
                pre = manual.BEFORE.get(n, '')
                txt = '%s%s\nDefinition %s_def:\n%s\n%sEnd\n' % (pre, ptr(grp), hn, '\n'.join(body), ('Termination\n%s\n' % term) if term else '')
                items[thy].append((grp, txt))
                ex = clauses[0] if not multi else None
                explicit.append((thy, hn + '_def', 'def', '\n'.join(flat(c, 0, True) for c in clauses)))
                for m in grp:
                    pairing.append((m, thy, G.hol[m], 'Definition' + (' (mutual)' if len(grp) > 1 else ''))); done.add(m)
                continue
            # inductive
            cls = d['cls']
            if cls in ('datatype', 'record'):
                hn = G.hol[n]
                if cls == 'record':
                    fs = ['%s : %s' % (sanitize_field(f[1]), G.ty(f[2])) for f in G.fields(d)]
                    txt = '%s\nDatatype:\n  %s = <|\n    %s\n  |>\nEnd\n' % (ptr([n]), hn, ' ;\n    '.join(fs))
                else:
                    cs = []
                    for c in d['ctors']:
                        t = c['type']; tys = []
                        while t[0] == 'pi':
                            tys.append(G.ty(t[3])); t = t[4]
                        cs.append(' '.join([G.cname(c['name'])] + [x if re.fullmatch(r"[\w']+", x) else '(%s)' % x for x in tys]))
                    txt = '%s\nDatatype:\n  %s =\n    %s\nEnd\n' % (ptr([n]), hn, '\n  | '.join(cs))
                items[thy].append(([n], txt)); pairing.append((n, thy, 'type ' + hn, 'Datatype')); done.add(n)
                for cf in manual.COMPUTED.get(n, []):
                    pass
                continue
            if cls == 'relation':
                grp = d['all']
                rules = []
                for m in grp:
                    G.cur = m
                    for c in G.decls[m]['ctors']:
                        rules.append(G.rule(G.decls[m], c))
                    G.refs[n] |= G.refs[m]
                body = []
                for lab, ast in rules:
                    ls = lay(ast, 2, 1)
                    if not ls[0].startswith('('):
                        ls = ['(' + ls[0]] + [' ' + l for l in ls[1:]]; ls[-1] += ')'
                    ls[0] = '  ' + ls[0]
                    body += ['[%s:]' % lab] + ls
                    explicit.append((thy, G.hol[n] + '_rules', 'rule', flat(ast, 0, True)))
                txt = '%s\nInductive %s:\n%s\nEnd\n' % (ptr(grp), G.hol[n], '\n'.join(body))
                items[thy].append((grp, txt))
                for m in grp:
                    pairing.append((m, thy, G.hol[m], 'Inductive, %d rules' % len(G.decls[m]['ctors']))); done.add(m)
                continue
            rec, clause = G.struct_pred(d)
            hn = G.hol[n]; txt = ''
            if rec is not None:
                txt += '%s\nDatatype:\n  %s_ops = <|\n    %s\n  |>\nEnd\n\n' % (ptr([n]), hn, ' ;\n    '.join('%s : %s' % x for x in rec))
            l = lay(clause[2], 2, 101); r = lay(clause[3], 4, 0)
            txt += '%s\nDefinition %s_def:\n  %s <=>\n    %s\nEnd\n' % (ptr([n]), hn, '\n'.join(l), '\n'.join(r))
            explicit.append((thy, hn + '_def', 'def', flat(clause, 0, True)))
            items[thy].append(([n], txt)); pairing.append((n, thy, hn, {'class': 'record of operations + predicate of laws',
                                    'model': 'predicate on the data field', 'propstruct': 'predicate (conjunction of fields)'}[cls])); done.add(n)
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
        base = 'list option arithmetic words integer finite_map gcd string CLT_Prelude'
        s = 'Theory %s\nAncestors %s%s\nLibs intLib\n\nval _ = (intLib.deprecate_int (); numLib.prefer_num ());\n\n' % (thy, base, ''.join(' ' + x for x in sorted(anc[thy])))
        s += '\n'.join(t for _, t in items[thy])
        open(os.path.join(outdir, thy + 'Script.sml'), 'w').write(s)
    top = manual.TOP_HEADER + '\n'.join(t for _, t in items['TOP'])
    open(os.path.join(outdir, 'TOP_STATEMENTS.txt'), 'w').write(top)
    chk = os.path.join(ROOT, 'docs/check_t2'); os.makedirs(chk, exist_ok=True)
    with open(os.path.join(chk, 'explicit_terms.txt'), 'w') as f:
        for thy, th, kind, s in explicit:
            f.write('== %s %s %s\n%s\n' % (thy, th, kind, s))
    with open(os.path.join(chk, 'pairing.tsv'), 'w') as f:
        for row in pairing:
            f.write('\t'.join(row) + '\n')
    with open(os.path.join(chk, 'theories.txt'), 'w') as f:
        # dependency order
        out, seen = [], set()
        def visit(t):
            if t in seen:
                return
            seen.add(t)
            for a in sorted(anc[t]):
                visit(a)
            out.append(t)
        for t in thys:
            visit(t)
        f.write('\n'.join(out) + '\n')
    open(os.path.join(chk, 'varnames.txt'), 'w').write('\n'.join(sorted(VARNAMES)) + '\n')
    with open(os.path.join(chk, 'LAWFUL_BEQ.txt'), 'w') as f:
        for b in G.beq:
            f.write('%s\t%s\tLawfulBEq %s\n' % (b['beq'], b['inst'], 'proved by instance resolution in Lean' if b['lawful'] else 'NOT FOUND'))
    print('declarations: %d   paired: %d   failures: %d   theories: %d' % (len(order), len(pairing), len(fails), len(thys)))
    for n, e in fails:
        print('FAIL', n, e[:300])

if __name__ == '__main__':
    main(sys.argv[1])
