#!/usr/bin/env python3
"""The HOL terms that harness/t3/coremap3.py produces, one per entry and branch, as templates over placeholder variables.

usage: python3 mktemplates.py > templates.tsv          (run.sh regenerates this and stops if it differs from the committed file)

How a template is made (nothing is re-typed by hand from the table):
  * the REAL generator is used: gen3.py's `Gen3` object (so `coremap.CORE` updated with `coremap3.CORE3`, exactly the table the
    trusted theories are generated with), and its method `Gen3.t`, the translation of a Lean term;
  * the Lean term is a REAL occurrence of the constant: the first application of it, in harness/t3/export.jsonl (the elaborated
    terms the generator reads; declarations frozen in T2 are skipped, harness/t2/export.jsonl is the fallback), whose type /
    instance / monad arguments select the branch (`pick` below).  Its type, instance, proof and default arguments are kept
    verbatim; only its VALUE arguments (positions `vals`) are replaced by the Lean variables a<position>;
  * `Gen3.t` translates that application, `gen.flat` prints it: this is the text the generator writes into a theory, with a<i> in
    place of the translated value arguments.
A constant that only occurs under-applied (`List.map Char.toUpper ds`) is translated as that occurrence: the generator eta-expands it.
A branch without an occurrence in either export gets hand-built type arguments (column `source` says `hand-built`).

Output columns (tab separated):
  id        probe id = name of the golden file (`<Lean constant>` or `<Lean constant>@<instance>`)
  lean      the Lean constant
  branch    what the table dispatches on for this row
  source    the declaration whose occurrence was used
  template  the HOL text
  binders   a<i>:<HOL type> ; ... : the placeholders with the type of the TEST instance (unused value arguments included)
  restype   HOL type annotation of the whole term, where the placeholders do not determine it ("-" = none)
  occ       number of occurrences of this branch in the non-T2 declarations of harness/t3/export.jsonl (Lean side use count)
  users     up to three declarations that use it
"""
import sys, os, io, json, builtins, collections
HERE = os.path.dirname(os.path.abspath(__file__))
T3 = os.path.join(HERE, '..', 't3'); T2 = os.path.join(HERE, '..', 't2'); ROOT = os.path.join(HERE, '..', '..')
sys.path.insert(0, T3); sys.path.insert(0, T2); sys.path.insert(0, os.path.join(HERE, '..'))

# gen3.py reads /root/graph/T3.jsonl (source positions for the comments of the theories; not needed for a translation and not
# readable on every machine): give it an empty file.  Nothing else of the generator is changed.
_open = builtins.open
def _patched(f, *a, **k):
    if isinstance(f, str) and f.startswith('/root/graph/'):
        return io.StringIO('')
    return _open(f, *a, **k)
builtins.open = _patched
import gen3, gen as G2, coremap, coremap3
from coremap import head
G = gen3.Gen3()
builtins.open = _open
assert all(coremap.CORE[k] is v for k, v in coremap3.CORE3.items())      # the table in use is coremap3's

def PH(i):
    return ['v', 'ph%d' % i, 'a%d' % i]

def occurrences():
    """every application (constant, args, declaration) in the two exports; T3's own declarations first"""
    out = collections.defaultdict(list)
    def walk(j, nm, tier):
        if not isinstance(j, list) or not j:
            return
        if j[0] == 'a' and j[1][0] == 'c':
            if j[1][1] in coremap3.CORE3:
                out[j[1][1]].append((j[2:], nm, tier))
            for x in j[2:]:
                walk(x, nm, tier)
            return
        if j[0] == 'c' and j[1] in coremap3.CORE3:          # the constant alone (not applied)
            out[j[1]].append(([], nm, tier))
        for x in j[1:]:
            walk(x, nm, tier)
    t2names = set(l.split('\t')[0] for l in open(os.path.join(ROOT, 'docs/check_t2/pairing.tsv')))
    for d in G.decls.values():
        if d['kind'] in ('def', 'theorem') and d['name'] not in t2names:
            walk(d.get('eqn') or d.get('value') or d.get('type'), d['name'], 3)
    for l in open(os.path.join(T2, 'export.jsonl')):
        d = json.loads(l)
        if d.get('kind') in ('def', 'theorem'):
            walk(d.get('eqn') or d.get('value') or d.get('type'), d['name'], 2)
    return out
OCC = occurrences()

def replace(j, pairs):
    for o, p in pairs:
        if j == o:
            return p
    if isinstance(j, list):
        return [replace(x, pairs) for x in j]
    return j

def c(n): return ['c', n]
def ap(*xs): return ['a'] + list(xs)
NAT = c('Nat')

ROWS = []
PICKS = collections.defaultdict(list)
def E(id, const, vals, types, pick=None, branch='-', restype='-', hand=None, wrap=None):
    """vals: value-argument positions; types: HOL types of the placeholders (test instance), in the order of vals;
       pick: predicate on the raw argument list selecting the branch; hand: hand-built argument list (None at value positions);
       wrap: post-processing of the argument list (for the three shapes of Option.bind's function argument)"""
    ar = coremap3.CORE3[const][0]
    PICKS[const].append(pick)
    allocc = OCC.get(const, [])
    occ = [(a, nm, tier) for (a, nm, tier) in allocc if len(a) >= ar and (pick is None or pick(a))]
    under = [(a, nm, tier) for (a, nm, tier) in allocc if len(a) < ar and pick is None]      # under-applied (the generator eta-expands)
    occ3 = [o for o in occ + under if o[2] == 3]
    users = []
    for o in occ3:
        u = o[1].replace('ConLeche.', '')
        if u not in users:
            users.append(u)
    if occ:
        a, nm, tier = occ[0]
        a = a[:ar]
        pairs = [(a[i], PH(i)) for i in vals]
        args = [PH(i) if i in vals else replace(x, pairs) for i, x in enumerate(a)]
        src = nm.replace('ConLeche.', '') + ('' if tier == 3 else ' (T2 export)')
    elif under:            # only used under-applied: that occurrence as it is; the generator's eta-expansion supplies the variables
        a, nm, tier = under[0]
        args, vals, types = list(a), [], []
        src = nm.replace('ConLeche.', '') + (' (applied to %d of %d arguments)' % (len(a), ar))
    elif hand is not None:
        args, src = [PH(i) if x is None else x for i, x in enumerate(hand)], 'hand-built'
    else:
        raise SystemExit('no occurrence of %s for %s' % (const, id))
    if wrap:
        args = wrap(args)
    cx = G2.Cx()
    for i in vals:
        cx.names['ph%d' % i] = ('var', 'a%d' % i); cx.used.add('a%d' % i)
    G.cur = None; G.guards = []
    ast = G.t(['a', c(const)] + args if args else c(const), cx)
    txt = G2.flat(ast)
    assert '\t' not in txt and '\n' not in txt
    assert len(types) == len(vals), id
    ROWS.append((id, const, branch, src, txt, ' ; '.join('a%d:%s' % (i, t) for i, t in zip(vals, types)) or '-', restype,
                 str(len(occ3)), ', '.join(users[:3]) + (' ..+%d' % (len(users) - 3) if len(users) > 3 else '')))

def ty(k, h):          # branch predicate: head of the type argument at position k
    return lambda a: head(a[k]) == h
def mon(k, kind):      # branch predicate: the monad the table resolves the argument at position k to
    def f(a):
        try:
            return coremap3.monad(G, a[k]) == kind and a[k][0] != 'v'
        except KeyError:
            return False
    return f
def monvar(k):
    return lambda a: a[k][0] == 'v'

N, B, NL, CH, STR = 'num', 'bool', 'num list', 'CL_Char', 'CL_Char list'
EXC = '(num, %s) CL_Except'
ST = 'num -> (num, %s # num) CL_Except'          # StateT Nat (Except Nat) α
NAME, EXPR = 'CL_Name', 'CL_Expr'
KEY3 = '(CL_Expr # CL_Expr list # num)'

# ---------------- monad operations (the HOL constants are those evaluated by harness/eval_prelude) ----------------
E('Bind.bind@Option', 'Bind.bind', [4, 5], ['num option', 'num -> num option'], mon(0, 'opt'), 'monad = Option (function argument: a variable)',
  wrap=lambda a: a)
def lam_used(a):       # the function argument as a lambda whose variable is used: fun y => a5 y
    return a[:5] + [['lam', 'vy', 'y', NAT, ap(a[5], ['v', 'vy', 'y']), 'd', False]]
def lam_unused(a):     # ... as a lambda whose variable is not used: fun _ => a5 7
    return a[:5] + [['lam', 'vy', 'y', NAT, ap(a[5], ['nat', '7']), 'd', False]]
E('Bind.bind@Option.lam', 'Bind.bind', [4, 5], ['num option', 'num -> num option'], mon(0, 'opt'), 'monad = Option (function argument: fun y => a5 y)', wrap=lam_used)
E('Bind.bind@Option.const', 'Bind.bind', [4, 5], ['num option', 'num -> num option'], mon(0, 'opt'), 'monad = Option (function argument: fun _ => a5 7)', wrap=lam_unused)
E('Bind.bind@Except', 'Bind.bind', [4, 5], [EXC % N, 'num -> ' + EXC % N], mon(0, 'exc'), 'monad = Except e')
E('Bind.bind@CheckCM', 'Bind.bind', [4, 5], [ST % N, 'num -> ' + ST % N], mon(0, 'st'), 'monad = CheckCM = StateT s (Except e)')
E('Bind.bind@m', 'Bind.bind', [4, 5], [ST % N, 'num -> ' + ST % N], monvar(0), 'monad = a monad parameter m (instantiated at CheckCM)')
E('Pure.pure@Option', 'Pure.pure', [3], [N], mon(0, 'opt'), 'monad = Option')
E('Pure.pure@Except', 'Pure.pure', [3], [N], mon(0, 'exc'), 'monad = Except e', restype=EXC % N)
E('Pure.pure@CheckCM', 'Pure.pure', [3], [N], mon(0, 'st'), 'monad = CheckCM', restype=ST % N)
E('Pure.pure@m', 'Pure.pure', [3], [N], monvar(0), 'monad = a monad parameter m', restype=ST % N)
E('MonadExcept.throw@Except', 'MonadExcept.throw', [4], [N], mon(1, 'exc'), 'monad = Except e', restype=EXC % N)
E('MonadExcept.throw@CheckCM', 'MonadExcept.throw', [4], [N], mon(1, 'st'), 'monad = CheckCM', restype=ST % N)
E('MonadExcept.throw@m', 'MonadExcept.throw', [4], [N], monvar(1), 'monad = a monad parameter m', restype=ST % N)
E('MonadState.get', 'MonadState.get', [], [], mon(1, 'st'), 'monad = CheckCM (asserted)', restype=ST % N)
E('MonadState.modifyGet', 'MonadState.modifyGet', [4], ['num -> num # num'], mon(1, 'st'), 'monad = CheckCM (asserted)', restype=ST % N)
E('modify', 'modify', [3], ['num -> num'], mon(1, 'st'), 'monad = CheckCM (asserted)', restype=ST % 'unit')
E('Functor.map@Option', 'Functor.map', [4, 5], ['num -> num', 'num option'], mon(0, 'opt'), 'functor = Option (asserted)')
E('guard@Option', 'guard', [2], [B], mon(0, 'opt'), 'Option (asserted)')
E('Except.ok', 'Except.ok', [2], [N], restype=EXC % N)
E('Except.error', 'Except.error', [2], [N], restype=EXC % N)
E('Except.isOk', 'Except.isOk', [2], [EXC % N])
E('Except.map', 'Except.map', [3, 4], ['num -> num', EXC % N])
E('List.mapM@Option', 'List.mapM', [4, 5], ['num -> num option', NL], mon(0, 'opt'), 'monad = Option')
E('List.mapM@CheckCM', 'List.mapM', [4, 5], ['num -> ' + ST % N, NL], mon(0, 'st'), 'monad = CheckCM')
E('List.forM@Except', 'List.forM', [3, 4], [NL, 'num -> ' + EXC % 'unit'], mon(0, 'exc'), 'monad = Except e')
E('List.filterMapM@Option', 'List.filterMapM', [4, 5], ['num -> num option option', NL], mon(0, 'opt'), 'monad = Option')
E('Array.foldlM@Except', 'Array.foldlM', [4, 5, 6], ['num -> num -> ' + EXC % N, N, NL], mon(2, 'exc'), 'monad = Except e (asserted); start = 0, stop = size (asserted)')
# ---------------- arrays (HOL lists) ----------------
E('Array.all', 'Array.all', [1, 2], [NL, 'num -> bool'], branch='start = 0, stop = size (asserted)')
E('Array.foldl', 'Array.foldl', [2, 3, 4], ['num -> num -> num', N, NL], branch='start = 0, stop = size (asserted)')
E('Array.contains@Nat', 'Array.contains', [2, 3], [NL, N])
E('Array.contains@NestKey', 'Array.contains', [2, 3], ['CL_NestKey list', 'CL_NestKey'])
E('Array.emptyWithCapacity', 'Array.emptyWithCapacity', [1], [N], restype=NL)
E('Array.map', 'Array.map', [2, 3], ['num -> num', NL])
E('Array.push', 'Array.push', [1, 2], [NL, N])
E('Array.range', 'Array.range', [0], [N])
E('Array.replicate', 'Array.replicate', [1, 2], [N, N])
E('Array.set!', 'Array.set!', [1, 2, 3], [NL, N, N])
E('Array.toList', 'Array.toList', [1], [NL])
E('List.toArray', 'List.toArray', [1], [NL])
E('GetElem.getElem@Array', 'GetElem.getElem', [5, 6], [NL, N], lambda a: head(a[4]) == 'Array.instGetElemNatLtSize', 'instance = Array.instGetElemNatLtSize')
E('GetElem.getElem@List', 'GetElem.getElem', [5, 6], [NL, N], lambda a: head(a[4]) == 'List.instGetElemNatLtLength', 'instance = List.instGetElemNatLtLength')
# ---------------- Bool, Char, UInt32 ----------------
E('Bool.not', 'Bool.not', [0], [B])
E('Char.ofNat', 'Char.ofNat', [0], [N])
E('Char.toString', 'Char.toString', [0], [CH])
E('Char.toUpper', 'Char.toUpper', [0], [CH])
E('Char.val', 'Char.val', [0], [CH])
E('UInt32.toNat', 'UInt32.toNat', [0], ['word32'])
E('Lean.isIdFirst', 'Lean.isIdFirst', [0], [CH])
E('Lean.isIdRest', 'Lean.isIdRest', [0], [CH])
# ---------------- lists ----------------
E('List.any', 'List.any', [1, 2], [NL, 'num -> bool'])
E('List.eraseDups@Nat', 'List.eraseDups', [2], [NL])
E('List.eraseDups@Name', 'List.eraseDups', [2], ['CL_Name list'])
E('List.filter', 'List.filter', [1, 2], ['num -> bool', NL])
E('List.filterMap', 'List.filterMap', [2, 3], ['num -> num option', NL])
E('List.findIdx?', 'List.findIdx?', [1, 2], ['num -> bool', NL])
E('List.findSome?', 'List.findSome?', [2, 3], ['num -> num option', NL])
E('List.flatMap', 'List.flatMap', [2, 3], ['num -> num list', NL])
E('List.flatten', 'List.flatten', [1], ['num list list'])
E('List.getLast?', 'List.getLast?', [1], [NL])
E('List.head?', 'List.head?', [1], [NL])
E('List.headD', 'List.headD', [1, 2], [NL, N])
E('List.mapIdx', 'List.mapIdx', [2, 3], ['num -> num -> num', NL])
E('List.replicate@Nat', 'List.replicate', [1, 2], [N, N])
E('List.replicate@Char', 'List.replicate', [1, 2], [N, CH])
E('List.sum@Nat', 'List.sum', [3], [NL], ty(0, 'Nat'), 'type = Nat (asserted)')
E('List.zipIdx', 'List.zipIdx', [1, 2], [NL, N])
# ---------------- Option ----------------
E('Option.bind', 'Option.bind', [2, 3], ['num option', 'num -> num option'], branch='function argument: a variable')
E('Option.bind.lam', 'Option.bind', [2, 3], ['num option', 'num -> num option'], branch='function argument: fun y => a3 y',
  wrap=lambda a: a[:3] + [['lam', 'vy', 'y', NAT, ap(a[3], ['v', 'vy', 'y']), 'd', False]])
E('Option.bind.const', 'Option.bind', [2, 3], ['num option', 'num -> num option'], branch='function argument: fun _ => a3 7',
  wrap=lambda a: a[:3] + [['lam', 'vy', 'y', NAT, ap(a[3], ['nat', '7']), 'd', False]])
E('Option.getD', 'Option.getD', [1, 2], ['num option', N])
E('Option.isNone', 'Option.isNone', [1], ['num option'])
# ---------------- hash containers (finite maps) ----------------
E('Std.HashMap.getD@Nat', 'Std.HashMap.getD', [4, 5, 6], ['(num |-> num)', N, N])
E('Std.HashMap.getD@Name', 'Std.HashMap.getD', [4, 5, 6], ['(CL_Name |-> CL_Name list)', NAME, 'CL_Name list'])
E('Std.HashMap.isEmpty@Nat', 'Std.HashMap.isEmpty', [4], ['(num |-> num)'])
E('Std.HashMap.isEmpty@Name', 'Std.HashMap.isEmpty', [4], ['(CL_Name |-> num)'])
E('Std.HashMap.size@Nat', 'Std.HashMap.size', [4], ['(num |-> num)'])
E('Std.HashMap.size@Name', 'Std.HashMap.size', [4], ['(CL_Name |-> num)'])
E('Std.HashMap.size@ExprListNat', 'Std.HashMap.size', [4], ['(%s |-> num)' % KEY3])
E('Std.HashSet.contains@Nat', 'Std.HashSet.contains', [3, 4], ['(num |-> unit)', N])
E('Std.HashSet.contains@Name', 'Std.HashSet.contains', [3, 4], ['(CL_Name |-> unit)', NAME])
E('Std.HashSet.contains@Expr', 'Std.HashSet.contains', [3, 4], ['(CL_Expr |-> unit)', EXPR])
E('Std.HashSet.insert@Nat', 'Std.HashSet.insert', [3, 4], ['(num |-> unit)', N])
E('Std.HashSet.insert@Name', 'Std.HashSet.insert', [3, 4], ['(CL_Name |-> unit)', NAME])
E('Std.HashSet.insert@Expr', 'Std.HashSet.insert', [3, 4], ['(CL_Expr |-> unit)', EXPR])
E('EmptyCollection.emptyCollection@HashMap', 'EmptyCollection.emptyCollection', [], [], lambda a: head(a[1]) == 'Std.HashMap.instEmptyCollection',
  'instance = Std.HashMap.instEmptyCollection', restype='(num |-> num)')
E('EmptyCollection.emptyCollection@HashSet', 'EmptyCollection.emptyCollection', [], [], lambda a: head(a[1]) == 'Std.HashSet.instEmptyCollection',
  'instance = Std.HashSet.instEmptyCollection', restype='(CL_Name |-> unit)')
# ---------------- strings (CL_Char list) ----------------
E('String.foldl', 'String.foldl', [1, 2, 3], ['num -> CL_Char -> num', N, STR])
E('String.intercalate', 'String.intercalate', [0, 1], [STR, 'CL_Char list list'])
E('String.length', 'String.length', [0], [STR])
E('String.ofList', 'String.ofList', [0], [STR])
E('String.startsWith', 'String.startsWith', [1, 2], [STR, STR], ty(0, 'String'), 'pattern type = String (asserted)')
E('Sum.inl', 'Sum.inl', [2], [STR], restype='CL_Char list + num')
E('Sum.inr', 'Sum.inr', [2], [N], restype='CL_Char list + num')
E('ToString.toString@Nat', 'ToString.toString', [2], [N], lambda a: head(a[1]) == 'instToStringNat', 'instance = instToStringNat')
E('ToString.toString@String', 'ToString.toString', [2], [STR], lambda a: head(a[1]) == 'instToStringString', 'instance = instToStringString')
E('ToString.toString@Bool', 'ToString.toString', [2], [B], lambda a: head(a[1]) == 'instToStringBool', 'instance = instToStringBool')
E('ToString.toString@Name', 'ToString.toString', [2], [NAME], lambda a: head(a[1]) == 'ConLeche.Name.instToString',
  'instance = ConLeche.Name.instToString (a project instance: its generated definition)')
E('ToString.toString@ListName', 'ToString.toString', [2], ['CL_Name list'], lambda a: head(a[1]) == 'instToStringList', 'instance = instToStringList (of Name.instToString)')
E('Nat.toDigits', 'Nat.toDigits', [0, 1], [N, N])
E('Nat.log2', 'Nat.log2', [0], [N])
E('PUnit.unit', 'PUnit.unit', [], [], hand=[])
E('HAppend.hAppend@List', 'HAppend.hAppend', [4, 5], [NL, NL], ty(0, 'List'), 'type = List')
E('HAppend.hAppend@Array', 'HAppend.hAppend', [4, 5], [NL, NL], lambda a: head(a[0]) == 'Array' and head(a[3]) == 'instHAppendOfAppend',
  'type = Array (Array ++ Array)')
E('HAppend.hAppend@ArrayList', 'HAppend.hAppend', [4, 5], [NL, NL], lambda a: head(a[0]) == 'Array' and head(a[3]) == 'Array.instHAppendList',
  'type = Array (Array ++ List: Array.instHAppendList)')
E('HAppend.hAppend@String', 'HAppend.hAppend', [4, 5], [STR, STR], ty(0, 'String'), 'type = String')
# ---------------- comparisons ----------------
def cmp_hand(t, le):
    inst = {'Nat': 'instLENat' if le else 'instLTNat', 'Int': 'Int.instLEInt' if le else 'Int.instLTInt',
            'UInt64': 'instLEUInt64' if le else 'instLTUInt64', 'UInt32': 'instLEUInt32' if le else 'instLTUInt32'}[t]
    return [c(t), c(inst), None, None]
for t, hty in (('Nat', N), ('Int', 'int'), ('UInt32', 'word32'), ('UInt64', 'word64')):
    E('LE.le@' + t, 'LE.le', [2, 3], [hty, hty], ty(0, t), 'type = ' + t, hand=cmp_hand(t, True))
    E('LT.lt@' + t, 'LT.lt', [2, 3], [hty, hty], ty(0, t), 'type = ' + t, hand=cmp_hand(t, False))

# every entry of the table has at least one row, and every occurrence of an entry in the T3 declarations falls under the branch of some row
missing = [k for k in coremap3.CORE3 if k not in set(r[1] for r in ROWS)]
assert not missing, missing
for const, occs in OCC.items():
    ar = coremap3.CORE3[const][0]
    for a, nm, tier in occs:
        if tier == 3 and len(a) >= ar and not any(p is None or p(a) for p in PICKS[const]):
            raise SystemExit('an occurrence of %s in %s is in no row (a branch without a probe)' % (const, nm))
print('\t'.join(['id', 'lean', 'branch', 'source', 'template', 'binders', 'restype', 'occ', 'users']))
for r in ROWS:
    print('\t'.join(r))
