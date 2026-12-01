"""Lean core constant -> HOL term.  The one table used by gen.py; an unknown constant is an error.
Each entry: name -> (arity, f) where f(G, a, cx) receives the raw Lean arguments a[0..arity-1] (implicit ones
included, in Lean's order) and returns a gen.py AST.  G.t(x, cx) translates an argument; G.ty(x) a type."""

def inf(op):            # binary infix on the last two of n arguments
    return lambda G, a, cx: ('infix', op, G.t(a[-2], cx), G.t(a[-1], cx))
def fn(name, *idx):     # HOL constant applied to the listed argument positions
    return lambda G, a, cx: ('app', ('const', name), [G.t(a[i], cx) for i in idx])
def const(name):
    return lambda G, a, cx: ('const', name)

def head(x):
    return x[1] if x[0] == 'c' else (x[1][1] if x[0] == 'a' and x[1][0] == 'c' else None)

def by_type(table, pos=0, default=None):
    def f(G, a, cx):
        h = head(a[pos])
        g = table.get(h, default)
        if g is None:
            raise KeyError('no case for type %s' % h)
        return g(G, a, cx)
    return f

def eq(G, a, cx):       # Eq α x y
    x, y = a[1], a[2]
    if y == ['c', 'Bool.true']:
        return G.t(x, cx)
    if y == ['c', 'Bool.false']:
        return ('not', G.t(x, cx))
    op = '<=>' if a[0] in (['c', 'Bool'], ['sort', 'Prop']) else '='
    return ('infix', op, G.t(x, cx), G.t(y, cx))

def beq(G, a, cx):      # BEq.beq α inst x y  (every instance used is lawful: docs/check_t2/LAWFUL_BEQ.txt)
    return ('infix', '<=>' if a[0] == ['c', 'Bool'] else '=', G.t(a[2], cx), G.t(a[3], cx))

def ofnat(G, a, cx):    # OfNat.ofNat α n inst
    n = a[1]
    assert n[0] == 'nat', n
    t = head(a[0])
    if t in ('UInt64', 'UInt32'):
        return ('num', n[1] + 'w')
    assert t in ('Nat', 'Int'), t
    return ('num', n[1])

def shift(op):          # shift amount must be a literal (Lean reduces it mod the width; the literals are < 32)
    def f(G, a, cx):
        b = a[5]
        assert head(b) == 'OfNat.ofNat' and b[3][0] == 'nat' and int(b[3][1]) < 32, b
        return ('app', ('const', op), [G.t(a[4], cx), ('num', b[3][1])])
    return f

def exists(G, a, cx):   # Exists α p
    return G.binder('?', a[1], cx)

def choose(G, a, cx):   # Classical.choose α p h  ->  @x. p x   (the proof h is not read)
    return G.binder('@', a[1], cx)

def ite(G, a, cx):      # ite α c inst x y
    return ('if', G.t(a[1], cx), G.t(a[3], cx), G.t(a[4], cx))

def dite(G, a, cx):     # dite α c inst (fun h => x) (fun h => y): the proofs h may only occur in erased positions
    return ('if', G.t(a[1], cx), G.t(G.strip_lam(a[3]), cx), G.t(G.strip_lam(a[4]), cx))

def bind(G, a, cx):     # Bind.bind m inst α β x f   (m = Option)
    assert head(a[0]) == 'Option', a[0]
    return G.option_bind(a[4], a[5], cx)

def pure(G, a, cx):     # Pure.pure f inst α x
    assert head(a[0]) == 'Option', a[0]
    return ('app', ('const', 'SOME'), [G.t(a[3], cx)])

def mem(G, a, cx):      # Membership.mem α γ inst coll x
    assert head(a[2]) == 'List.instMembership', a[2]
    return ('app', ('const', 'MEM'), [G.t(a[4], cx), G.t(a[3], cx)])

def getelemQ(G, a, cx): # GetElem?.getElem? coll idx elem valid inst xs i
    h = head(a[4])
    if h in ('List.instGetElem?NatLtLength', 'Array.instGetElem?NatLtSize'):
        return ('app', ('const', 'oEL'), [G.t(a[6], cx), G.t(a[5], cx)])
    assert h == 'Std.HashMap.instGetElem?Mem', h
    return ('app', ('const', 'FLOOKUP'), [G.t(a[5], cx), G.t(a[6], cx)])

def getelem(G, a, cx):  # GetElem.getElem coll idx elem valid inst xs i h
    assert head(a[4]) == 'List.instGetElemNatLtLength', a[4]
    return ('app', ('const', 'EL'), [G.t(a[6], cx), G.t(a[5], cx)])

def hash_(G, a, cx):    # Hashable.hash α inst x
    return G.hash(a[1], a[2], cx)

def default(G, a, cx):  # Inhabited.default α inst
    return G.default(a[1], cx)

def emptyc(G, a, cx):   # EmptyCollection.emptyCollection α inst
    assert head(a[1]) == 'Std.HashMap.instEmptyCollection', a[1]
    return ('const', 'FEMPTY')

def annot(name, ty, i):
    return lambda G, a, cx: ('annot', ('app', ('const', name), [G.t(a[i], cx)]), ty)

def cons(G, a, cx):    # List.cons α x xs ; a literal tail gives a list literal
    x, xs = G.t(a[1], cx), G.t(a[2], cx)
    return ('list', [x] + xs[1]) if xs[0] == 'list' else ('infix', '::', x, xs)

CORE = {
    'True': (0, const('T')), 'False': (0, const('F')), 'Bool.true': (0, const('T')), 'Bool.false': (0, const('F')),
    'And': (2, inf('/\\')), 'Or': (2, inf('\\/')), 'Iff': (2, inf('<=>')),
    'Bool.and': (2, inf('/\\')), 'Bool.or': (2, inf('\\/')),
    'Not': (1, lambda G, a, cx: ('not', G.t(a[0], cx))),
    'Eq': (3, eq), 'Ne': (3, inf('<>')), 'BEq.beq': (4, beq), 'bne': (4, inf('<>')),
    'Exists': (2, exists), 'Classical.choose': (3, choose),
    'ite': (5, ite), 'dite': (5, dite),
    'Decidable.decide': (2, lambda G, a, cx: G.t(a[0], cx)),
    'OfNat.ofNat': (3, ofnat),
    'HAdd.hAdd': (6, inf('+')), 'HSub.hSub': (6, inf('-')), 'HMul.hMul': (6, inf('*')),
    'HPow.hPow': (6, by_type({'Nat': inf('**')})),
    'HDiv.hDiv': (6, by_type({'Nat': inf('DIV'), 'UInt64': fn('word_div', 4, 5)})),
    'HMod.hMod': (6, by_type({'Nat': inf('MOD'), 'UInt64': fn('word_mod', 4, 5)})),
    'HAppend.hAppend': (6, by_type({'List': inf('++')})),
    'HXor.hXor': (6, by_type({'UInt32': fn('word_xor', 4, 5)})),
    'HOr.hOr': (6, by_type({'UInt32': fn('word_or', 4, 5)})),
    'HShiftLeft.hShiftLeft': (6, by_type({'UInt32': shift('word_lsl')})),
    'HShiftRight.hShiftRight': (6, by_type({'UInt32': shift('word_lsr')})),
    'LE.le': (4, by_type({'Nat': inf('<='), 'Int': inf('<='), 'UInt64': fn('word_ls', 2, 3)})),
    'LT.lt': (4, by_type({'Nat': inf('<'), 'Int': inf('<'), 'UInt64': fn('word_lo', 2, 3)})),
    'GE.ge': (4, by_type({'Nat': inf('>='), 'Int': inf('>=')})),
    'GT.gt': (4, by_type({'Nat': inf('>'), 'Int': inf('>')})),
    'Max.max': (4, by_type({'Nat': fn('MAX', 2, 3), 'UInt64': fn('CL_UInt64_max', 2, 3)})),
    'Min.min': (4, by_type({'Nat': fn('MIN', 2, 3)})),
    'Nat.max': (2, fn('MAX', 0, 1)),
    'Nat.succ': (1, fn('SUC', 0)), 'Nat.zero': (0, lambda G, a, cx: ('num', '0')),
    'Nat.gcd': (2, fn('gcd', 0, 1)),
    'Nat.land': (2, fn('CL_Nat_land', 0, 1)), 'Nat.lor': (2, fn('CL_Nat_lor', 0, 1)), 'Nat.xor': (2, fn('CL_Nat_xor', 0, 1)),
    'Nat.shiftLeft': (2, fn('CL_Nat_shiftLeft', 0, 1)), 'Nat.shiftRight': (2, fn('CL_Nat_shiftRight', 0, 1)),
    'List.nil': (1, lambda G, a, cx: ('list', [])),
    'List.cons': (3, cons),
    'List.length': (2, fn('LENGTH', 1)), 'List.map': (4, fn('MAP', 2, 3)),
    'List.all': (3, fn('EVERY', 2, 1)), 'List.contains': (4, fn('MEM', 3, 2)),
    'List.drop': (3, fn('DROP', 1, 2)), 'List.take': (3, fn('TAKE', 1, 2)),
    'List.find?': (3, fn('FIND', 1, 2)),
    'List.foldl': (5, fn('FOLDL', 2, 3, 4)), 'List.foldr': (5, fn('FOLDR', 2, 3, 4)),
    'List.getD': (4, fn('CL_List_getD', 1, 2, 3)), 'List.isEmpty': (2, fn('NULL', 1)),
    'List.range': (1, fn('COUNT_LIST', 0)), 'List.reverse': (2, fn('REVERSE', 1)),
    'List.zip': (4, lambda G, a, cx: ('app', ('const', 'ZIP'), [('tuple', [G.t(a[2], cx), G.t(a[3], cx)])])),
    'List.Nodup': (2, fn('ALL_DISTINCT', 1)),
    'Membership.mem': (5, mem), 'GetElem?.getElem?': (7, getelemQ), 'GetElem.getElem': (8, getelem),
    'Array.getD': (4, fn('CL_List_getD', 1, 2, 3)), 'Array.size': (2, fn('LENGTH', 1)),
    'Option.some': (2, fn('SOME', 1)), 'Option.none': (1, const('NONE')),
    'Option.isSome': (2, fn('IS_SOME', 1)), 'Option.map': (4, fn('OPTION_MAP', 2, 3)),
    'Prod.mk': (4, lambda G, a, cx: ('tuple', [G.t(a[2], cx), G.t(a[3], cx)])),
    'Prod.fst': (3, fn('FST', 2)), 'Prod.snd': (3, fn('SND', 2)),
    'Bind.bind': (6, bind), 'Pure.pure': (4, pure),
    'Hashable.hash': (3, hash_), 'Inhabited.default': (2, default),
    'EmptyCollection.emptyCollection': (2, emptyc),
    'Std.HashMap.insert': (7, lambda G, a, cx: ('infix', '|+', G.t(a[4], cx), ('tuple', [G.t(a[5], cx), G.t(a[6], cx)]))),
    'UInt64.ofNat': (1, annot('n2w', 'word64', 0)), 'UInt64.toNat': (1, fn('w2n', 0)),
    'UInt64.toUInt32': (1, annot('w2w', 'word32', 0)), 'UInt32.toUInt64': (1, annot('w2w', 'word64', 0)),
    'Char.toNat': (1, fn('CL_Char_toNat', 0)),
    'String.toList': (1, lambda G, a, cx: G.t(a[0], cx)),
    'mixHash': (2, fn('CL_mixHash', 0, 1)),
    'Unit.unit': (0, const('()')),
    'Inhabited.mk': (2, lambda G, a, cx: G.t(a[1], cx)),
}

# Lean type constant -> HOL type (arguments translated recursively by gen.ty)
TYPES = {'Nat': 'num', 'Bool': 'bool', 'Int': 'int', 'UInt64': 'word64', 'UInt32': 'word32', 'Unit': 'unit',
         'String': 'CL_String', 'Char': 'CL_Char'}
TYCON = {'List': lambda a: '%s list' % a[0], 'Array': lambda a: '%s list' % a[0], 'Option': lambda a: '%s option' % a[0],
         'Prod': lambda a: '(%s # %s)' % (a[0], a[1]), 'Std.HashMap': lambda a: '(%s |-> %s)' % (a[0], a[1])}
