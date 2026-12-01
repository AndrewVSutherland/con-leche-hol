"""Lean core constants that T3 adds to harness/t2/coremap.py (same conventions: name -> (arity, f(G, a, cx)))."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 't2'))
from coremap import CORE, TYPES, head, inf, fn, const, by_type, annot

def monad(G, m):
    """which monad a type constructor argument denotes: 'opt', 'exc' (Except ε), 'st' (StateT σ (Except ε))"""
    if hasattr(G, 'monad_of'):          # a generator with a monad_of method (not the trusted one): monad instances resolved beforehand
        return G.monad_of(m)
    h = head(m)
    if h == 'Option':
        return 'opt'
    if h in ('Except', 'ConLeche.CheckM'):
        return 'exc'
    if h in ('StateT', 'ConLeche.Cached.CheckCM'):
        return 'st'
    if m[0] == 'v':            # a monad parameter `m`: instantiated at its only use in the closure, CheckCM
        return 'st'
    raise KeyError('monad %s' % str(m)[:80])

def app(name, *xs):
    return ('app', ('const', name), list(xs))

def bind(G, a, cx):        # Bind.bind m inst α β x f
    k = monad(G, a[0])
    if k == 'opt':
        return G.option_bind(a[4], a[5], cx)
    return app({'exc': 'CL_Except_bind', 'st': 'CL_StateT_bind', 'fueled': 'CL_FueledM_bind', 'pair': 'CL_PairM_bind'}[k], G.t(a[4], cx), G.t(a[5], cx))

def pure(G, a, cx):        # Pure.pure f inst α x
    k = monad(G, a[0])
    return app({'opt': 'SOME', 'exc': 'CL_Except_ok', 'st': 'CL_StateT_pure', 'fueled': 'CL_FueledM_pure', 'pair': 'CL_PairM_pure'}[k], G.t(a[3], cx))

def throw(G, a, cx):       # MonadExcept.throw ε m inst α e
    k = monad(G, a[1])
    return app({'exc': 'CL_Except_error', 'st': 'CL_StateT_throw', 'fueled': 'CL_FueledM_throw', 'pair': 'CL_PairM_throw'}[k], G.t(a[4], cx))

def st_only(name, mpos, *idx):
    def f(G, a, cx):
        assert monad(G, a[mpos]) == 'st', a[mpos]
        xs = [G.t(a[i], cx) for i in idx]
        return app(name, *xs) if xs else ('const', name)
    return f

def by_monad(mpos, table, *idx):
    def f(G, a, cx):
        return app(table[monad(G, a[mpos])], *[G.t(a[i], cx) for i in idx])
    return f

def fmap(G, a, cx):        # Functor.map f inst α β g x
    assert monad(G, a[0]) == 'opt'
    return app('OPTION_MAP', G.t(a[4], cx), G.t(a[5], cx))

def guard(G, a, cx):       # guard f inst p dec
    assert monad(G, a[0]) == 'opt'
    return ('if', G.t(a[2], cx), app('SOME', ('const', '()')), ('const', 'NONE'))

def defaults(G, a, cx, start, stop, xs):   # optParam start := 0, stop := as.size
    assert a[start] == ['a', ['c', 'OfNat.ofNat'], ['c', 'Nat'], ['nat', '0'], ['a', ['c', 'instOfNatNat'], ['nat', '0']]], a[start]
    assert head(a[stop]) == 'Array.size' and a[stop][3] == a[xs], a[stop]

def arr_all(G, a, cx):     # Array.all α as p start stop
    defaults(G, a, cx, 3, 4, 1)
    return app('EVERY', G.t(a[2], cx), G.t(a[1], cx))

def arr_foldl(G, a, cx):   # Array.foldl α β f init as start stop
    defaults(G, a, cx, 5, 6, 4)
    return app('FOLDL', G.t(a[2], cx), G.t(a[3], cx), G.t(a[4], cx))

def arr_foldlM(G, a, cx):  # Array.foldlM α β m inst f init as start stop
    defaults(G, a, cx, 7, 8, 6)
    assert monad(G, a[2]) == 'exc'
    return app('CL_List_foldlM_exc', G.t(a[4], cx), G.t(a[5], cx), G.t(a[6], cx))

def ident(i):
    return lambda G, a, cx: G.t(a[i], cx)

def tostring(G, a, cx):    # ToString.toString α inst x
    return ('app', G.tostring_fn(a[1], cx), [G.t(a[2], cx)])

def empty(G, a, cx):       # EmptyCollection.emptyCollection α inst
    h = head(a[1])
    assert h in ('Std.HashMap.instEmptyCollection', 'Std.HashSet.instEmptyCollection'), h
    return ('const', 'FEMPTY')

def startswith(G, a, cx):  # String.startsWith ρ s pat inst
    assert a[0] == ['c', 'String'], a[0]
    return ('infix', '<<=', G.t(a[2], cx), G.t(a[1], cx))     # isPREFIX pat s

def getelem(G, a, cx):     # GetElem.getElem coll idx elem valid inst xs i h
    assert head(a[4]) in ('List.instGetElemNatLtLength', 'Array.instGetElemNatLtSize'), a[4]
    return app('EL', G.t(a[6], cx), G.t(a[5], cx))

def listsum(G, a, cx):     # List.sum α inst inst l
    assert a[0] == ['c', 'Nat']
    return app('SUM', G.t(a[3], cx))

CORE3 = {
    'Bind.bind': (6, bind), 'Pure.pure': (4, pure), 'MonadExcept.throw': (5, throw),
    'MonadState.get': (3, st_only('CL_StateT_get', 1)),
    'MonadState.modifyGet': (5, st_only('CL_StateT_modifyGet', 1, 4)),
    'modify': (4, st_only('CL_StateT_modify', 1, 3)),
    'Functor.map': (6, fmap), 'guard': (4, guard),
    'Except.ok': (3, fn('CL_Except_ok', 2)), 'Except.error': (3, fn('CL_Except_error', 2)),
    'Except.isOk': (3, fn('CL_Except_isOk', 2)), 'Except.map': (5, fn('CL_Except_map', 3, 4)),
    'List.mapM': (6, by_monad(0, {'opt': 'CL_List_mapM_opt', 'st': 'CL_List_mapM_st', 'exc': 'CL_List_mapM_exc'}, 4, 5)),
    'List.forM': (5, by_monad(0, {'exc': 'CL_List_forM_exc'}, 3, 4)),
    'List.filterMapM': (6, by_monad(0, {'opt': 'CL_List_filterMapM_opt'}, 4, 5)),
    'Array.foldlM': (9, arr_foldlM),
    'Array.all': (5, arr_all), 'Array.foldl': (7, arr_foldl),
    'Array.contains': (4, fn('MEM', 3, 2)), 'Array.emptyWithCapacity': (2, lambda G, a, cx: ('list', [])),
    'Array.map': (4, fn('MAP', 2, 3)), 'Array.push': (3, fn('SNOC', 2, 1)),
    'Array.range': (1, fn('COUNT_LIST', 0)), 'Array.replicate': (3, fn('REPLICATE', 1, 2)),
    'Array.set!': (4, fn('LUPDATE', 3, 2, 1)),
    'Array.toList': (2, ident(1)), 'List.toArray': (2, ident(1)),
    'GetElem.getElem': (8, getelem),
    'Bool.not': (1, lambda G, a, cx: ('not', G.t(a[0], cx))),
    'Char.ofNat': (1, fn('CL_Char_ofNat', 0)),
    'Char.toString': (1, lambda G, a, cx: ('list', [G.t(a[0], cx)])),
    'Char.toUpper': (1, fn('CL_Char_toUpper', 0)),
    'Char.val': (1, lambda G, a, cx: ('annot', app('n2w', app('CL_Char_toNat', G.t(a[0], cx))), 'word32')),
    'UInt32.toNat': (1, fn('w2n', 0)),
    'Lean.isIdFirst': (1, fn('CL_Lean_isIdFirst', 0)), 'Lean.isIdRest': (1, fn('CL_Lean_isIdRest', 0)),
    'List.any': (3, fn('EXISTS', 2, 1)), 'List.eraseDups': (3, fn('CL_List_eraseDups', 2)),
    'List.filter': (3, fn('FILTER', 1, 2)), 'List.filterMap': (4, fn('CL_List_filterMap', 2, 3)),
    'List.findIdx?': (3, fn('CL_List_findIdxQ', 1, 2)), 'List.findSome?': (4, fn('CL_List_findSomeQ', 2, 3)),
    'List.flatMap': (4, lambda G, a, cx: app('FLAT', app('MAP', G.t(a[2], cx), G.t(a[3], cx)))),
    'List.flatten': (2, fn('FLAT', 1)),
    'List.getLast?': (2, fn('CL_List_getLastQ', 1)), 'List.head?': (2, fn('CL_List_headQ', 1)),
    'List.headD': (3, fn('CL_List_headD', 1, 2)), 'List.mapIdx': (4, fn('MAPi', 2, 3)),
    'List.replicate': (3, fn('REPLICATE', 1, 2)), 'List.sum': (4, listsum),
    'List.zipIdx': (3, fn('CL_List_zipIdx', 1, 2)),
    'Option.bind': (4, lambda G, a, cx: G.option_bind(a[2], a[3], cx)),
    'Option.getD': (3, fn('CL_Option_getD', 1, 2)), 'Option.isNone': (2, fn('IS_NONE', 1)),
    'Std.HashMap.getD': (7, fn('CL_HashMap_getD', 4, 5, 6)),
    'Std.HashMap.isEmpty': (5, lambda G, a, cx: ('infix', '=', G.t(a[4], cx), ('const', 'FEMPTY'))),
    'Std.HashMap.size': (5, lambda G, a, cx: app('CARD', app('FDOM', G.t(a[4], cx)))),
    'Std.HashSet.contains': (5, lambda G, a, cx: ('infix', 'IN', G.t(a[4], cx), app('FDOM', G.t(a[3], cx)))),
    'Std.HashSet.insert': (5, lambda G, a, cx: ('infix', '|+', G.t(a[3], cx), ('tuple', [G.t(a[4], cx), ('const', '()')]))),
    'EmptyCollection.emptyCollection': (2, empty),
    'String.foldl': (4, fn('FOLDL', 1, 2, 3)), 'String.intercalate': (2, fn('CL_String_intercalate', 0, 1)),
    'String.length': (1, fn('LENGTH', 0)), 'String.ofList': (1, ident(0)), 'String.startsWith': (4, startswith),
    'Sum.inl': (3, fn('INL', 2)), 'Sum.inr': (3, fn('INR', 2)),
    'ToString.toString': (3, tostring),
    'Nat.toDigits': (2, fn('CL_Nat_toDigits', 0, 1)), 'Nat.log2': (1, fn('CL_Nat_log2', 0)),
    'PUnit.unit': (0, const('()')),
    'HAppend.hAppend': (6, by_type({'List': inf('++'), 'Array': inf('++'), 'String': inf('++')})),
    'LE.le': (4, by_type({'Nat': inf('<='), 'Int': inf('<='), 'UInt64': fn('word_ls', 2, 3), 'UInt32': fn('word_ls', 2, 3)})),
    'LT.lt': (4, by_type({'Nat': inf('<'), 'Int': inf('<'), 'UInt64': fn('word_lo', 2, 3), 'UInt32': fn('word_lo', 2, 3)})),
}
