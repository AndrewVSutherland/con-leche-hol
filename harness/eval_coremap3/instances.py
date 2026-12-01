#!/usr/bin/env python3
"""The instance arguments at which the checker uses the entries of coremap3.py that take a class instance (from harness/t3/export.jsonl, the
elaborated terms the generator reads; declarations frozen in T2 are skipped).  usage: python3 instances.py > INSTANCES_CHECKER.txt
Compare with golden/INSTANCES_PROBES.txt (the instances the probe expressions resolve to): the same instance constants, at other types."""
import json, os, collections
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..', '..')
decls = {}
for l in open(os.path.join(HERE, '..', 't3', 'export.jsonl')):
    r = json.loads(l)
    if 'name' in r:
        decls[r['name']] = r
t2 = set(l.split('\t')[0] for l in open(os.path.join(ROOT, 'docs/check_t2/pairing.tsv')))
def short(x):
    if isinstance(x, list):
        if x[0] == 'c': return x[1].replace('ConLeche.', '')
        if x[0] == 'a': return '(' + ' '.join(short(y) for y in x[1:]) + ')'
        if x[0] == 'v': return '$' + x[2].split('.')[0]
        if x[0] == 'nat': return x[1]
        if x[0] == 'str': return json.dumps(x[1])
        if x[0] == 'sort': return 'Sort'
        if x[0] == 'lam': return '(fun %s => %s)' % (x[2].split('.')[0], short(x[4]))
        return x[0] + '..'
    return str(x)
# positions of the instance arguments
INST = {'LE.le': (1,), 'LT.lt': (1,), 'HAppend.hAppend': (3,), 'Bind.bind': (1,), 'Pure.pure': (1,), 'MonadExcept.throw': (2,), 'MonadState.get': (2,),
        'MonadState.modifyGet': (2,), 'modify': (2,), 'Functor.map': (1,), 'guard': (1,), 'List.mapM': (1,), 'List.forM': (1,), 'List.filterMapM': (1,),
        'Array.foldlM': (3,), 'List.sum': (1, 2), 'Array.contains': (1,), 'List.eraseDups': (1,), 'Std.HashMap.getD': (2, 3), 'Std.HashMap.size': (2, 3),
        'Std.HashMap.isEmpty': (2, 3), 'Std.HashSet.contains': (1, 2), 'Std.HashSet.insert': (1, 2), 'String.startsWith': (3,), 'GetElem.getElem': (4,),
        'EmptyCollection.emptyCollection': (1,), 'ToString.toString': (1,)}
cnt = collections.Counter()
generic = {n for n, d in decls.items() if d['kind'] == 'def' and any(p['kind'] in ('inst:Monad', 'inst:MonadExceptOf') for p in d.get('params', []))}
gcalls = collections.Counter()
def walk(j, nm):
    if not isinstance(j, list) or not j:
        return
    if j[0] == 'a' and j[1][0] == 'c':
        n, a = j[1][1], j[2:]
        if n in INST and len(a) > max(INST[n]):
            cnt[(n, ' | '.join(short(a[k]) for k in INST[n]))] += 1
        if n in generic and nm not in generic:
            ia = [short(a[i]) for i, p in enumerate(decls[n]['params']) if i < len(a) and p['kind'].startswith('inst:Monad')]
            gcalls[' | '.join(ia)] += 1
    for x in j[1:]:
        walk(x, nm)
for d in decls.values():
    if d['kind'] in ('def', 'theorem') and d['name'] not in t2:
        walk(d.get('eqn') or d.get('value') or d.get('type'), d['name'])
print('# occurrences\tLean constant\tinstance argument(s)')
for (n, k), c in sorted(cnt.items()):
    print('%d\t%s\t%s' % (c, n, k))
print('# the %d definitions generic in the monad ({m} [Monad m] [MonadExceptOf CheckError m]): instance arguments at their call sites outside these definitions' % len(generic))
for k, c in sorted(gcalls.items()):
    print('%d\t(call of a monad-generic definition)\t%s' % (c, k))
