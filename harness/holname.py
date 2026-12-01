#!/usr/bin/env python3
"""Lean name -> HOL name (same for HOL4 and Isabelle).  Usage: holname.py Fragment.Expr.piDom?  |  holname.py --table
Rule: drop leading `Fragment.` / `_root_.`; `.` -> `_`; `?` -> `Q`; subscript digits -> digits; Greek -> ASCII name; keep `'`."""
import sys, json, re
SUB = {'₀':'0','₁':'1','₂':'2','₃':'3','₄':'4','₅':'5','₆':'6','₇':'7','₈':'8','₉':'9','ℓ':'ell','ψ':'psi','φ':'phi','ρ':'rho','ι':'iota','κ':'kappa','Φ':'Phi','Θ':'Theta','α':'alpha','β':'beta','Δ':'Delta','Γ':'Gamma','γ':'gamma','δ':'delta','σ':'sigma','τ':'tau','θ':'theta','μ':'mu','ω':'omega','π':'pi','Σ':'Sigma','Π':'Pi','Ψ':'Psi','Ω':'Omega','χ':'chi','ξ':'xi','η':'eta','ε':'eps','ν':'nu','ζ':'zeta','?':'Q','!':'B','«':'','»':''}
def holname(n):
    for p in ('_root_.', 'Fragment.'):
        if n.startswith(p): n = n[len(p):]
    n = ''.join(SUB.get(c, c) for c in n).replace('.', '_')
    return n
def clname(n):
    """T2/T3 (namespace ConLeche): `CL_` + the name without `ConLeche.`; same character rule."""
    for p in ('_root_.', 'ConLeche.'):
        if n.startswith(p): n = n[len(p):]
    return 'CL_' + ''.join(SUB.get(c, c) for c in n).replace('.', '_')
def theory(path, trusted=False):
    """ConLeche/A/B/C.lean -> CL_A_B_C (CLT_A_B_C for the trusted part)."""
    assert path.startswith('ConLeche/') and path.endswith('.lean')
    return ('CLT_' if trusted else 'CL_') + path[9:-5].replace('/', '_')
def cltable(jsonl):
    """Lean name -> HOL name for a ConLeche closure; a collision is resolved by writing the last `.` of the
    name with more components as `__`."""
    ds = [json.loads(l) for l in open(jsonl)]
    names = sorted(d['name'] for d in ds)
    out, used = {}, {}
    for n in sorted(names, key=lambda x: (x.count('.'), x)):
        h = clname(n)
        if h in used:
            i = n.rindex('.')
            h = clname(n[:i]) + '__' + clname(n[i + 1:])[3:]
            assert h not in used, n
        used[h] = n; out[n] = h
    return ds, out
EXTRA_S = {'ConLeche.Level.byCases'}  # needed by the statement, missing from the given closure
if __name__ == '__main__':
    if sys.argv[1:2] == ['--cltable']:   # holname.py --cltable /root/graph/T2.jsonl
        ds, tab = cltable(sys.argv[2])
        for d in ds:
            k = 'R' if d['is_root'] else 'S' if (d['in_statement'] or d['name'] in EXTRA_S) else 'P'
            print('\t'.join([d['name'], tab[d['name']], d['kind'], k, theory(d['file'])[3:], str(d['line_start'])]))
    elif sys.argv[1:] == ['--table']:
        for l in open('/root/graph/T1.jsonl'):
            d = json.loads(l)
            print('\t'.join([d['name'], holname(d['name']), d['kind'], 'S' if d['in_statement'] else 'P', d['file'].split('/')[-1][:-5], str(d['line_start'])]))
    else:
        for a in sys.argv[1:]: print(holname(a))
