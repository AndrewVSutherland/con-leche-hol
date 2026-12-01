#!/usr/bin/env python3
"""Translate declarations of the repo's e2e tests (tests/e2e/*.ndjson, lean4export 3.1.0, kernel terms)
into Fragment `Decl` values (Lean source, short constructors defined in Eval.lean).
usage: ndjson2fx.py E2EDIR OUT.lean name1 name2 ...   (names without .ndjson)
Only what the Fragment syntax expresses is translated: inductive blocks that are plain or nest through ONE container
instance (non-mutual); definitions/theorems/axioms whose terms use bvar/sort/const/app/lam/forallE/letE only.
Skipped declarations are reported on stderr."""
import json, sys, os

def load(path):
    names = {0: ""}; levels = {0: ("zero",)}; exprs = {}; decls = []
    for l in open(path):
        if not l.strip(): continue
        try: d = json.loads(l)
        except Exception: continue
        if "in" in d:
            if "str" in d:
                p = names[d["str"]["pre"]]; names[d["in"]] = (p + "." if p else "") + d["str"]["str"]
            else:
                p = names[d["num"]["pre"]]; names[d["in"]] = (p + "." if p else "") + str(d["num"]["i"])
        elif "il" in d:
            for k in ("succ", "param"):
                if k in d: levels[d["il"]] = (k, d[k])
            for k in ("max", "imax"):
                if k in d: levels[d["il"]] = (k, d[k][0], d[k][1])
        elif "ie" in d:
            exprs[d["ie"]] = d
        elif "meta" in d: pass
        else: decls.append(d)
    return names, levels, exprs, decls

class Unsup(Exception): pass

def idmemo(f):
    cache = {}
    def g(e, *a):
        k = (id(e),) + a
        if k not in cache: cache[k] = (f(e, *a), e)  # keep e alive so ids stay unique
        return cache[k][0]
    return g


class T:
    def __init__(s, path):
        s.names, s.levels, s.exprs, s.decls = load(path)
        s.memo = {}; s.sz = {}
    def lv(s, i):
        t = s.levels[i]
        if t[0] == "zero": return ("zero",)
        if t[0] == "succ": return ("succ", s.lv(t[1]))
        if t[0] == "param": return ("param", s.names[t[1]])
        return (t[0], s.lv(t[1]), s.lv(t[2]))
    def ex(s, i):
        if i in s.memo: return s.memo[i]
        d = s.exprs[i]
        if "bvar" in d: r = ("bvar", d["bvar"])
        elif "sort" in d: r = ("sort", s.lv(d["sort"]))
        elif "const" in d: r = ("const", s.names[d["const"]["name"]], tuple(s.lv(u) for u in d["const"]["us"]))
        elif "app" in d: r = ("app", s.ex(d["app"]["fn"]), s.ex(d["app"]["arg"]))
        elif "lam" in d: r = ("lam", s.ex(d["lam"]["type"]), s.ex(d["lam"]["body"]))
        elif "forallE" in d: r = ("pi", s.ex(d["forallE"]["type"]), s.ex(d["forallE"]["body"]))
        elif "letE" in d: r = ("letE", s.ex(d["letE"]["type"]), s.ex(d["letE"]["value"]), s.ex(d["letE"]["body"]))
        else: raise Unsup(next(k for k in d if k != "ie"))
        sz = 1 + sum(s.sz[id(x)] for x in subs(r)) if r[0] in ("app", "lam", "pi", "letE") else 1
        if sz > 400: raise Unsup("term too large")
        s.sz[id(r)] = sz
        s.memo[i] = r; return r

def subs(e):
    return [x for x in e[1:] if isinstance(x, tuple) and x and isinstance(x[0], str) and x[0] in
            ("bvar", "sort", "const", "app", "lam", "pi", "letE")]
@idmemo
def mentions(e, c):
    if e[0] == "const": return e[1] == c
    return any(mentions(x, c) for x in subs(e))
def spine(e):
    a = []
    while e[0] == "app": a.append(e[2]); e = e[1]
    return e, a[::-1]
def pis(e):
    ds = []
    while e[0] == "pi": ds.append(e[1]); e = e[2]
    return ds, e
@idmemo
def usesbelow(e, k, d=0):  # uses a bvar bound inside the outermost k binders-from-context (index < d+k, >= d)
    t = e[0]
    if t == "bvar": return d <= e[1] < d + k
    if t in ("sort", "const"): return False
    if t == "app": return usesbelow(e[1], k, d) or usesbelow(e[2], k, d)
    if t in ("lam", "pi"): return usesbelow(e[1], k, d) or usesbelow(e[2], k, d + 1)
    return usesbelow(e[1], k, d) or usesbelow(e[2], k, d) or usesbelow(e[3], k, d + 1)
def unlift(e, k):
    @idmemo
    def go(e, d):
        t = e[0]
        if t == "bvar": return ("bvar", e[1] - k) if e[1] >= d else e
        if t in ("sort", "const"): return e
        if t == "app": return ("app", go(e[1], d), go(e[2], d))
        if t in ("lam", "pi"): return (t, go(e[1], d), go(e[2], d + 1))
        return ("letE", go(e[1], d), go(e[2], d), go(e[3], d + 1))
    return go(e, 0)

def base_of(tr, ind, ctors_info, recs):
    I = tr.names[ind["name"]]; nP = ind["numParams"]; nI = ind["numIndices"]
    ty = tr.ex(ind["type"]); ds, res = pis(ty)
    if res[0] != "sort" or len(ds) != nP + nI: raise Unsup("type former shape")
    params = ds[:nP]; indices = ds[nP:]
    ctors = []; nest = None
    for cn in ind["ctors"]:
        c = ctors_info[cn]
        cds, cres = pis(tr.ex(c["type"]))
        nf = c["numFields"]
        if len(cds) != nP + nf: raise Unsup("ctor telescope")
        fields = []
        for k in range(nf):
            dom = cds[nP + k]
            tele, tail = pis(dom)
            h, args = spine(tail)
            if h[0] == "const" and h[1] == I:
                if len(args) != nP + nI: raise Unsup("rec arity")
                for j in range(nP):
                    if args[j] != ("bvar", len(tele) + k + nP - 1 - j): raise Unsup("rec params differ")
                fields.append(("reflexive", tele[::-1], args[nP:]))
            elif mentions(dom, I):
                if tele or h[0] != "const": raise Unsup("container shape")
                p = None
                for j, a in enumerate(args):
                    hh, aa = spine(a)
                    if hh[0] == "const" and hh[1] == I:
                        if p is not None: raise Unsup("two nested args")
                        p = j; occ = aa
                    elif mentions(a, I): raise Unsup("deep nesting")
                if p is None or len(occ) != nP + nI: raise Unsup("occ")
                rest = args[:p] + args[p + 1:]
                if any(usesbelow(a, k) for a in rest + occ[nP:]): raise Unsup("container args use fields")
                info = (h[1], h[2], tuple(unlift(a, k) for a in rest), p, tuple(unlift(a, k) for a in occ[nP:]))
                if nest is not None and nest != info: raise Unsup("different classes")
                nest = info
                fields.append(("container",))
            else:
                fields.append(("ordinary", dom))
        ch, cargs = spine(cres)
        if len(cargs) != nP + nI: raise Unsup("ctor result")
        ctors.append(dict(name=tr.names[cn], fields=fields[::-1], idx=cargs[nP:]))
    if not recs: raise Unsup('no recursor')
    rec = recs[0]
    lp = [tr.names[x] for x in ind["levelParams"]]
    rlp = [tr.names[x] for x in rec["levelParams"]]
    large = len(rlp) > len(lp)
    b = dict(name=I, lparams=lp, params=params[::-1], indices=indices[::-1], sort=res[1], ctors=ctors,
             recName=tr.names[rec["name"]], large=large, elim=rlp[0] if large else "u")
    return b, nest, (tr.names[recs[1]["name"]] if len(recs) > 1 else None)

def lvs(l):
    if l[0] == "zero": return "lz"
    if l[0] == "param": return f'(lp "{l[1]}")'
    if l[0] == "succ": return f"(ls {lvs(l[1])})"
    return f"({'lmx' if l[0]=='max' else 'lim'} {lvs(l[1])} {lvs(l[2])})"
def lst(f, xs): return "[" + ", ".join(f(x) for x in xs) + "]"
@idmemo
def exs(e):
    t = e[0]
    if t == "bvar": return f"(bv {e[1]})"
    if t == "sort": return f"(sr {lvs(e[1])})"
    if t == "const": return f'(cs "{e[1]}" {lst(lvs, e[2])})'
    if t == "app": return f"(ap {exs(e[1])} {exs(e[2])})"
    if t == "lam": return f"(lm {exs(e[1])} {exs(e[2])})"
    if t == "pi": return f"(pp {exs(e[1])} {exs(e[2])})"
    return f"(lt {exs(e[1])} {exs(e[2])} {exs(e[3])})"
def fds(f):
    if f[0] == "ordinary": return f"(Field.ordinary {exs(f[1])})"
    if f[0] == "reflexive": return f"(Field.reflexive {lst(exs, f[1])} {lst(exs, f[2])})"
    return "Field.container"
def ibs(b):
    cs = lst(lambda c: f'⟨"{c["name"]}", {lst(fds, c["fields"])}, {lst(exs, c["idx"])}⟩', b["ctors"])
    return (f'⟨"{b["name"]}", {lst(lambda x: chr(34)+x+chr(34), b["lparams"])}, {lst(exs, b["params"])}, {lst(exs, b["indices"])}, '
            f'{lvs(b["sort"])}, {cs}, "{b["recName"]}", {str(b["large"]).lower()}, "{b["elim"]}"⟩')

def featkey(b, nest):
    return (len(b['params']), len(b['indices']), len(b['ctors']), tuple(sorted(set(x[0] for c in b['ctors'] for x in c['fields']))),
            nest is not None and (nest[3], len(nest[2]), len(nest[4])), b['large'])

def translate_file(path, report):
    tr = T(path); out = []; bases = {}
    for d in tr.decls:
        k = next(iter(d))
        try:
            if k == "inductive":
                v = d[k]
                if len(v["types"]) != 1: raise Unsup("mutual")
                ctors = {c["name"]: c for c in v["ctors"]}
                b, nest, aux = base_of(tr, v["types"][0], ctors, v["recs"])
                nst = "none"
                if nest:
                    K, ls, args, p, idx = nest
                    if K not in bases: raise Unsup("container not an earlier translated block")
                    nst = f'(some ⟨{ibs(bases[K])}, {lst(lvs, ls)}, {lst(exs, args)}, {p}, {lst(exs, idx)}, "{aux}"⟩)'
                bases[b["name"]] = b
                out.append((b["name"], f"Decl.ind ⟨{ibs(b)}, {nst}⟩", "ind", featkey(b, nest)))
            elif k in ("def", "thm", "axiom", "opaque"):
                v = d[k]; n = tr.names[v["name"]]
                lp = lst(lambda x: '"' + tr.names[x] + '"', v["levelParams"])
                ty = exs(tr.ex(v["type"]))
                if k == "def": out.append((n, f'Decl.defn "{n}" ⟨{lp}, {ty}, .defn {exs(tr.ex(v["value"]))}⟩', "defn", None))
                elif k == "thm": out.append((n, f'Decl.thm "{n}" ⟨{lp}, {ty}, .assumed⟩ {exs(tr.ex(v["value"]))}', "thm", None))
                else: out.append((n, f'Decl.hole "{n}" {lp} {ty}', "hole", None))
        except (Unsup, KeyError, RecursionError, IndexError) as e:
            report.append(f"{os.path.basename(path)}: skip {k} ({e})")
    return out

WANTED = ["Nat", "List", "Eq", "And", "Acc", "Option", "Or", "Prod", "PUnit", "False", "Exists", "Tree", "HEq", "Nat.le", "Vec", "Sum"]
EXCLUDE_FILES = ("ind_mutual", "corner_mutual")

def main(d, outp, maxsize=400000):
    rep = []; cands = []   # (textlen, file, idx, kind-key)
    perfile = {}
    for f in sorted(os.listdir(d)):
        if not f.endswith(".ndjson") or os.path.getsize(os.path.join(d, f)) > maxsize: continue
        out = translate_file(os.path.join(d, f), rep)
        out = [o for o in out if len(o[1]) < 6000]
        perfile[f[:-7]] = out
    picks = []; seen = set(); chosen = set()
    def add(f, i, why):
        if (f, i) in chosen: return
        chosen.add((f, i)); picks.append((f, i, why))
    # (1) named blocks (smallest file with that name)
    for w in WANTED:
        best = None
        for f, out in perfile.items():
            for i, o in enumerate(out):
                if o[2] == "ind" and o[0] == w:
                    sz = sum(len(x[1]) for x in out[:i + 1])
                    if best is None or sz < best[0]: best = (sz, f, i)
        if best: add(best[1], best[2], "named " + w)
    # (2) one smallest block per feature key
    bykey = {}
    for f, out in perfile.items():
        for i, o in enumerate(out):
            if o[2] == "ind":
                sz = len(o[1])
                if o[3] not in bykey or sz < bykey[o[3]][0]: bykey[o[3]] = (sz, f, i)
    for k, (sz, f, i) in sorted(bykey.items(), key=lambda x: str(x[0])): add(f, i, "feature " + str(k))
    # (3) a few definitions and theorems with their dependencies
    for kind in ("defn", "thm"):
        c = sorted(((len(o[1]), f, i) for f, out in perfile.items() for i, o in enumerate(out) if o[2] == kind and len(o[1]) < 1500))
        for sz, f, i in c[:4]: add(f, i, kind)
    lines = ["-- generated by ndjson2fx.py from tests/e2e (see docs/EVAL_REPORT.md); concatenated after Head.lean", "namespace Fixtures", ""]
    reg = []; n = 0
    for f, i, why in picks:
        out = perfile[f]; top = out[i]
        deps = [o for o in out[:i] if ('"' + o[0] + '"') in top[1] and o[0] != top[0]]
        # one more level of dependencies
        deps2 = [o for o in out[:i] if o not in deps and any(('"' + o[0] + '"') in x[1] for x in deps) and o[0] != top[0]]
        decls = deps2 + deps + [top]
        n += 1; ident = f"fx{n}"
        lines.append(f"/-- tests/e2e/{f}.ndjson (src/{f}.lean), `{top[0]}` ({why}) with its dependencies -/")
        lines.append(f"def {ident} : List Decl := [")
        lines.append(",\n".join("  " + o[1] for o in decls))
        lines.append("]")
        reg.append((f"{f}::{top[0]}", ident, why))
    lines.append("def all : List (String × List Decl) := [" + ", ".join(f'("{a}", {b})' for a, b, _ in reg) + "]")
    lines.append("end Fixtures")
    open(outp, "w").write("\n".join(lines) + "\n")
    open(outp[:-5] + ".why", "w").write("\n".join(f"{a}\t{c}" for a, b, c in reg) + "\n")
    print(len(reg), "fixtures")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
