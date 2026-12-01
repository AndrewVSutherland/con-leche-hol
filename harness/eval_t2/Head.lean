import ConLeche
import ConLeche.Model.Env.Laws
import ConLeche.Semantics.Tower.TowerKit
import ConLeche.Term.Subst
import ConLeche.Verify.Denote.Pinned
import ConLeche.Verify.EnvPreds
open ConLeche
/-! Lean side of the T2 evaluation harness: S-expression printers (inputs and results share one grammar, read back by
    eval.sml) and the case builders.  Grammar: numbers, `T`/`F`, strings `"abc"` (or `(s 97 ..)` for non-printable code points),
    lists `[a b]`, `none`/`(some a)`, `(pair a b)`, constructors `(ctor args)` / bare `ctor` (HOL name minus `CL_<Type>_`),
    structures `(rec f1 f2 ..)`, `@E12` = pooled Expr, `@V3` = pooled Env, function arguments `(envfind @V3)`, `(tbl [(pair k v)] d)`. -/

structure Pool where
  ex : Std.HashMap Expr Nat := {}
  exs : Array Expr := #[]
  ev : Array Env := #[]

class Sx (α : Type) where sx : Pool → α → String
export Sx (sx)

def par (xs : List String) : String := "(" ++ " ".intercalate xs ++ ")"
def lst (xs : List String) : String := "[" ++ " ".intercalate xs ++ "]"
def qstr (s : String) : String :=
  if s.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127) then
    "\"" ++ (s.toList.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else c.toString).foldl (· ++ ·) "" ++ "\""
  else par ("s" :: s.toList.map (fun c => toString c.toNat))

instance : Sx Nat := ⟨fun _ n => toString n⟩
instance : Sx Int := ⟨fun _ n => toString n⟩
instance : Sx Bool := ⟨fun _ b => if b then "T" else "F"⟩
instance : Sx UInt64 := ⟨fun _ n => toString n.toNat⟩
instance : Sx UInt32 := ⟨fun _ n => toString n.toNat⟩
instance : Sx String := ⟨fun _ s => qstr s⟩
instance : Sx Char := ⟨fun _ c => par ["c", toString c.toNat]⟩
instance : Sx (List Char) := ⟨fun _ s => qstr (String.ofList s)⟩
instance (priority := low) {α} [Sx α] : Sx (List α) := ⟨fun p l => lst (l.map (sx p))⟩
instance {α} [Sx α] : Sx (Option α) := ⟨fun p o => match o with | none => "none" | some a => par ["some", sx p a]⟩
instance {α β} [Sx α] [Sx β] : Sx (α × β) := ⟨fun p x => par ["pair", sx p x.1, sx p x.2]⟩

def sxName : Name → String
  | .anonymous => "anonymous"
  | .str p s => par ["str", sxName p, qstr s]
  | .num p n => par ["num", sxName p, toString n]
instance : Sx Name := ⟨fun _ n => sxName n⟩
def sxLevel : Level → String
  | .zero => "zero"
  | .succ u => par ["succ", sxLevel u]
  | .max u v => par ["max", sxLevel u, sxLevel v]
  | .imax u v => par ["imax", sxLevel u, sxLevel v]
  | .param n => par ["param", sxName n]
instance : Sx Level := ⟨fun _ n => sxLevel n⟩
instance : Sx Literal := ⟨fun _ l => match l with
  | .natVal n => par ["natVal", toString n] | .strVal s => par ["strVal", qstr s]⟩

def sxExprRaw (p : Pool) (sxE : Expr → String) : Expr → String
  | .bvar i => par ["bvar", toString i]
  | .fvar i t => par ["fvar", toString i, sxE t]
  | .sort u => par ["sort", sxLevel u]
  | .const n us => par ["const", sxName n, lst (us.map sxLevel)]
  | .app f a => par ["app", sxE f, sxE a]
  | .lam t b => par ["lam", sxE t, sxE b]
  | .forallE t b => par ["forallE", sxE t, sxE b]
  | .letE t v b => par ["letE", sxE t, sxE v, sxE b]
  | .lit (.natVal n) => par ["lit", par ["natVal", toString n]]
  | .lit (.strVal s) => par ["lit", par ["strVal", qstr s]]
  | .proj s i e => par ["proj", sxName s, toString i, sxE e]
partial def sxE (p : Pool) (e : Expr) : String :=
  match p.ex.get? e with
  | some i => "@E" ++ toString i
  | none => sxExprRaw p (sxE p) e
instance : Sx Expr := ⟨sxE⟩
def sxEntry (p : Pool) (e : Expr) : String := sxExprRaw p (sxE p) e

instance : Sx ReducibilityHint := ⟨fun _ h => match h with
  | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => par ["regular", toString n]⟩
instance : Sx IndCaps := ⟨fun p c => par ["rec", sx p c.eta, sx p c.all, sx p c.nparams, sx p c.nIdx, sx p c.ctors, sx p c.neverZero]⟩
instance : Sx ConstantVal := ⟨fun p c => par ["rec", sx p c.name, sx p c.levelParams, sx p c.type]⟩
instance : Sx RecRuleFire := ⟨fun p f => match f with
  | .plain => "plain" | .nested ls es => par ["nested", sx p ls, sx p es] | .levels ls => par ["levels", sx p ls]⟩
instance : Sx RecRule := ⟨fun p r => par ["rec", sx p r.ctor, sx p r.nfields, sx p r.fire, sx p r.rhs]⟩
instance : Sx ProjTable := ⟨fun p t => par ["rec", sx p t.structName, sx p t.levelParams, sx p t.numParams, sx p t.ctor, sx p t.numFields, sx p t.bodies.toList]⟩
instance : Sx ProjEntry := ⟨fun p t => par ["rec", sx p t.structName, sx p t.idx, sx p t.levelParams, sx p t.numParams, sx p t.ctor, sx p t.numFields, sx p t.body]⟩
instance : Sx ConstantInfo := ⟨fun p c => match c with
  | .axiomInfo v => par ["axiomInfo", sx p v]
  | .defnInfo v e h => par ["defnInfo", sx p v, sx p e, sx p h]
  | .thmInfo v => par ["thmInfo", sx p v]
  | .indInfo v c => par ["indInfo", sx p v, sx p c]
  | .ctorInfo v a b n => par ["ctorInfo", sx p v, sx p a, sx p b, sx p n]
  | .recInfo v a b k rs => par ["recInfo", sx p v, sx p a, sx p b, sx p k, sx p rs]⟩
def sxEnvRaw (p : Pool) (e : Env) : String := par ["rec", sx p e.consts, sx p e.tables]
def envEq (a b : Env) : Bool := a.consts.length == b.consts.length && a.tables.length == b.tables.length &&
  decide (a.consts = b.consts) && decide (a.tables = b.tables)
instance : Sx Env := ⟨fun p e => match p.ev.findIdx? (envEq e) with
  | some i => "@V" ++ toString i | none => sxEnvRaw p e⟩
instance : Sx PropWhen := ⟨fun p w => match w with | .never => "never" | .ifAllZero ps => par ["ifAllZero", sx p ps]⟩
instance : Sx Term.BConst := ⟨fun _ c => let s := toString (repr c); (s.splitOn ".").getLast!⟩
partial def sxTerm (p : Pool) : Term.Term → String
  | .bvar i => par ["bvar", toString i]
  | .sort u => par ["sort", toString u]
  | .const c us => par ["const", sx p c, sx p us]
  | .app f a => par ["app", sxTerm p f, sxTerm p a]
  | .lam t b => par ["lam", sxTerm p t, sxTerm p b]
  | .pi t b => par ["pi", sxTerm p t, sxTerm p b]
  | .letE v b => par ["letE", sxTerm p v, sxTerm p b]
  | .eqE a b => par ["eqE", sxTerm p a, sxTerm p b]
  | .fst e => par ["fst", sxTerm p e]
  | .snd e => par ["snd", sxTerm p e]
  | .prf => "prf"
instance : Sx Term.Term := ⟨sxTerm⟩

/-- function arguments: the data the HOL side rebuilds the closure from -/
structure EnvFind where e : Env
structure EnvTable where e : Env
structure EnvProj where e : Env
structure NatTbl where (kvs : List (Name × Nat)) (d : Nat)
  deriving Inhabited
def EnvFind.fn (x : EnvFind) : Name → Option ConstantInfo := x.e.find?
def EnvTable.fn (x : EnvTable) : Name → Option ProjTable := x.e.findTable?
def EnvProj.fn (x : EnvProj) : Name → Nat → Option ProjEntry := x.e.findProj?
def NatTbl.fn (x : NatTbl) : Name → Nat := fun n => ((x.kvs.find? (·.1 == n)).map (·.2)).getD x.d
instance : Sx EnvFind := ⟨fun p x => par ["envfind", sx p x.e]⟩
instance : Sx EnvTable := ⟨fun p x => par ["envtable", sx p x.e]⟩
instance : Sx EnvProj := ⟨fun p x => par ["envproj", sx p x.e]⟩
instance : Sx NatTbl := ⟨fun p x => par ["tbl", sx p x.kvs, sx p x.d]⟩

/-- one golden line: HOL constant, argument S-expressions, expected result -/
structure Line where (fn : String) (args : List String) (res : String)
abbrev Lines := Array Line

def L0 {β} [Sx β] (p : Pool) (fn : String) (r : β) : Lines := #[⟨fn, [], sx p r⟩]
def L1 {α β} [Sx α] [Sx β] (p : Pool) (fn : String) (f : α → β) (xs : List α) : Lines :=
  xs.toArray.map fun a => ⟨fn, [sx p a], sx p (f a)⟩
def L2 {α β γ} [Sx α] [Sx β] [Sx γ] (p : Pool) (fn : String) (f : α → β → γ) (xs : List (α × β)) : Lines :=
  xs.toArray.map fun (a, b) => ⟨fn, [sx p a, sx p b], sx p (f a b)⟩
def L3 {α β γ δ} [Sx α] [Sx β] [Sx γ] [Sx δ] (p : Pool) (fn : String) (f : α → β → γ → δ) (xs : List (α × β × γ)) : Lines :=
  xs.toArray.map fun (a, b, c) => ⟨fn, [sx p a, sx p b, sx p c], sx p (f a b c)⟩
def L4 {α β γ δ ε} [Sx α] [Sx β] [Sx γ] [Sx δ] [Sx ε] (p : Pool) (fn : String) (f : α → β → γ → δ → ε) (xs : List (α × β × γ × δ)) : Lines :=
  xs.toArray.map fun (a, b, c, d) => ⟨fn, [sx p a, sx p b, sx p c, sx p d], sx p (f a b c d)⟩
def L5 {α β γ δ ε ζ} [Sx α] [Sx β] [Sx γ] [Sx δ] [Sx ε] [Sx ζ] (p : Pool) (fn : String) (f : α → β → γ → δ → ε → ζ) (xs : List (α × β × γ × δ × ε)) : Lines :=
  xs.toArray.map fun (a, b, c, d, e) => ⟨fn, [sx p a, sx p b, sx p c, sx p d, sx p e], sx p (f a b c d e)⟩

def cross {α β} (xs : List α) (ys : List β) : List (α × β) := xs.flatMap fun x => ys.map fun y => (x, y)
def cross3 {α β γ} (xs : List α) (ys : List β) (zs : List γ) : List (α × β × γ) := xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => (x, y, z)

def hn (s : String) : String := "CL_" ++ (s.replace "." "_").replace "?" "Q"
structure PwTbl where (kvs : List (Name × PropWhen)) (d : PropWhen)
def PwTbl.fn (x : PwTbl) : Name → PropWhen := fun n => ((x.kvs.find? (·.1 == n)).map (·.2)).getD x.d
instance : Sx PwTbl := ⟨fun p x => par ["pwtbl", sx p x.kvs, sx p x.d]⟩
/-- the pinned-constant interpreter used for Verify.denote: `n φ ↦ const nat [φ n]` -/
structure PinFn where (tag : Nat := 0)
def PinFn.fn (_ : PinFn) : Name → (Name → Nat) → Term.Term := fun n φ => .const .nat [φ n]
instance : Sx PinFn := ⟨fun _ _ => par ["pinfn"]⟩
def stridel {α} [Inhabited α] (xs : List α) (k : Nat) : List α :=
  let a := xs.toArray
  if a.size ≤ k then xs else (List.range k).map fun i => a[i * a.size / k]!

/-- a hash map printed as its association list sorted by the (fully expanded, pool-free) text of the key -/
instance {α β} [Sx α] [Sx β] [BEq α] [Hashable α] : Sx (Std.HashMap α β) :=
  ⟨fun p m => par ["map", lst ((m.toList.map fun (k, v) => (sx {} k, sx p k, sx p v)).toArray.qsort (fun a b => a.1 < b.1) |>.toList.map fun (_, k, v) => par ["pair", k, v])]⟩
structure EmptyMap where (u : Unit := ())
instance : Sx EmptyMap := ⟨fun _ _ => "emptymap"⟩

structure AddFn where (k : Nat)
def AddFn.fn (x : AddFn) : Nat → Nat := fun n => n + x.k
instance : Sx AddFn := ⟨fun _ x => par ["addfn", toString x.k]⟩

def L7 {α β γ δ ε ζ η θ} [Sx α] [Sx β] [Sx γ] [Sx δ] [Sx ε] [Sx ζ] [Sx η] [Sx θ] (p : Pool) (fn : String) (f : α → β → γ → δ → ε → ζ → η → θ) (xs : List (α × β × γ × δ × ε × ζ × η)) : Lines :=
  xs.toArray.map fun (a, b, c, d, e, g, h) => ⟨fn, [sx p a, sx p b, sx p c, sx p d, sx p e, sx p g, sx p h], sx p (f a b c d e g h)⟩

def L6 {α β γ δ ε ζ η} [Sx α] [Sx β] [Sx γ] [Sx δ] [Sx ε] [Sx ζ] [Sx η] (p : Pool) (fn : String) (f : α → β → γ → δ → ε → ζ → η) (xs : List (α × β × γ × δ × ε × ζ)) : Lines :=
  xs.toArray.map fun (a, b, c, d, e, g) => ⟨fn, [sx p a, sx p b, sx p c, sx p d, sx p e, sx p g], sx p (f a b c d e g)⟩
