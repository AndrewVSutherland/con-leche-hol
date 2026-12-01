import Fragment
/-! Lean side of the evaluation harness: printers (S-expressions for results, HOL4 syntax for inputs) and the case registry.
    Assembled by `regen.sh`:  Head.lean ++ Fixtures.lean ++ Main.lean. -/
open Fragment

-- short constructors used by the generated Fixtures.lean
abbrev bv := Expr.bvar
abbrev sr := Expr.sort
abbrev cs := Expr.const
abbrev ap := Expr.app
abbrev lm := Expr.lam
abbrev pp := Expr.pi
abbrev lt := Expr.letE
abbrev lz := Level.zero
abbrev ls := Level.succ
abbrev lp := Level.param
abbrev lmx := Level.max
abbrev lim := Level.imax

/-- results as S-expressions: constructors `(name args)` (nullary: `name`), structures `(rec fields)`, lists `[a b]`,
pairs `(pair a b)`, options `none`/`(some a)`, booleans `T`/`F`, strings `"s"`, numbers.  The HOL4 side prints the same grammar. -/
class Sx (α : Type) where sx : α → String
/-- inputs in HOL4 term syntax -/
class Hl (α : Type) where hl : α → String
export Sx (sx)
export Hl (hl)

def par (xs : List String) : String := "(" ++ " ".intercalate xs ++ ")"
def q (s : String) : String := "\"" ++ s ++ "\""

instance : Sx Nat := ⟨toString⟩
instance : Sx Bool := ⟨fun b => if b then "T" else "F"⟩
instance : Sx String := ⟨q⟩
instance {α} [Sx α] : Sx (List α) := ⟨fun l => "[" ++ " ".intercalate (l.map sx) ++ "]"⟩
instance {α} [Sx α] : Sx (Option α) := ⟨fun | none => "none" | some a => par ["some", sx a]⟩
instance {α β} [Sx α] [Sx β] : Sx (α × β) := ⟨fun p => par ["pair", sx p.1, sx p.2]⟩
instance : Hl Nat := ⟨toString⟩
instance : Hl Bool := ⟨fun b => if b then "T" else "F"⟩
instance : Hl String := ⟨q⟩
instance {α} [Hl α] : Hl (List α) := ⟨fun l => "[" ++ "; ".intercalate (l.map hl) ++ "]"⟩
instance {α} [Hl α] : Hl (Option α) := ⟨fun | none => "NONE" | some a => "(SOME " ++ hl a ++ ")"⟩
instance {α β} [Hl α] [Hl β] : Hl (α × β) := ⟨fun p => "(" ++ hl p.1 ++ ", " ++ hl p.2 ++ ")"⟩

def lvS : Level → String
  | .zero => "zero"
  | .succ l => par ["succ", lvS l]
  | .max a b => par ["max", lvS a, lvS b]
  | .imax a b => par ["imax", lvS a, lvS b]
  | .param n => par ["param", q n]
def lvH : Level → String
  | .zero => "Level_zero"
  | .succ l => par ["Level_succ", lvH l]
  | .max a b => par ["Level_max", lvH a, lvH b]
  | .imax a b => par ["Level_imax", lvH a, lvH b]
  | .param n => par ["Level_param", q n]
instance : Sx Level := ⟨lvS⟩
instance : Hl Level := ⟨lvH⟩

def exS : Expr → String
  | .bvar i => par ["bvar", sx i]
  | .sort l => par ["sort", sx l]
  | .const c ls => par ["const", q c, sx ls]
  | .app f a => par ["app", exS f, exS a]
  | .lam A b => par ["lam", exS A, exS b]
  | .pi A B => par ["pi", exS A, exS B]
  | .letE T v b => par ["letE", exS T, exS v, exS b]
def exH : Expr → String
  | .bvar i => par ["Expr_bvar", hl i]
  | .sort l => par ["Expr_sort", hl l]
  | .const c ls => par ["Expr_const", q c, hl ls]
  | .app f a => par ["Expr_app", exH f, exH a]
  | .lam A b => par ["Expr_lam", exH A, exH b]
  | .pi A B => par ["Expr_pi", exH A, exH B]
  | .letE T v b => par ["Expr_letE", exH T, exH v, exH b]
instance : Sx Expr := ⟨exS⟩
instance : Hl Expr := ⟨exH⟩

def fdS : Field → String
  | .ordinary A => par ["ordinary", sx A]
  | .reflexive t es => par ["reflexive", sx t, sx es]
  | .container => "container"
def fdH : Field → String
  | .ordinary A => par ["Field_ordinary", hl A]
  | .reflexive t es => par ["Field_reflexive", hl t, hl es]
  | .container => "Field_container"
instance : Sx Field := ⟨fdS⟩
instance : Hl Field := ⟨fdH⟩
def rec' (xs : List String) := par ("rec" :: xs)
def recH (xs : List (String × String)) := "<| " ++ "; ".intercalate (xs.map fun (a, b) => a ++ " := " ++ b) ++ " |>"
instance : Sx CtorSpec := ⟨fun c => rec' [sx c.name, sx c.fields, sx c.idx]⟩
instance : Hl CtorSpec := ⟨fun c => recH [("name", hl c.name), ("fields", hl c.fields), ("idx", hl c.idx)]⟩
instance : Sx IndBase := ⟨fun b => rec' [sx b.name, sx b.lparams, sx b.params, sx b.indices, sx b.sort, sx b.ctors, sx b.recName, sx b.large, sx b.elim]⟩
instance : Hl IndBase := ⟨fun b => recH [("name", hl b.name), ("lparams", hl b.lparams), ("params", hl b.params), ("indices", hl b.indices),
  ("sort", hl b.sort), ("ctors", hl b.ctors), ("recName", hl b.recName), ("large", hl b.large), ("elim", hl b.elim)]⟩
instance : Sx NestInfo := ⟨fun N => rec' [sx N.K, sx N.lsK, sx N.args, sx N.p, sx N.idx, sx N.aux]⟩
instance : Hl NestInfo := ⟨fun N => recH [("K", hl N.K), ("lsK", hl N.lsK), ("args", hl N.args), ("p", hl N.p), ("idx", hl N.idx), ("aux", hl N.aux)]⟩
instance : Sx IndSpec := ⟨fun S => rec' [sx S.toIndBase, sx S.nest]⟩
instance : Hl IndSpec := ⟨fun S => recH [("toIndBase", hl S.toIndBase), ("nest", hl S.nest)]⟩
instance : Sx RecRule := ⟨fun r => rec' [sx r.ctor, sx r.nfields, sx r.rhs, sx r.inst, sx r.k]⟩
instance : Hl RecRule := ⟨fun r => recH [("ctor", hl r.ctor), ("nfields", hl r.nfields), ("rhs", hl r.rhs), ("inst", hl r.inst), ("k", hl r.k)]⟩
def ckS : ConstKind → String
  | .defn v => par ["defn", sx v]
  | .induct a b c S => par ["induct", sx a, sx b, sx c, sx S]
  | .ctor I a b => par ["ctor", sx I, sx a, sx b]
  | .recursor a b c d rs => par ["recursor", sx a, sx b, sx c, sx d, sx rs]
  | .assumed => "assumed"
def ckH : ConstKind → String
  | .defn v => par ["ConstKind_defn", hl v]
  | .induct a b c S => par ["ConstKind_induct", hl a, hl b, hl c, hl S]
  | .ctor I a b => par ["ConstKind_ctor", hl I, hl a, hl b]
  | .recursor a b c d rs => par ["ConstKind_recursor", hl a, hl b, hl c, hl d, hl rs]
  | .assumed => "ConstKind_assumed"
instance : Sx ConstKind := ⟨ckS⟩
instance : Hl ConstKind := ⟨ckH⟩
instance : Sx ConstInfo := ⟨fun c => rec' [sx c.lparams, sx c.type, sx c.kind]⟩
instance : Hl ConstInfo := ⟨fun c => recH [("lparams", hl c.lparams), ("type", hl c.type), ("kind", hl c.kind)]⟩
instance : Sx Env := ⟨fun E => rec' [sx E.consts]⟩
instance : Hl Env := ⟨fun E => recH [("consts", hl E.consts)]⟩
def dcS : Decl → String
  | .defn c ci => par ["defn", sx c, sx ci]
  | .thm c ci p => par ["thm", sx c, sx ci, sx p]
  | .ind S => par ["ind", sx S]
  | .hole c ps T => par ["hole", sx c, sx ps, sx T]
def dcH : Decl → String
  | .defn c ci => par ["Decl_defn", hl c, hl ci]
  | .thm c ci p => par ["Decl_thm", hl c, hl ci, hl p]
  | .ind S => par ["Decl_ind", hl S]
  | .hole c ps T => par ["Decl_hole", hl c, hl ps, hl T]
instance : Sx Decl := ⟨dcS⟩
instance : Hl Decl := ⟨dcH⟩

/-- a pooled input: printed once in `pool.tsv`, referenced as `@name@` in call texts -/
structure P (α : Type) where
  name : String
  v : α
instance {α} : Hl (P α) := ⟨fun p => "@" ++ p.name ++ "@"⟩

structure St where
  cases : Array (String × String × String) := #[]   -- fn, HOL call text, expected S-expression
  pool : Array (String × String) := #[]
abbrev M := StateRefT St IO

def pool {α} [Hl α] (name : String) (v : α) : M (P α) := do
  modify fun s => { s with pool := s.pool.push (name, hl v) }
  return ⟨name, v⟩
def addCase (fn call res : String) : M Unit := modify fun s => { s with cases := s.cases.push (fn, call, res) }

/-- `Raw γ α`: the argument as printed (`γ`, maybe a pooled reference) and as Lean's function wants it (`α`) -/
class Raw (γ α : Type) where raw : γ → α
instance (priority := low) {α} : Raw α α := ⟨id⟩
instance {α} : Raw (P α) α := ⟨P.v⟩
export Raw (raw)

/-- one case: HOL function `fn` applied to the printed arguments; the expected value is Lean's result -/
def c0 {r} [Sx r] (fn : String) (x : r) : M Unit := addCase fn fn (sx x)
def c1 {γ a r} [Raw γ a] [Hl γ] [Sx r] (fn : String) (f : a → r) (x : γ) : M Unit :=
  addCase fn (par [fn, hl x]) (sx (f (raw x)))
def c2 {γ δ a b r} [Raw γ a] [Raw δ b] [Hl γ] [Hl δ] [Sx r] (fn : String) (f : a → b → r) (x : γ) (y : δ) : M Unit :=
  addCase fn (par [fn, hl x, hl y]) (sx (f (raw x) (raw y)))
def c3 {γ δ ε a b c r} [Raw γ a] [Raw δ b] [Raw ε c] [Hl γ] [Hl δ] [Hl ε] [Sx r] (fn : String) (f : a → b → c → r) (x : γ) (y : δ) (z : ε) : M Unit :=
  addCase fn (par [fn, hl x, hl y, hl z]) (sx (f (raw x) (raw y) (raw z)))
def c4 {γ δ ε ζ a b c d r} [Raw γ a] [Raw δ b] [Raw ε c] [Raw ζ d] [Hl γ] [Hl δ] [Hl ε] [Hl ζ] [Sx r] (fn : String) (f : a → b → c → d → r)
    (x : γ) (y : δ) (z : ε) (w : ζ) : M Unit :=
  addCase fn (par [fn, hl x, hl y, hl z, hl w]) (sx (f (raw x) (raw y) (raw z) (raw w)))
def c5 {γ δ ε ζ η a b c d e r} [Raw γ a] [Raw δ b] [Raw ε c] [Raw ζ d] [Raw η e] [Hl γ] [Hl δ] [Hl ε] [Hl ζ] [Hl η] [Sx r] (fn : String)
    (f : a → b → c → d → e → r) (x : γ) (y : δ) (z : ε) (w : ζ) (v : η) : M Unit :=
  addCase fn (par [fn, hl x, hl y, hl z, hl w, hl v]) (sx (f (raw x) (raw y) (raw z) (raw w) (raw v)))
def c6 {γ δ ε ζ η θ a b c d e g r} [Raw γ a] [Raw δ b] [Raw ε c] [Raw ζ d] [Raw η e] [Raw θ g] [Hl γ] [Hl δ] [Hl ε] [Hl ζ] [Hl η] [Hl θ] [Sx r]
    (fn : String) (f : a → b → c → d → e → g → r) (x : γ) (y : δ) (z : ε) (w : ζ) (v : η) (u : θ) : M Unit :=
  addCase fn (par [fn, hl x, hl y, hl z, hl w, hl v, hl u]) (sx (f (raw x) (raw y) (raw z) (raw w) (raw v) (raw u)))
/-- a case with an explicit HOL call text (higher-order arguments) -/
def cx {r} [Sx r] (fn : String) (call : String) (x : r) : M Unit := addCase fn call (sx x)
/-- a Prop-valued predicate decided in Lean -/
def cp (fn call : String) (p : Prop) [Decidable p] : M Unit := addCase fn call (sx (decide p))

/-- Lean-side deterministic pseudo-random numbers -/
def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
def rnd (s : Nat) (n : Nat) : Nat × Nat := let s' := lcg s; (s' / 65536 % n, s')
