open ConLeche ConLeche.Frontend ConLeche.Cached

/-! Fixtures.  REAL: the declarations of tests/e2e/*.ndjson, read by the checker's own parser (`parseBytes`), prepared with the
    checker's `preparePrelude` and folded with its `declStep` (so ConstantInfo/ProjTable values are the checker's).
    RANDOM: terms from a fixed LCG.  HAND: inputs for branches the tests do not reach (each tagged in prov.tsv). -/

def lcgNext (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
structure Rng where s : Nat
def Rng.next (r : Rng) (n : Nat) : Rng × Nat := let s := lcgNext r.s; (⟨s⟩, (s / 65536) % n)

/-- tree size capped: result ≤ cap iff the term has at most cap nodes (stops early: DAG towers) -/
partial def szGo : Expr → Nat → Nat
  | _, 0 => 0
  | .fvar _ t, n => szGo t (n - 1)
  | .app f a, n => szGo a (szGo f (n - 1))
  | .lam a b, n => szGo b (szGo a (n - 1))
  | .forallE a b, n => szGo b (szGo a (n - 1))
  | .letE a b c, n => szGo c (szGo b (szGo a (n - 1)))
  | .proj _ _ e, n => szGo e (n - 1)
  | _, n => n - 1
def szLe (e : Expr) (cap : Nat) : Bool := szGo e (cap + 1) > 0
partial def szOf (e : Expr) : Nat := Id.run do
  let mut c := 1
  while !szLe e c do c := c * 2
  let mut lo := 0; let mut hi := c
  while lo < hi do
    let m := (lo + hi) / 2
    if szLe e m then hi := m else lo := m + 1
  return lo

def declRoles : Declaration → List (String × Expr)
  | .axiomDecl v => [("type", v.type)]
  | .defnDecl v e _ => [("type", v.type), ("value", e)]
  | .thmDecl v e => [("type", v.type), ("value", e)]
  | .opaqueDecl v e => [("type", v.type), ("value", e)]
  | .indDecl b _ => b.flatMap fun
      | .recInfo v _ _ _ rs => ("type", v.type) :: rs.map (fun r => ("rule", r.rhs))
      | c => [("type", c.toConstantVal.type)]
  | .quotDecl _ v => [("type", v.type)]

def declName (d : Declaration) : String := match d.names with | n :: _ => toString n | [] => "?"

def foldEnv (ds : Array Declaration) : Env := Id.run do
  let mut st : Nat × FEnv := (0, mkFEnv Env.empty)
  for d in ds do
    match declStep .verified natOpPinSets maxNatSizeDefault none st d with
    | .ok st' => st := st'
    | .error _ => break
  return st.2.env

/-- constructor names of an expression's subterms (distinct) -/
partial def subterms (e : Expr) (acc : Std.HashSet Expr) : Std.HashSet Expr :=
  if acc.contains e then acc else
  let acc := acc.insert e
  match e with
  | .fvar _ t => subterms t acc
  | .app f a => subterms a (subterms f acc)
  | .lam a b | .forallE a b => subterms b (subterms a acc)
  | .letE a b c => subterms c (subterms b (subterms a acc))
  | .proj _ _ x => subterms x acc
  | _ => acc

structure Real where
  e : Expr
  src : String
  deriving Inhabited

def stride {α} [Inhabited α] (xs : Array α) (k : Nat) : List α :=
  if xs.size ≤ k then xs.toList else (List.range k).map fun i => xs[i * xs.size / k]!

/-- env files: structure-like / nat-literal / string-literal / eta / nested / unit-like fixtures -/
def envFiles : List String := ["prop_proj", "and_rec_def", "indexed_vec", "direct_fix_struct_proj", "ctor_sc_nat",
  "ctor_sc_struct_eta", "ctor_sc_unit_like", "eta_partial_ctor", "eta_prop_struct", "corner_punit_unit_eta",
  "direct_fix_nat", "corner_andpin_std", "direct_fix_term", "corner_nestind_f13_listrose", "direct_sum_option", "direct_idx_eq"]

structure Fx where
  es : Array Expr            -- the Expr pool (pool index = position)
  prov : Array String        -- provenance of each pool expr
  envs : Array (String × Env)
  envEs : List (Nat × Expr)  -- (env index, expr of that env's file)
  nFiles : Nat
  nDecls : Nat

def loadFile (f : String) : IO (Option (Array Declaration)) := do
  let b ← IO.FS.readBinFile f
  match parseBytes b with
  | .ok r => return some r.decls
  | .error _ => return none

def rconsts : List Name := [Name.str .anonymous "Nat", Name.str .anonymous "f", Name.str (Name.str .anonymous "A") "b", Name.num (Name.str .anonymous "x") 3]
abbrev G := StateM Rng
def nxt (n : Nat) : G Nat := modifyGet fun r => let (r', v) := r.next n; (v, r')
def genLG : G Level := do
  let k ← nxt 5
  let mut l : Level := .zero
  for _ in [0:k] do
    let c ← nxt 4
    l := match c with | 0 => .succ l | 1 => .max l (.param (Name.str .anonymous "u")) | 2 => .imax (.param (Name.str .anonymous "v")) l | _ => .succ (.succ l)
  return l
partial def genEG (fuel : Nat) : G Expr := do
  let c ← nxt (if fuel == 0 then 3 else 14)
  if fuel == 0 then
    if c == 0 then return .bvar (← nxt 5)
    else if c == 1 then return .sort (← genLG)
    else return .const rconsts[← nxt 4]! []
  else
    match c with
    | 0 => return .bvar (← nxt 6)
    | 1 => return .sort (← genLG)
    | 2 => let i ← nxt 4; let l ← genLG; return .const rconsts[i]! [l, .zero]
    | 3 | 4 | 5 => let f ← genEG (fuel - 1); let a ← genEG (fuel - 1); return .app f a
    | 6 | 7 => let f ← genEG (fuel - 1); let a ← genEG (fuel - 1); return .lam f a
    | 8 | 9 => let f ← genEG (fuel - 1); let a ← genEG (fuel - 1); return .forallE f a
    | 10 => let f ← genEG (fuel - 1); let a ← genEG (fuel - 1); let b ← genEG (fuel - 1); return .letE f a b
    | 11 => let i ← nxt 3; let t ← genEG 0; return .fvar i t
    | 12 => let i ← nxt 3; let x ← genEG (fuel - 1); let j ← nxt 4; return .proj rconsts[j]! i x
    | _ => let k ← nxt 3
           return .lit (if k == 0 then .natVal 7 else if k == 1 then .natVal 18446744073709551621 else .strVal "ab")
def genE (fuel : Nat) (rng : Rng) : Rng × Expr := let (e, r) := (genEG fuel).run rng; (r, e)

def mkFx (e2e : String) : IO Fx := do
  let pre ← match builtinPreludeE with | .ok p => pure p | .error _ => throw (IO.userError "prelude")
  let files := (← System.FilePath.readDir e2e).map (·.fileName) |>.filter (·.endsWith ".ndjson") |>.qsort (· < ·)
  let mut seen : Std.HashSet Expr := {}
  let mut small : Array Real := #[]
  let mut mid : Array Real := #[]
  let mut feat : Array Real := #[]
  let mut nd := 0
  let mut nf := 0
  for fn in files do
    match ← loadFile (e2e ++ "/" ++ fn) with
    | none => pure ()
    | some ds =>
      nf := nf + 1
      for d in ds do
        nd := nd + 1
        for (role, e) in declRoles d do
          if szLe e 300 && !seen.contains e then
            seen := seen.insert e
            let r : Real := ⟨e, s!"real {fn} {declName d} {role}"⟩
            if szLe e 60 then small := small.push r else mid := mid.push r
            let isF := match e with | .letE .. | .proj .. | .lit .. | .fvar .. => true | _ => false
            if isF then feat := feat.push r
  -- subterms of the small sample
  let smallS := stride small 70
  let midS := stride mid 25
  let mut subs : Array Real := #[]
  let mut seenS : Std.HashSet Expr := {}
  for r in smallS ++ midS do
    for s in (subterms r.e {}).toList do
      if !seenS.contains s && !(seen.contains s && false) then
        seenS := seenS.insert s
        subs := subs.push ⟨s, "real-subterm of " ++ r.src⟩
  let subsS := stride (subs.filter fun r => szLe r.e 40) 50
  let featS := stride feat 20
  -- random terms
  let mut rng : Rng := ⟨20260101⟩
  let mut rnd : Array Real := #[]
  for i in [0:60] do
    let (r, e) := genE (2 + i % 4) rng
    rng := r
    if !seen.contains e then
      seen := seen.insert e
      rnd := rnd.push ⟨e, s!"random LCG(20260101) #{i}"⟩
  -- hand-made
  let u := Level.param (.str .anonymous "u")
  let hand : List (Expr × String) := [
    (.bvar 40000, "hand: bvar beyond the 15-bit saturation (satSucc/bvarB)"),
    (.bvar 32767, "hand: bvar at satRange"), (.bvar 32766, "hand: bvar just below satRange"),
    (.lam (.sort .zero) (.bvar 32767), "hand: lam under saturated body (satPred 32767)"),
    (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 0)), "hand: closed lam chain (satPred 0 branch)"),
    (.fvar 40000 (.sort u), "hand: fvar beyond saturation"),
    (.lit (.natVal 0), "hand: lit 0"), (.lit (.natVal 18446744073709551615), "hand: lit 2^64-1 (below natHashWordBound)"),
    (.lit (.natVal 18446744073709551616), "hand: lit 2^64 (natBigHash branch)"), (.lit (.strVal ""), "hand: empty string literal"),
    (.lit (.strVal "αβ"), "hand: non-ASCII string literal"),
    (.const (.str .anonymous "Nat.succ") [], "hand: Nat.succ constant"),
    (.app (.const (.str (.str .anonymous "Nat") "succ") []) (.lit (.natVal 3)), "hand: Nat.succ applied to literal (isNatSuccApp)"),
    (.app (.app (.const (.str (.str .anonymous "Nat") "add") []) (.lit (.natVal 3))) (.lit (.natVal 4)), "hand: Nat.add 3 4"),
    (.proj (.str .anonymous "P") 0 (.bvar 0), "hand: proj of bvar"),
    (.letE (.sort .zero) (.bvar 3) (.bvar 0), "hand: let with loose value"),
    (.forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.sort (.imax u .zero))), "hand: pi telescope ending in sort"),
    (.const (.str .anonymous "c") [u, .succ u, .max u .zero, .imax .zero u], "hand: const with level params")]
  let handR : Array Real := hand.toArray.map fun (e, s) => ⟨e, s⟩
  let all : Array Real := (smallS ++ midS ++ subsS ++ featS).toArray ++ rnd ++ handR
  -- dedupe, keep order
  let mut seen2 : Std.HashSet Expr := {}
  let mut es : Array Real := #[]
  for r in all do
    if !seen2.contains r.e then seen2 := seen2.insert r.e; es := es.push r
  -- environments
  let mut envs : Array (String × Env) := #[]
  let mut envEs : List (Nat × Expr) := []
  for f in envFiles do
    match ← loadFile (e2e ++ "/" ++ f ++ ".ndjson") with
    | none => pure ()
    | some ds =>
      let env := foldEnv (preparePrelude pre ds)
      let ix := envs.size
      envs := envs.push (f, env)
      let own := ds.toList.flatMap (fun d => (declRoles d).map (·.2)) |>.filter (fun e => szLe e 150)
      let own := (own.toArray |>.qsort (fun a b => szOf a < szOf b)).toList.eraseDups
      let ownS := stride own.toArray 14
      envEs := envEs ++ ownS.map fun e => (ix, e)
  -- the env-paired expressions must be pool members: add them
  for (_, e) in envEs do
    if !seen2.contains e then seen2 := seen2.insert e; es := es.push ⟨e, "real (env-paired)"⟩
  return ⟨es.map (·.e), es.map (·.src), envs, envEs, nf, nd⟩
