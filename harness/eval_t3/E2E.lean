open ConLeche ConLeche.Frontend ConLeche.Cached

/-! End-to-end: real e2e files -> the checker's own parse + preparePrelude -> `checkDecls .verified natOpPinSets maxNatSizeDefault`.
    Output line per file: name TAB prepared-declarations(S-expr) TAB result(S-expr). -/

instance : Sx QuotKind := ⟨fun _ k => match k with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind" | .sound => "sound"⟩
instance : Sx Declaration := ⟨fun p d => match d with
  | .axiomDecl v => par ["axiomDecl", sx p v]
  | .defnDecl v e h => par ["defnDecl", sx p v, sx p e, sx p h]
  | .thmDecl v e => par ["thmDecl", sx p v, sx p e]
  | .opaqueDecl v e => par ["opaqueDecl", sx p v, sx p e]
  | .indDecl b n => par ["indDecl", sx p b, sx p n]
  | .quotDecl k v => par ["quotDecl", sx p k, sx p v]⟩
instance : Sx CheckError := ⟨fun _ e => match e with
  | .notImplemented s => par ["notImplemented", qstr s] | .invalid s => par ["invalid", qstr s] | .internal s => par ["internal", qstr s]⟩
instance : Sx NatOpPinSet := ⟨fun p s => par ("rec" :: [qstr s.toolchain, sx p s.divPin, sx p s.modPin, sx p s.gcdPin, sx p s.landPin, sx p s.lorPin, sx p s.xorPin,
  sx p s.shiftLeftPin, sx p s.shiftRightPin, sx p s.divProofs, sx p s.modProofs, sx p s.gcdProofs, sx p s.landProofs, sx p s.lorProofs, sx p s.xorProofs,
  sx p s.shiftLeftProofs, sx p s.shiftRightProofs, sx p s.divTypePins, sx p s.modTypePins, sx p s.gcdTypePins, sx p s.landTypePins, sx p s.lorTypePins, sx p s.xorTypePins, sx p s.shiftLeftTypePins, sx p s.shiftRightTypePins])⟩

/-- hash-cons the non-leaf subterms (children first) -/
partial def internE (p : Pool) (e : Expr) : Pool :=
  if p.ex.contains e then p else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => p
  | .fvar _ t => add (internE p t) e
  | .app f a | .lam f a | .forallE f a => add (internE (internE p f) a) e
  | .letE a b c => add (internE (internE (internE p a) b) c) e
  | .proj _ _ x => add (internE p x) e
where add (p : Pool) (e : Expr) : Pool := { p with ex := p.ex.insert e p.exs.size, exs := p.exs.push e }
def internPins (p : Pool) (s : NatOpPinSet) : Pool :=
  let es := [s.divPin, s.modPin, s.gcdPin, s.landPin, s.lorPin, s.xorPin, s.shiftLeftPin, s.shiftRightPin] ++ s.divProofs ++ s.modProofs ++ s.gcdProofs ++ s.landProofs ++ s.lorProofs ++ s.xorProofs ++ s.shiftLeftProofs ++ s.shiftRightProofs ++
    (s.divTypePins ++ s.modTypePins ++ s.gcdTypePins ++ s.landTypePins ++ s.lorTypePins ++ s.xorTypePins ++ s.shiftLeftTypePins ++ s.shiftRightTypePins).map (·.2)
  es.foldl internE p


partial def szGo : Expr → Nat → Nat
  | _, 0 => 0
  | .fvar _ t, n => szGo t (n - 1)
  | .app f a, n => szGo a (szGo f (n - 1))
  | .lam a b, n => szGo b (szGo a (n - 1))
  | .forallE a b, n => szGo b (szGo a (n - 1))
  | .letE a b c, n => szGo c (szGo b (szGo a (n - 1)))
  | .proj _ _ e, n => szGo e (n - 1)
  | _, n => n - 1
/-- tree size of `e` is at most `cap` -/
def szLe (e : Expr) (cap : Nat) : Bool := szGo e (cap + 1) > 0
def declExprs : Declaration → List Expr
  | .axiomDecl v => [v.type]
  | .defnDecl v e _ => [v.type, e]
  | .thmDecl v e => [v.type, e]
  | .opaqueDecl v e => [v.type, e]
  | .indDecl b _ => b.flatMap fun
      | .recInfo v _ _ _ rs => v.type :: rs.map (·.rhs)
      | c => [c.toConstantVal.type]
  | .quotDecl _ v => [v.type]

/-- the per-declaration entry point `declStep`, resumed from the environment before each record (`mkFEnv env`): one golden line per record after the prelude
    (the prelude's own inductive blocks are too slow for EVAL, see docs/EVAL_REPORT_T3.md); stops after the first failing record. -/
def stepLines (pre : PreludeIx) (dir name : String) (nPre : Nat) : IO (List String) := do
  let b ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ndjson")
  match parseBytes b with
  | .error _ => return []
  | .ok r =>
    let ds := preparePrelude pre r.decls
    if !(ds.toList.all fun d => (declExprs d).all fun e => szLe e 20000) then return []
    let mut env : Env := Env.empty
    let mut out : List String := []
    let mut k := 0
    for d in ds.toList do
      let res := declStep .verified natOpPinSets maxNatSizeDefault none (k, mkFEnv env) d
      let (resS, next) := match res with
        | .ok (n, fe) => (par ["ok", par ["pair", toString n, sx ({} : Pool) fe.env]], some fe.env)
        | .error (e, n) => (par ["error", par ["pair", sx ({} : Pool) e, toString n]], none)
      if k ≥ nPre then
        out := out ++ [ "\t".intercalate ["CL_EvalWrap_declStep", "verified", "@PINS", toString maxNatSizeDefault, toString k, sx ({} : Pool) env, sx ({} : Pool) d, resS] ]
      match next with
      | some e => env := e
      | none => break
      k := k + 1
    return out

def e2eLine (pre : PreludeIx) (dir name : String) : IO (Option String) := do
  let b ← IO.FS.readBinFile (dir ++ "/" ++ name ++ ".ndjson")
  match parseBytes b with
  | .error _ => return none
  | .ok r =>
    let ds := preparePrelude pre r.decls
    if !(ds.toList.all fun d => (declExprs d).all fun e => szLe e 20000) then
      IO.println s!"skipped (tree size > 20000): {name}"; return none
    let res := match checkDecls .verified natOpPinSets maxNatSizeDefault ds with
      | .ok env => par ["ok", sx ({} : Pool) env]
      | .error (e, n) => par ["error", par ["pair", sx ({} : Pool) e, toString n]]
    return some ("\t".intercalate ["CL_Cached_checkDecls", "verified", "@PINS", toString maxNatSizeDefault, lst (ds.toList.map (sx ({} : Pool))), res])

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "tests/e2e"
  let out := args.getD 1 "golden_e2e"
  IO.FS.createDirAll out
  let pre ← match builtinPreludeE with | .ok p => pure p | .error _ => throw (IO.userError "prelude")
  let pp := natOpPinSets.foldl (fun p s => internPins p s) ({} : Pool)
  IO.FS.writeFile (out ++ "/pool.tsv") ("\n".intercalate (((List.range pp.exs.size).map fun i => s!"@E{i}\t{sxEntry pp pp.exs[i]!}") ++ [s!"@PINS\t{lst (natOpPinSets.map (sx pp))}"]) ++ "\n")
  let names := args.drop 2
  let nPre := (preparePrelude pre #[]).size
  for n in names do
    let ls ← stepLines pre dir n nPre
    if ls.isEmpty then IO.println s!"no step lines: {n}" else IO.FS.writeFile (out ++ "/" ++ n ++ ".tsv") ("\n".intercalate ls ++ "\n")
