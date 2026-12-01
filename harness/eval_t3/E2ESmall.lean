open ConLeche ConLeche.Cached

/-! End-to-end on small hand-made streams: `Cached.checkDecls .verified [] maxNatSizeDefault ds`, the function of the main theorem,
    run by Lean on whole declaration streams.  Output line per stream: name TAB declarations(S-expr) TAB result(S-expr); read by e2e.sml,
    which evaluates `CL_Cached_checkDecls CL_CheckMode_verified [] 134217728 ds` in HOL and compares the printed results as strings.
    The streams are small because HOL's EVAL is slow on the checker (docs/EVAL_REPORT_T3.md); they cover accepted and rejected
    definitions, theorems, opaque constants and axioms.  Regenerate: regen.sh (E2ESMALL=1). -/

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

def nm (s : String) : Name := .str .anonymous s
def prop : Expr := .sort .zero
def type0 : Expr := .sort (.succ .zero)
def cv (n : String) (ps : List String) (t : Expr) : ConstantVal := ⟨nm n, ps.map nm, t⟩

def smallCases : List (String × List Declaration) := [
  ("empty", []),
  ("def_ok", [.defnDecl (cv "a" [] type0) prop .abbrev]),
  ("def_regular_hint", [.defnDecl (cv "a" [] type0) prop (.regular 1)]),
  ("def_opaque_hint", [.defnDecl (cv "a" [] type0) prop .opaque]),
  ("def_bad_type", [.defnDecl (cv "a" [] prop) prop .abbrev]),
  ("def_lambda", [.defnDecl (cv "idp" [] (.forallE prop prop)) (.lam prop (.bvar 0)) .abbrev]),
  ("def_lambda_bad", [.defnDecl (cv "idp" [] (.forallE prop prop)) (.lam type0 (.bvar 0)) .abbrev]),
  ("def_univ_poly", [.defnDecl (cv "s" ["u"] (.sort (.succ (.succ (.param (nm "u")))))) (.sort (.succ (.param (nm "u")))) .abbrev]),
  ("def_undeclared_level", [.defnDecl (cv "s" [] (.sort (.succ (.succ (.param (nm "u")))))) (.sort (.succ (.param (nm "u")))) .abbrev]),
  ("def_loose_bvar", [.defnDecl (cv "a" [] type0) (.bvar 0) .abbrev]),
  ("thm_ok", [.thmDecl (cv "t" [] (.forallE prop (.forallE (.bvar 0) (.bvar 1)))) (.lam prop (.lam (.bvar 0) (.bvar 0)))]),
  ("thm_not_prop", [.thmDecl (cv "t" [] type0) prop]),
  ("opaque_ok", [.opaqueDecl (cv "o" [] type0) prop]),
  ("opaque_bad", [.opaqueDecl (cv "o" [] prop) prop]),
  ("axiom_false", [.axiomDecl (cv "ax" [] (.forallE prop (.bvar 0)))]),
  ("axiom_type_ill_formed", [.axiomDecl (cv "ax" [] (.app prop prop))])
]

def main (args : List String) : IO Unit := do
  let out := args.getD 0 "e2e_small.tsv"
  let p : Pool := {}
  let lines := smallCases.map fun (n, ds) =>
    let res := match checkDecls .verified [] maxNatSizeDefault ds.toArray with
      | .ok env => par ["ok", sx p env]
      | .error (e, k) => par ["error", par ["pair", sx p e, toString k]]
    "\t".intercalate [n, lst (ds.map (sx p)), res]
  IO.FS.writeFile out ("\n".intercalate lines ++ "\n")
  IO.println s!"cases={lines.length}"
