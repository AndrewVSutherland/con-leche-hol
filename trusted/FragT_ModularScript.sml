Theory FragT_Modular
Ancestors list arithmetic option pair FragT_Decl

(* Lean: Fragment.Decl  whitepaper/Fragment/Modular.lean:147-157 *)
Datatype:
  Decl =
    Decl_defn Name ConstInfo
  | Decl_thm Name ConstInfo Expr
  | Decl_ind IndSpec
  | Decl_hole Name (Name list) Expr
End

(* Lean: Fragment.Decl.apply  whitepaper/Fragment/Modular.lean:161-166 *)
Definition Decl_apply_def:
  Decl_apply (Decl_defn c ci) E = Env_add E c ci /\
  Decl_apply (Decl_thm c ci _) E = Env_add E c ci /\
  Decl_apply (Decl_ind SS) E = IndSpec_install SS E /\
  Decl_apply (Decl_hole c ps TT) E = Env_add E c <| lparams := ps ; type := TT ; kind := ConstKind_assumed |>
End

(* Lean: Fragment.Decl.Ok  whitepaper/Fragment/Modular.lean:168-176 *)
Definition Decl_Ok_def:
  Decl_Ok (lo : oracle) (E : Env) (Decl_defn c ci) = DefOk lo E c ci /\
  Decl_Ok lo E (Decl_thm c ci v) = ThmOk lo E c ci v /\
  Decl_Ok lo E (Decl_ind SS) = IndOk lo E SS /\
  Decl_Ok lo E (Decl_hole _ _ _) = F
End

(* Lean: Fragment.Decl.stores  whitepaper/Fragment/Modular.lean:185-186 *)
Definition Decl_stores_def:
  Decl_stores (d : Decl) = (Decl_apply d Env_empty).consts
End

(* Lean: Fragment.constantsOf  whitepaper/Fragment/Modular.lean:215-220 *)
Definition constantsOf_def:
  constantsOf (ds : Decl list) (n : Name) (ci : ConstInfo) <=>
    ?d. MEM d ds /\ MEM (n, ci) (Decl_stores d)
End

(* Lean: Fragment.Checks  whitepaper/Fragment/Modular.lean:222-226 *)
Inductive Checks:
[Checks_nil:]
  (!(E : Env).
     Checks lo E [])
[Checks_cons:]
  (!(E : Env) (d : Decl) (ds : Decl list).
     Decl_Ok lo E d /\
     Checks lo (Decl_apply d E) ds
     ==>
     Checks lo E (d :: ds))
End
