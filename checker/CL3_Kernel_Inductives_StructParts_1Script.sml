Theory CL3_Kernel_Inductives_StructParts_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_StructParts
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.structProjBodiesGo  Kernel_Inductives_StructParts.lean:89 *)
Definition CL_structProjBodiesGo_def:
  (CL_structProjBodiesGo : CL_Name -> CL_Expr list -> num -> num -> CL_Expr -> CL_Expr list option)
    (TT:CL_Name)
    (vs:CL_Expr list)
    0
    _
    _ =
    SOME [] /\
  (CL_structProjBodiesGo : CL_Name -> CL_Expr list -> num -> num -> CL_Expr -> CL_Expr list option)
    (TT:CL_Name)
    (vs:CL_Expr list)
    (SUC (k:num))
    (i:num)
    (CL_Expr_forallE fdom body) =
    OPTION_MAP (\(x:CL_Expr list). CL_Expr_instantiateLift fdom vs 0 :: x)
      (CL_structProjBodiesGo TT (CL_structProjArgP TT i :: vs) k (i + 1) body) /\
  (CL_structProjBodiesGo : CL_Name -> CL_Expr list -> num -> num -> CL_Expr -> CL_Expr list option)
    (TT:CL_Name)
    (vs:CL_Expr list)
    (SUC _)
    _
    _ =
    NONE
End

(* Lean: ConLeche.structProjBodies  Kernel_Inductives_StructParts.lean:112 *)
Definition CL_structProjBodies_def:
  (CL_structProjBodies : CL_Name -> num -> num -> CL_Expr -> CL_Expr list option) (TT:CL_Name) (nP:num)
    (nF:num)
    (cty:CL_Expr) =
    case CL_Expr_stripPis nP cty of
      SOME (_, (r:CL_Expr)) =>
          OPTION_MAP (\x. x) (CL_structProjBodiesGo TT (REVERSE (CL_structProjPs nP)) nF 0 r)
    | NONE => NONE
End
