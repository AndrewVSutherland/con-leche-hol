Theory CLT4_IsModelBasis
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Basis CLT3_Kernel_Basis_Names CLT3_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_IotaEq CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Univ CLT3_IsModel
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.HasConstant  ConLeche/IsModel.lean:233-235 *)
Definition CL_HasConstant_def:
  CL_HasConstant CC n ps TT <=>
    ?c.
      CC c /\
      CL_ConstantInfo_toConstantVal c = (<| name := n ; levelParams := ps ; type := TT |> : CL_ConstantVal)
End

(* Lean: ConLeche.falseRecType  ConLeche/IsModel.lean:237-240 *)
Definition CL_falseRecType_def:
  CL_falseRecType u =
    CL_Expr_forallE (CL_Expr_forallE (CL_Expr_const CL_falseName []) (CL_Expr_sort u))
      (CL_Expr_forallE (CL_Expr_const CL_falseName []) (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_bvar 0)))
End

(* Lean: ConLeche.DeclaresFalse  ConLeche/IsModel.lean:266-268 *)
Definition CL_DeclaresFalse_def:
  CL_DeclaresFalse CC <=>
    ?p. CL_HasConstant CC (CL_Name_str CL_falseName (CL_Str "rec")) [p] (CL_falseRecType (CL_Level_param p))
End

(* Lean: ConLeche.eqApp  ConLeche/IsModel.lean:246-248 *)
Definition CL_eqApp_def:
  CL_eqApp u alpha a b = CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) alpha) a) b
End

(* Lean: ConLeche.eqRecType  ConLeche/IsModel.lean:254-264 *)
Definition CL_eqRecType_def:
  CL_eqRecType u1 u =
    CL_Expr_forallE (CL_Expr_sort u)
      (CL_Expr_forallE (CL_Expr_bvar 0)
         (CL_Expr_forallE
            (CL_Expr_forallE (CL_Expr_bvar 1)
               (CL_Expr_forallE (CL_eqApp u (CL_Expr_bvar 2) (CL_Expr_bvar 1) (CL_Expr_bvar 0))
                  (CL_Expr_sort u1)))
            (CL_Expr_forallE
               (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 0) (CL_Expr_bvar 1))
                  (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqReflName [u]) (CL_Expr_bvar 2))
                     (CL_Expr_bvar 1)))
               (CL_Expr_forallE (CL_Expr_bvar 3)
                  (CL_Expr_forallE (CL_eqApp u (CL_Expr_bvar 4) (CL_Expr_bvar 3) (CL_Expr_bvar 0))
                     (CL_Expr_app (CL_Expr_app (CL_Expr_bvar 3) (CL_Expr_bvar 1)) (CL_Expr_bvar 0)))))))
End

(* Lean: ConLeche.eqReflType  ConLeche/IsModel.lean:250-252 *)
Definition CL_eqReflType_def:
  CL_eqReflType u =
    CL_Expr_forallE (CL_Expr_sort u)
      (CL_Expr_forallE (CL_Expr_bvar 0) (CL_eqApp u (CL_Expr_bvar 1) (CL_Expr_bvar 0) (CL_Expr_bvar 0)))
End

(* Lean: ConLeche.eqType  ConLeche/IsModel.lean:242-244 *)
Definition CL_eqType_def:
  CL_eqType u =
    CL_Expr_forallE (CL_Expr_sort u)
      (CL_Expr_forallE (CL_Expr_bvar 0) (CL_Expr_forallE (CL_Expr_bvar 1) (CL_Expr_sort CL_Level_zero)))
End

(* Lean: ConLeche.DeclaresEq  ConLeche/IsModel.lean:270-275 *)
Definition CL_DeclaresEq_def:
  CL_DeclaresEq CC <=>
    (?p. CL_HasConstant CC CL_eqName [p] (CL_eqType (CL_Level_param p))) /\
    (?p. CL_HasConstant CC CL_eqReflName [p] (CL_eqReflType (CL_Level_param p))) /\
    (?p1 p.
       p1 <> p /\
       CL_HasConstant CC (CL_Name_str CL_eqName (CL_Str "rec")) [p1; p]
         (CL_eqRecType (CL_Level_param p1) (CL_Level_param p)))
End

(* Lean: ConLeche.ConstantInfo.type  ConLeche/IsModel.lean:226-227 *)
Definition CL_ConstantInfo_type_def:
  CL_ConstantInfo_type c = (CL_ConstantInfo_toConstantVal c).type
End
