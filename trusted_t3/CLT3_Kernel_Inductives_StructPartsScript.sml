Theory CLT3_Kernel_Inductives_StructParts
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.structProjArgP  ConLeche/Kernel/Inductives/StructParts.lean:81-87 *)
Definition CL_structProjArgP_def:
  CL_structProjArgP TT j = CL_Expr_proj TT j (CL_Expr_bvar 0)
End

(* Lean: ConLeche.structProjPs  ConLeche/Kernel/Inductives/StructParts.lean:75-79 *)
Definition CL_structProjPs_def:
  CL_structProjPs nP = MAP (\k. CL_Expr_bvar (nP - k)) (COUNT_LIST nP)
End

(* Lean: ConLeche.structPsAt  ConLeche/Kernel/Inductives/StructParts.lean:38-41 *)
Definition CL_structPsAt_def:
  CL_structPsAt oo nP = MAP (\k. CL_Expr_bvar (oo + nP - 1 - k)) (COUNT_LIST nP)
End

(* Lean: ConLeche.structCtorResidOk  ConLeche/Kernel/Inductives/StructParts.lean:67-73 *)
Definition CL_structCtorResidOk_def:
  CL_structCtorResidOk TT lps nP oo nIdx cbody <=>
    (CL_Expr_getAppFn cbody = CL_Expr_const TT (MAP CL_Level_param lps) /\
     LENGTH (CL_Expr_getAppArgs cbody) = nP + nIdx) /\
    TAKE nP (CL_Expr_getAppArgs cbody) = CL_structPsAt oo nP
End

(* Lean: ConLeche.structElimLevel  ConLeche/Kernel/Inductives/StructParts.lean:43-46 *)
Definition CL_structElimLevel_def:
  CL_structElimLevel elim large = if large then CL_Level_param elim else CL_Level_zero
End
