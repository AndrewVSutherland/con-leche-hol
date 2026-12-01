Theory CLT_Verify_Inductives_NestedRead
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.NestedRead  ConLeche/Verify/Inductives/NestedRead.lean:23-41 *)
Definition CL_NestedRead_def:
  CL_NestedRead resolves lps tyA mI rP cnP lvls pins <=>
    rP <= mI /\
    (!l. MEM l lvls ==> CL_Level_allParamsDefined lps l) /\
    (!pin.
       MEM pin pins ==>
       ~CL_Expr_hasFvar pin /\
       CL_Expr_allLevelParamsDefined lps pin /\
       resolves pin /\
       CL_Expr_looseBVarsBounded rP pin) /\
    (?pre dom body D.
       CL_Expr_stripPis mI tyA = SOME (pre, CL_Expr_forallE dom body) /\
       CL_Expr_getAppFn dom = CL_Expr_const D lvls /\
       CL_Expr_getAppArgs dom =
         MAP (CL_Expr_liftLooseBVars (mI - rP) 0) pins ++
           MAP (\i. CL_Expr_bvar (mI - rP - 1 - i)) (COUNT_LIST (mI - rP)) /\
       LENGTH pins = cnP)
End
