Theory CLT3_Kernel_CheckerBase
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.hasStrLitGo  ConLeche/Kernel/CheckerBase.lean:67-89 *)
val _ = new_constant("CL_Expr_hasStrLitGo", “:(CL_Expr |-> unit) -> CL_Expr -> bool # (CL_Expr |-> unit)”);

(* Lean: ConLeche.unwrapOr  ConLeche/Kernel/CheckerBase.lean:132-138 *)
Definition CL_unwrapOr_def:
  (CL_unwrapOr : 'alpha option -> CL_CheckError -> CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except)
    (SOME a)
    err =
    CL_StateT_pure a /\
  (CL_unwrapOr : 'alpha option -> CL_CheckError -> CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except)
    NONE
    err =
    CL_StateT_throw err
End

(* Lean: ConLeche.CheckerOps  ConLeche/Kernel/CheckerBase.lean:23-32 *)
Datatype:
  CL_CheckerOps = <|
    inferType : CL_Env -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    isDefEq : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except ;
    ensureSort : CL_Env -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Level # CL_Cached_CState) CL_Except ;
    whnf : CL_Env -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except
  |>
End
