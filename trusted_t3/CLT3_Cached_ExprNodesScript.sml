Theory CLT3_Cached_ExprNodes
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.mkApp  ConLeche/Cached/ExprNodes.lean:96-96 *)
Definition CL_Expr_mkApp_def:
  CL_Expr_mkApp f a = CL_Expr_app f a
End

(* Lean: ConLeche.Expr.mkConst  ConLeche/Cached/ExprNodes.lean:94-94 *)
Definition CL_Expr_mkConst_def:
  CL_Expr_mkConst n us = CL_Expr_const n us
End

(* Lean: ConLeche.Expr.mkFVar  ConLeche/Cached/ExprNodes.lean:89-90 *)
Definition CL_Expr_mkFVar_def:
  CL_Expr_mkFVar idx ty = CL_Expr_fvar idx ty
End

(* Lean: ConLeche.Expr.mkForallE  ConLeche/Cached/ExprNodes.lean:101-102 *)
Definition CL_Expr_mkForallE_def:
  CL_Expr_mkForallE ty body = CL_Expr_forallE ty body
End

(* Lean: ConLeche.Expr.mkLam  ConLeche/Cached/ExprNodes.lean:98-99 *)
Definition CL_Expr_mkLam_def:
  CL_Expr_mkLam ty body = CL_Expr_lam ty body
End

(* Lean: ConLeche.Expr.mkLetE  ConLeche/Cached/ExprNodes.lean:104-105 *)
Definition CL_Expr_mkLetE_def:
  CL_Expr_mkLetE ty vall body = CL_Expr_letE ty vall body
End

(* Lean: ConLeche.Expr.mkProj  ConLeche/Cached/ExprNodes.lean:109-109 *)
Definition CL_Expr_mkProj_def:
  CL_Expr_mkProj s i e = CL_Expr_proj s i e
End

(* Lean: ConLeche.Expr.mkSort  ConLeche/Cached/ExprNodes.lean:92-92 *)
Definition CL_Expr_mkSort_def:
  CL_Expr_mkSort u = CL_Expr_sort u
End
