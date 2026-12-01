Theory CLT3_Kernel_Expr
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.hasLP  ConLeche/Kernel/Expr.lean:524-526 *)
Definition CL_Expr_hasLP_def:
  CL_Expr_hasLP e <=> CL_lpOfData (CL_Expr_data e)
End

(* Lean: ConLeche.Expr.bvarPoolSize  ConLeche/Kernel/Expr.lean:1382-1383 *)
Definition CL_Expr_bvarPoolSize_def:
  CL_Expr_bvarPoolSize = 4096
End

(* Lean: ConLeche.Expr.bvarPool  ConLeche/Kernel/Expr.lean:1385-1386 *)
Definition CL_Expr_bvarPool_def:
  CL_Expr_bvarPool = MAP CL_Expr_bvar (COUNT_LIST CL_Expr_bvarPoolSize)
End

(* Lean: ConLeche.Expr.mkBvar  ConLeche/Kernel/Expr.lean:1388-1391 *)
Definition CL_Expr_mkBvar_def:
  CL_Expr_mkBvar i = if i < LENGTH CL_Expr_bvarPool then EL i CL_Expr_bvarPool else CL_Expr_bvar i
End

(* Lean: ConLeche.Expr.fvarBRaw  ConLeche/Kernel/Expr.lean:531-532 *)
Definition CL_Expr_fvarBRaw_def:
  CL_Expr_fvarBRaw e = w2n (CL_fvarOfData (CL_Expr_data e))
End
