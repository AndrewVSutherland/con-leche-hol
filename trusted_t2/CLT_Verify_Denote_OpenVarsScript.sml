Theory CLT_Verify_Denote_OpenVars
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_ExprOps
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.openRev  ConLeche/Verify/Denote/OpenVars.lean:45-50 *)
Definition CL_Verify_openRev_def:
  CL_Verify_openRev d 0 e = e /\
  CL_Verify_openRev d (SUC n) e =
    CL_Expr_instantiate1 (CL_Verify_openRev d n e) (CL_Expr_fvar (d + n) (CL_Expr_sort CL_Level_zero)) 0
End
