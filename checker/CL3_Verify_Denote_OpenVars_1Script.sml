Theory CL3_Verify_Denote_OpenVars_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.openFvars  Verify_Denote_OpenVars.lean:26 *)
Definition CL_Verify_openFvars_def:
  (CL_Verify_openFvars : num -> num -> CL_Expr list) _ 0 = [] /\
  (CL_Verify_openFvars : num -> num -> CL_Expr list) (d:num) (SUC (k:num)) =
    CL_Expr_fvar d (CL_Expr_sort CL_Level_zero) :: CL_Verify_openFvars (d + 1) k
End
(* Lean: ConLeche.Verify.openFvars_succ  Verify_Denote_OpenVars.lean:32 *)
Theorem CL_Verify_openFvars_succ:
  !(d:num) (k:num).
    CL_Verify_openFvars d (k + 1) =
      CL_Expr_fvar d (CL_Expr_sort CL_Level_zero) :: CL_Verify_openFvars (d + 1) k
Proof
  simp [GSYM ADD1, CL_Verify_openFvars_def]
QED
