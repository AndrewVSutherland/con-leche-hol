Theory CL3_Verify_Denote_SubstConst_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.shallowE  Verify_Denote_SubstConst.lean:33 *)
Definition CL_Verify_shallowE_def:
  ((CL_Verify_shallowE : CL_Expr -> bool) (CL_Expr_sort _) <=> T) /\
  ((CL_Verify_shallowE : CL_Expr -> bool) (CL_Expr_const _ _) <=> T) /\
  ((CL_Verify_shallowE : CL_Expr -> bool) (CL_Expr_fvar _ _) <=> T) /\
  ((CL_Verify_shallowE : CL_Expr -> bool) (CL_Expr_app f a) <=>
     CL_Verify_shallowE f /\ CL_Verify_shallowE a) /\
  ((CL_Verify_shallowE : CL_Expr -> bool) _ <=> F)
End
