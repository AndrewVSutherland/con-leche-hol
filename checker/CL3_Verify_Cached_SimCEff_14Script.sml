Theory CL3_Verify_Cached_SimCEff_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT_Kernel_CoreDefs CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
  CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
  CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.constValAt?  Verify_Cached_SimCEff.lean:422 *)
Definition CL_Cached_constValAtQ_def:
  (CL_Cached_constValAtQ : CL_Env -> CL_Name -> CL_Level list -> CL_Expr option) (env:CL_Env) (n:CL_Name)
    (us:CL_Level list) =
    case CL_Env_findQ env n of
      SOME (CL_ConstantInfo_defnInfo cv v _) => SOME (CL_Expr_instantiateLevelParams cv.levelParams us v)
    | _ => NONE
End
