Theory CL3_Verify_Cached_SimCEff_18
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
  CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16
  CL3_Verify_Cached_SimCEff_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.findRule  Verify_Cached_SimCEff.lean:494 *)
Definition CL_Cached_findRule_def:
  (CL_Cached_findRule : CL_RecRule list -> CL_Name -> CL_RecRule option) (rules:CL_RecRule list)
    (cj:CL_Name) =
    FIND (\(r':CL_RecRule). r'.ctor = cj) rules
End

(* Lean: ConLeche.Cached.ruleBodyOf  Verify_Cached_SimCEff.lean:499 *)
Definition CL_Cached_ruleBodyOf_def:
  (CL_Cached_ruleBodyOf : CL_Env -> CL_Name -> CL_Name -> CL_Level list -> CL_Expr option) (env:CL_Env)
    (c:CL_Name)
    (j:CL_Name)
    (us:CL_Level list) =
    case CL_Env_findQ env c of
      SOME (CL_ConstantInfo_recInfo cv _ rP _ rules) =>
          (case CL_Cached_findRule rules j of
             SOME (rl:CL_RecRule) =>
                 SOME
                   (CL_Expr_instantiateLevelParams cv.levelParams us
                      (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))
           | NONE => NONE)
    | _ => NONE
End
