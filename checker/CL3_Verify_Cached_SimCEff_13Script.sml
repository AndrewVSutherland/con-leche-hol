Theory CL3_Verify_Cached_SimCEff_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_StateC CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Cached_ExprOpsC CLT3_Kernel_Env CLT3_Kernel_Expr CLT_Kernel_Level CL3_Verify_Cached_OpsC_1
  CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5
  CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9
  CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13
  CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17
  CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.constValAtM_spec_of_find  Verify_Cached_SimCEff.lean:411 *)
Theorem CL_Cached_constValAtM_spec_of_find:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(nI:CL_Name) (n:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
       CL_Triple_CheckCM (CL_Cached_constValAtM (CL_mkFEnv env) nI n us) (\(s:CL_Cached_CState). s = s0)
         (\(i:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ i = CL_Expr_instantiateLevelParams cv.levelParams us v))
Proof
  PURE_REWRITE_TAC [CL_Triple_CheckCM_run] >> rpt strip_tac >>
  fs [CL_Cached_constValAtM_def, CL_StateT_bind_apply,
      CL_StateT_modifyGet_apply, CL_mkFEnv_findQ] >>
  Cases_on `FLOOKUP s0.constValAt (n, us)` >>
  gvs [CL_StateT_bind_apply, CL_StateT_modify_apply,
       CL_Cached_instLevelParamsM_def, CL_StateT_pure_apply,
       CL_Expr_instLevelParams_spec]
  >- metis_tac [CL_Cached_CSOK_constVal_insert]
  >> metis_tac [CL_Cached_CSOK_constVal_hit,
                TypeBase.distinct_of ``:'a option``, optionTheory.SOME_11]
QED
