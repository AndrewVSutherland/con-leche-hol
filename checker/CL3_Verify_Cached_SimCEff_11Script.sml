Theory CL3_Verify_Cached_SimCEff_11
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
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.constTyAtM_spec  Verify_Cached_SimCEff.lean:379 *)
Theorem CL_Cached_constTyAtM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(nI:CL_Name) (n:CL_Name) (us:CL_Level list).
       IS_SOME (CL_Env_findQ env n) ==>
       CL_Triple_CheckCM (CL_Cached_constTyAtM (CL_mkFEnv env) nI n us) (\(s:CL_Cached_CState). s = s0)
         (\(t:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ t = CL_Cached_constTyOf env n us))
Proof
  rw [CL_Triple_CheckCM_def] >>
  Cases_on `CL_Env_findQ env n` >> gvs [] >>
  Cases_on `FLOOKUP s0.constTyAt (n, us)` >>
  gvs [CL_Cached_constTyAtM_def, CL_StateT_bind_ok, CL_StateT_modifyGet_apply,
       CL_StateT_pure_apply, CL_mkFEnv_findQ, CL_Cached_instLevelParamsM_def,
       CL_Expr_instLevelParams_spec, CL_StateT_modify_apply, CL_Cached_constTyOf_def] >>
  metis_tac [CL_Cached_CSOK_constTy_hit, CL_Cached_CSOK_constTy_insert, optionTheory.SOME_11,
             optionTheory.NOT_NONE_SOME]
QED
