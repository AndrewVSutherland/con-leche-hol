Theory CL3_Verify_Cached_TargetRecC_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT3_Cached_CheckerC CLT_Kernel_Env CL_Kernel_Expr_2
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3
  CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.targetK53S_spec  Verify_Cached_TargetRecC.lean:226 *)
Theorem CL_Cached_targetK53S_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list).
       (!(t:CL_Expr). MEM t formerTys ==> CL_Expr_WScoped 0 t) ==>
       (!(Mc:CL_TargetMajor).
          CL_Cached_TargetMajScoped Mc ==>
          (!(tele:CL_Expr list) (majDom:CL_Expr) (f:CL_Expr) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_targetK53_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p
                  formerTys
                  Mc
                  tele
                  majDom
                  f)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:bool) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_targetK53_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p formerTys Mc tele
                       majDom
                       f)
                    v))))
Proof
  rw [CL_targetK53_CheckCM_def, CL_targetK53_FueledM_def] >>
  Cases_on `CL_Expr_stripPis (LENGTH tele) f` >>
  simp [CL_Triple_CheckCM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  PairCases_on `x` >>
  simp [] >> IF_CASES_TAC >>
  simp [CL_Triple_CheckCM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  Cases_on `CL_Expr_getAppFn x1` >>
  simp [CL_Triple_CheckCM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  Cases_on `CL_Expr_getAppFn majDom` >>
  simp [CL_Triple_CheckCM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  IF_CASES_TAC >>
  simp [CL_Triple_CheckCM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  fs [CL_Cached_TargetMajScoped_def] >>
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_def] CL_Cached_targetClassMatchS_spec]
QED
