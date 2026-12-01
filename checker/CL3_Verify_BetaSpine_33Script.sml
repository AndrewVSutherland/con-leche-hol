Theory CL3_Verify_BetaSpine_33
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_InferLemmas_1 CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_Env CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17
  CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21
  CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25
  CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29
  CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferSpineIO_sound_rev  Verify_BetaSpine.lean:1696 *)
Theorem CL_inferSpineIO_sound_rev:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (rxs:CL_Expr list) (h:CL_Expr) (th:CL_Expr) (vres:CL_Expr) (F0:num) (FF:num).
    CL_inferTypeIO mode eager env F0 d h = CL_Except_ok th ==>
    CL_inferSpineIO_CheckM (CL_pureFns mode eager env FF) d th [] (REVERSE rxs) = CL_Except_ok vres ==>
    (?(F':num). CL_inferTypeIO mode eager env F' d (CL_Expr_mkAppN h (REVERSE rxs)) = CL_Except_ok vres)
Proof
  ntac 4 gen_tac >> Induct_on `rxs`
  >- (simp [CL_inferSpineIO_nil_CheckM, CL_Expr_instantiateList_nil,
            CL_Expr_mkAppN_def] >> metis_tac [])
  >> simp [REVERSE_DEF, CL_Expr_mkAppN_append_one]
  >> rpt gen_tac >> strip_tac >> disch_tac
  >> drule CL_inferSpineIO_snoc >> strip_tac
  >> rename1 `CL_inferStepIO_CheckM (CL_pureFns mode eager env F1) d w r = CL_Except_ok vres`
  >> rename1 `CL_Expr_app (CL_Expr_mkAppN head (REVERSE rrs)) r`
  >> `?F2. CL_inferTypeIO mode eager env F2 d (CL_Expr_mkAppN head (REVERSE rrs)) = CL_Except_ok w`
    by metis_tac []
  >> `F2 <= MAX F2 F1 /\ F1 <= MAX F2 F1` by simp [MAX_LE]
  >> qexists_tac `MAX F2 F1 + 1`
  >> simp [CL_inferTypeIO_succ, CL_inferBodyIO_app_pure, CL_inferStepIO_ioView,
           GSYM CL_inferTypeIO_def, CL_Except_bind_ok]
  >> qexists_tac `w`
  >> metis_tac [CL_inferTypeIO_mono, CL_inferStepIO_mono]
QED

(* Lean: ConLeche.inferSpineIO_sound  Verify_BetaSpine.lean:1726 *)
Theorem CL_inferSpineIO_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (h:CL_Expr) (th:CL_Expr) (vres:CL_Expr) (F0:num) (FF:num).
    CL_inferTypeIO mode eager env F0 d h = CL_Except_ok th ==>
    CL_inferSpineIO_CheckM (CL_pureFns mode eager env FF) d th [] xs = CL_Except_ok vres ==>
    (?(F':num). CL_inferTypeIO mode eager env F' d (CL_Expr_mkAppN h xs) = CL_Except_ok vres)
Proof
  rpt strip_tac
  >> mp_tac (Q.SPECL [`mode`, `eager`, `env`, `d`, `REVERSE xs`]
                      CL_inferSpineIO_sound_rev)
  >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.inferSpineIO_sound_body  Verify_BetaSpine.lean:1739 *)
Theorem CL_inferSpineIO_sound_body:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fx:CL_Expr) (ax:CL_Expr) (vres:CL_Expr) (FF:num).
    CL_FueledM_bind ((CL_fueledFns mode eager env).inferIO d (CL_Expr_getAppFn (CL_Expr_app fx ax))) (\(tf:CL_Expr). CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d tf [] (CL_Expr_getAppArgs (CL_Expr_app fx ax)))
      FF =
      CL_Except_ok vres ==>
    (?(F':num).
       CL_inferBodyIO_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env d (CL_Expr_app fx ax)
         F' =
         CL_Except_ok vres)
Proof
  simp [CL_FueledM_bind_def, CL_Except_bind_ok, CL_inferSpineIO_atF]
  >> rpt gen_tac >> strip_tac
  >> qpat_x_assum `(CL_fueledFns _ _ _).inferIO _ _ _ = _`
       (assume_tac o SIMP_RULE (srw_ss ()) [CL_fueledFns_def])
  >> `?fuel. CL_inferTypeIO mode eager env fuel d (CL_Expr_app fx ax) = CL_Except_ok vres`
    by metis_tac [CL_inferSpineIO_sound, CL_Expr_mkAppN_getApp]
  >> Cases_on `fuel`
  >- gvs [CL_inferTypeIO_zero]
  >> rename1 `CL_inferTypeIO mode eager env (SUC G) d _ = _`
  >> qexists_tac `G`
  >> fs [ADD1, CL_inferTypeIO_succ, CL_inferBodyIO_atF]
QED
