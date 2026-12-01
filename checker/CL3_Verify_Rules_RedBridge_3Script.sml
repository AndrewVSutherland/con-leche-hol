Theory CL3_Verify_Rules_RedBridge_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Rules_Rel
  CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs CLT_Kernel_CoreDefs CLT3_Kernel_Core CL3_Verify_Rules_Defs_1
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Rules_RedBridge_1 CL3_Verify_Rules_RedBridge_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.reduceProjCore_bridge  Verify_Rules_RedBridge.lean:338 *)
Theorem CL_Rules_reduceProjCore_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (sn:CL_Name) (i:num) (c:CL_Expr) (m:CL_Expr).
       CL_reduceProjCoreFueled CL_CheckMode_verified eager env fuel d sn i c = CL_Except_ok (SOME m) ==>
       CL_Rules_Red env d (CL_Expr_proj sn i c) m)
Proof
  rpt strip_tac
  >> drule_then strip_assume_tac CL_reduceProjCore_inv
  >> drule_then strip_assume_tac CL_projCertAt_verified_inv
  >> qpat_x_assum `m = _` SUBST_ALL_TAC
  >> RULE_ASSUM_TAC (REWRITE_RULE [CL_teleArityOk_def])
  >> irule CL_Rules_Red_trans
  >> qexists_tac `CL_Expr_proj sn i e3`
  >> conj_tac
  >- (irule CL_Rules_Red_projArg >> metis_tac [CL_Rules_projLitToCtor_bridge])
  >> metis_tac [CL_Rules_Red_proj, CL_Rules_peelPis_isSome_instantiateLevelParams]
QED

(* Lean: ConLeche.Rules.whnfCore_bridge_succ  Verify_Rules_RedBridge.lean:351 *)
Theorem CL_Rules_whnfCore_bridge_succ:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env (fuel + 1)
Proof
  rpt gen_tac >> rpt disch_tac
  >> simp [CL_Rules_WhnfCoreBridge_def]
  >> rpt gen_tac >> Cases_on `e`
  >> TRY (simp [CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def,
                CL_Rules_Red_refl] >> NO_TAC)
  >> strip_tac
  >- (rename1 `CL_Rules_Red env d (CL_Expr_app f a) e'`
      >> drule_then strip_assume_tac CL_whnf_app_inv
      >> `CL_Rules_Red env d f f'` by metis_tac [CL_Rules_WhnfCoreBridge_def]
      >> `CL_Rules_Red env d (CL_Expr_app f a) (CL_Expr_app f' a)`
           by metis_tac [CL_Rules_Red_appFn]
      >> gvs []
      >- (irule CL_Rules_Red_trans
          >> qexists_tac `CL_Expr_app (CL_Expr_lam ty body) a` >> simp []
          >> irule CL_Rules_Red_trans
          >> qexists_tac `CL_Expr_instantiate1 body a 0`
          >> simp [CL_Rules_Red_beta]
          >> metis_tac [CL_Rules_WhnfCoreBridge_def])
      >> `CL_Rules_Red env d (CL_Expr_app f' a) e''`
           by metis_tac [CL_Rules_iotaRec_bridge]
      >> `CL_Rules_Red env d e'' e'` by metis_tac [CL_Rules_WhnfCoreBridge_def]
      >> metis_tac [CL_Rules_Red_trans])
  >- (rename1 `CL_Rules_Red env d (CL_Expr_letE ty v b) e'`
      >> drule_then assume_tac CL_whnfCore_letE_inv
      >> irule CL_Rules_Red_trans
      >> qexists_tac `CL_Expr_instantiate1 b v 0`
      >> simp [CL_Rules_Red_zeta]
      >> metis_tac [CL_Rules_WhnfCoreBridge_def])
  >> rename1 `CL_Rules_Red env d (CL_Expr_proj sn i pe) e'`
  >> drule_then strip_assume_tac CL_whnf_proj_inv
  >> gvs [CL_Rules_Red_refl]
  >> `CL_Rules_Red env d pe e2`
       by metis_tac [CL_Rules_WhnfCoreBridge_def, CL_Rules_WhnfBridge_def]
  >> `CL_Rules_Red env d (CL_Expr_proj sn i pe) (CL_Expr_proj sn i e2)`
       by metis_tac [CL_Rules_Red_projArg]
  >> `CL_Rules_Red env d (CL_Expr_proj sn i e2) m`
       by metis_tac [CL_Rules_reduceProjCore_bridge]
  >> `CL_Rules_Red env d m e'` by metis_tac [CL_Rules_WhnfCoreBridge_def]
  >> metis_tac [CL_Rules_Red_trans]
QED

(* Lean: ConLeche.Rules.whnfStep_bridge  Verify_Rules_RedBridge.lean:385 *)
Theorem CL_Rules_whnfStep_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge mu eager env fuel ==>
    CL_Rules_WhnfBridge mu eager env fuel ==>
    (!(d:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(e:CL_Expr) (e':CL_Expr). k e = CL_Except_ok e' ==> CL_Rules_Red env d e e') ==>
       (!(e:CL_Expr) (e':CL_Expr).
          CL_whnfStep_CheckM (CL_pureFns mu eager env fuel) env d k e = CL_Except_ok e' ==>
          CL_Rules_Red env d e e'))
Proof
  rpt strip_tac
  >> drule_then strip_assume_tac CL_whnfStep_inv
  >> fs [CL_Rules_WhnfCoreBridge_def]
  >> `CL_Rules_Red env d e e1` by metis_tac []
  >> gvs []
  >> metis_tac [CL_Rules_Red_trans, CL_Rules_Red_delta, CL_Rules_reduceNat_bridge]
QED

(* Lean: ConLeche.Rules.whnfLoop_bridge  Verify_Rules_RedBridge.lean:402 *)
Theorem CL_Rules_whnfLoop_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge mu eager env fuel ==>
    CL_Rules_WhnfBridge mu eager env fuel ==>
    (!(d:num) (n:num) (e:CL_Expr) (e':CL_Expr).
       CL_whnfLoop_CheckM (CL_pureFns mu eager env fuel) env d n e = CL_Except_ok e' ==>
       CL_Rules_Red env d e e')
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac
  >> Induct_on `n`
  >- simp [Once CL_whnfLoop_CheckM_def]
  >> simp [Once CL_whnfLoop_CheckM_def]
  >> metis_tac [CL_Rules_whnfStep_bridge]
QED

(* Lean: ConLeche.Rules.whnf_bridge_succ  Verify_Rules_RedBridge.lean:411 *)
Theorem CL_Rules_whnf_bridge_succ:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge mu eager env fuel ==>
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_WhnfBridge mu eager env (fuel + 1)
Proof
  rpt strip_tac
  >> simp [CL_Rules_WhnfBridge_def, CL_whnf_succ, CL_whnfBody_CheckM_def]
  >> metis_tac [CL_Rules_whnfLoop_bridge]
QED
