Theory CL3_Verify_InferLemmas_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem whnfCore_succ_eq[local]:
  CL_whnfCore mode eager env (fuel + 1) d e c =
  CL_whnfCoreBody_CheckM mode (CL_pureFns mode eager env fuel) env c d e
Proof
  simp [GSYM ADD1, CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def,
        CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

Theorem inferTypeCore_succ_eq[local]:
  CL_inferTypeCore mode eager env (fuel + 1) d e =
  CL_inferBody_CheckM (CL_pureFns mode eager env fuel) env d e
Proof
  simp [GSYM ADD1, CL_inferTypeCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

Theorem defeqArg_eq[local]:
  CL_defeqArg_CheckM (CL_pureFns mode eager env fuel) d a ta ty =
  CL_isDefEqCore mode (CL_argEager eager a) env fuel d ta ty
Proof
  Cases_on ‘CL_Expr_isEagerReduce a’ >> Cases_on ‘fuel’ >>
  simp [CL_defeqArg_CheckM_def, CL_argEager_def, CL_isDefEqCore_def,
        CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.whnf_app_inv  Verify_InferLemmas.lean:37 *)
Theorem CL_whnf_app_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (f:CL_Expr) (a:CL_Expr) (e':CL_Expr) (c:bool).
    CL_whnfCore mode eager env (fuel + 1) d (CL_Expr_app f a) c = CL_Except_ok e' ==>
    (?(f':CL_Expr).
       CL_whnfCore mode eager env fuel d f c = CL_Except_ok f' /\
       ((?(ty:CL_Expr) (body:CL_Expr).
           f' = CL_Expr_lam ty body /\
           CL_whnfCore mode eager env fuel d (CL_Expr_instantiate1 body a 0) c = CL_Except_ok e') \/
        (?(e'':CL_Expr).
           CL_iotaRecFueled mode eager env fuel d (CL_Expr_app f' a) = CL_Except_ok (SOME e'') /\
           CL_whnfCore mode eager env fuel d e'' c = CL_Except_ok e') \/
        e' = CL_Expr_app f' a))
Proof
  rpt gen_tac >>
  simp [Once whnfCore_succ_eq, CL_whnfCoreBody_CheckM_def,
        GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def, CL_iotaRecFueled_def,
        CL_Except_bind_ok] >>
  disch_then (qx_choose_then ‘f0’ strip_assume_tac) >>
  qexists_tac ‘f0’ >> simp [] >>
  Cases_on ‘f0’ >> fs [CL_Except_bind_ok] >>
  rpt (qpat_x_assum ‘?x. _’ strip_assume_tac) >>
  rename1 ‘CL_iotaRec_CheckM _ _ _ _ _ = CL_Except_ok o0’ >>
  Cases_on ‘o0’ >> fs [] >> metis_tac []
QED

(* Lean: ConLeche.whnfStep_inv  Verify_InferLemmas.lean:81 *)
Theorem CL_whnfStep_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (e:CL_Expr) (e':CL_Expr).
    CL_whnfStep_CheckM (CL_pureFns mode eager env fuel) env d k e = CL_Except_ok e' ==>
    (?(e1:CL_Expr).
       CL_whnfCore mode eager env fuel d e F = CL_Except_ok e1 /\
       ((?(e2:CL_Expr).
           CL_reduceNatFueled mode eager env fuel d e1 = CL_Except_ok (SOME e2) /\
           (CL_Expr_isLit e2 /\ e' = e2 \/ k e2 = CL_Except_ok e')) \/
        CL_reduceNatFueled mode eager env fuel d e1 = CL_Except_ok NONE /\
        (?(e2:CL_Expr). CL_unfoldDefinition env e1 = SOME e2 /\ k e2 = CL_Except_ok e') \/
        CL_reduceNatFueled mode eager env fuel d e1 = CL_Except_ok NONE /\
        CL_unfoldDefinition env e1 = NONE /\
        e' = e1))
Proof
  rpt gen_tac >>
  simp [CL_whnfStep_CheckM_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def,
        CL_reduceNatFueled_def, CL_Except_bind_ok] >>
  disch_then strip_assume_tac >>
  rename1 ‘CL_whnfCore _ _ _ _ _ e F = CL_Except_ok e0’ >>
  rename1 ‘CL_reduceNat_CheckM _ _ _ e0 = CL_Except_ok o0’ >>
  qexists_tac ‘e0’ >> simp [] >>
  Cases_on ‘o0’ >> fs []
  >- (Cases_on ‘CL_unfoldDefinition env e0’ >> fs [] >> metis_tac []) >>
  rename1 ‘CL_reduceNat_CheckM _ _ _ _ = CL_Except_ok (SOME e2)’ >>
  Cases_on ‘CL_Expr_isLit e2’ >> fs [] >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCore_lam_inv  Verify_InferLemmas.lean:136 *)
Theorem CL_inferTypeCore_lam_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (body:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_lam ty body) = CL_Except_ok t ==>
    (?(tty:CL_Expr) (u:CL_Level) (bt:CL_Expr).
       CL_inferTypeCore mode eager env fuel d ty = CL_Except_ok tty /\
       CL_whnf mode eager env fuel d tty = CL_Except_ok (CL_Expr_sort u) /\
       CL_inferTypeCore mode eager env fuel (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) =
         CL_Except_ok bt /\
       t = CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0))
Proof
  rpt gen_tac >>
  simp [Once inferTypeCore_succ_eq, CL_inferBody_CheckM_def,
        GSYM CL_inferTypeCore_def,
        GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_Except_bind_ok] >>
  disch_then strip_assume_tac >>
  rename1 ‘CL_whnf _ _ _ _ _ _ = CL_Except_ok w0’ >>
  Cases_on ‘w0’ >> fs [CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCore_app_inv  Verify_InferLemmas.lean:179 *)
Theorem CL_inferTypeCore_app_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (f:CL_Expr) (a:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_app f a) = CL_Except_ok t ==>
    (?(tf:CL_Expr) (ty':CL_Expr) (body':CL_Expr).
       CL_inferTypeCore mode eager env fuel d f = CL_Except_ok tf /\
       CL_whnf mode eager env fuel d tf = CL_Except_ok (CL_Expr_forallE ty' body') /\
       t = CL_Expr_instantiate1 body' a 0 /\
       (?(ta:CL_Expr).
          CL_inferTypeCore mode eager env fuel d a = CL_Except_ok ta /\
          CL_isDefEqCore mode (CL_argEager eager a) env fuel d ta ty' = CL_Except_ok T))
Proof
  rpt gen_tac >>
  simp [Once inferTypeCore_succ_eq, CL_inferBody_CheckM_def,
        GSYM CL_inferTypeCore_def,
        GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, defeqArg_eq, CL_Except_bind_ok] >>
  disch_then strip_assume_tac >>
  rename1 ‘CL_whnf _ _ _ _ _ _ = CL_Except_ok w0’ >>
  Cases_on ‘w0’ >> fs [CL_Except_bind_ok, CL_Except_bind_simps] >>
  rpt (qpat_x_assum ‘?x. _’ strip_assume_tac) >>
  rename1 ‘CL_isDefEqCore _ _ _ _ _ _ _ = CL_Except_ok b0’ >>
  Cases_on ‘b0’ >> fs [CL_Except_bind_simps] >> metis_tac []
QED
