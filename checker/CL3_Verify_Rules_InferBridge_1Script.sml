Theory CL3_Verify_Rules_InferBridge_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Name CLT_Kernel_Name
  CLT3_Kernel_Core CLT_Kernel_Level CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT3_Kernel_CoreDefs
  CLT_Rules_Rel CLT_Kernel_ExprOps CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_CoreIO_1 CL3_Verify_Rules_Defs_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_InferIOLemmas_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.inferTypeCore_sort_inv  Verify_Rules_InferBridge.lean:48 *)
Theorem CL_Rules_inferTypeCore_sort_inv:
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (u:CL_Level) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_sort u) = CL_Except_ok t ==>
    t = CL_Expr_sort (CL_Level_succ u)
Proof
  simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.Rules.inferTypeCore_fvar_inv  Verify_Rules_InferBridge.lean:56 *)
Theorem CL_Rules_inferTypeCore_fvar_inv:
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (idx:num) (ty:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_fvar idx ty) = CL_Except_ok t ==>
    idx < d /\ t = ty
Proof
  rpt gen_tac >> Cases_on ‘idx < d’ >> simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.Rules.inferTypeCore_bvar_inv  Verify_Rules_InferBridge.lean:69 *)
Theorem CL_Rules_inferTypeCore_bvar_inv:
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (i:num) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_bvar i) = CL_Except_ok t ==> F
Proof
  simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.Rules.inferTypeCore_const_inv_full  Verify_Rules_InferBridge.lean:75 *)
Theorem CL_Rules_inferTypeCore_const_inv_full:
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (n:CL_Name) (us:CL_Level list) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_const n us) = CL_Except_ok t ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci /\
       LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
       t =
         CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
           (CL_ConstantInfo_toConstantVal ci).type)
Proof
  rpt gen_tac >> Cases_on ‘CL_Env_findQ env n’ >>
  simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Except_bind_simps] >>
  Cases_on ‘LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal x).levelParams’ >>
  simp [CL_Except_bind_simps]
QED

(* Lean: ConLeche.Rules.inferTypeCore_natLit_inv'  Verify_Rules_InferBridge.lean:100 *)
Theorem CL_Rules_inferTypeCore_natLit_inv':
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (k:num) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_lit (CL_Literal_natVal k)) = CL_Except_ok t ==>
    CL_natLitStored env /\ t = CL_Expr_const CL_natName []
Proof
  rpt gen_tac >> Cases_on ‘CL_natLitStored env’ >> simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.Rules.inferTypeCore_strLit_inv'  Verify_Rules_InferBridge.lean:113 *)
Theorem CL_Rules_inferTypeCore_strLit_inv':
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (s:CL_String) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_lit (CL_Literal_strVal s)) = CL_Except_ok t ==>
    CL_strLitStored env /\ t = CL_Expr_const CL_stringName []
Proof
  rpt gen_tac >> Cases_on ‘CL_strLitStored env’ >> simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
QED

(* Lean: ConLeche.Rules.inferTypeCoreIO_bvar_inv  Verify_Rules_InferBridge.lean:126 *)
Theorem CL_Rules_inferTypeCoreIO_bvar_inv:
  !(env:CL_Env) (fuel:num) (mode:CL_CheckMode) (eager:bool) (d:num) (i:num) (t:CL_Expr).
    CL_inferTypeCoreIO mode eager env (fuel + 1) d (CL_Expr_bvar i) = CL_Except_ok t ==> F
Proof
  simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def]
QED

Theorem inferBridge_full_guard:
  !mu eager env fuel entry us.
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    CL_checkProjGuard_CheckM (CL_pureFns mu eager env fuel).inferIO
      (CL_pureFns mu eager env fuel).whnf env entry us = CL_Except_ok () ==>
    CL_Rules_ProjGuard env entry us
Proof
  rpt strip_tac >>
  irule (Q.SPECL [‘env’, ‘(CL_pureFns mu eager env fuel).inferIO’,
                 ‘(CL_pureFns mu eager env fuel).whnf’]
         CL_Rules_checkProjGuard_bridge) >>
  simp [GSYM CL_inferTypeIO_def, CL3_Verify_Knot_2Theory.CL_whnf_def] >>
  metis_tac [CL_Rules_WhnfBridge_def, CL_Rules_inferTypeIO_bridge]
QED

Theorem inferBridge_io_guard:
  !mu eager env fuel entry us.
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    CL_checkProjGuard_CheckM (CL_pureFnsIO mu eager env fuel).infer
      (CL_pureFnsIO mu eager env fuel).whnf env entry us = CL_Except_ok () ==>
    CL_Rules_ProjGuard env entry us
Proof
  rpt strip_tac >>
  irule (Q.SPECL [‘env’, ‘(CL_pureFnsIO mu eager env fuel).infer’,
                 ‘(CL_pureFnsIO mu eager env fuel).whnf’]
         CL_Rules_checkProjGuard_bridge) >>
  simp [CL_inferIO_def, CL_pureFnsIO_whnf] >>
  metis_tac [CL_Rules_WhnfBridge_def, CL_Rules_InferIOBridge_def]
QED

(* Lean: ConLeche.Rules.infer_bridge_succ  Verify_Rules_InferBridge.lean:132 *)
Theorem CL_Rules_infer_bridge_succ:
  !(mu:CL_CheckMode) (env:CL_Env) (fuel:num) (eager:bool).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu eager env fuel ==>
    CL_Rules_DefEqBridge mu T env fuel ==>
    CL_Rules_InferBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    CL_Rules_InferBridge mu eager env (fuel + 1)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> strip_tac >> strip_tac >>
  drule inferBridge_full_guard >> simp [] >> disch_tac >>
  fs [CL_Rules_WhnfBridge_def, CL_Rules_DefEqBridge_def, CL_Rules_InferBridge_def] >>
  rpt gen_tac >> Cases_on ‘e’ >> strip_tac
  >- metis_tac [CL_Rules_inferTypeCore_bvar_inv]
  >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_fvar_inv >>
      gvs [] >> irule CL_Rules_Infer_fvar >> simp [])
  >- (drule_then SUBST_ALL_TAC CL_Rules_inferTypeCore_sort_inv >>
      irule CL_Rules_Infer_sort)
  >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_const_inv_full >>
      gvs [] >> irule CL_Rules_Infer_const >> metis_tac [])
  >- (drule_then strip_assume_tac CL_inferTypeCore_app_inv >>
      gvs [] >> rename1 ‘CL_Expr_app f a’ >>
      Cases_on ‘CL_Expr_isEagerReduce a’ >> irule CL_Rules_Infer_app >>
      fs [CL_argEager_def] >> metis_tac [])
  >- (drule_then strip_assume_tac CL_inferTypeCore_lam_inv >>
      gvs [] >> irule CL_Rules_Infer_lam >> metis_tac [])
  >- (drule_then strip_assume_tac CL_inferTypeCore_forall_inv >>
      gvs [] >> irule CL_Rules_Infer_forallE >> metis_tac [CL_ensureSortCore_inv])
  >- (drule_then strip_assume_tac CL_inferTypeCore_letE_inv >>
      irule CL_Rules_Infer_letE >> metis_tac [CL_ensureSortCore_inv])
  >- (rename1 ‘CL_Expr_lit lit’ >> Cases_on ‘lit’ >> gvs []
      >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_natLit_inv' >>
          gvs [] >> irule CL_Rules_Infer_natLit >> simp [])
      >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_strLit_inv' >>
          gvs [] >> irule CL_Rules_Infer_strLit >> simp []))
  >- (drule_then strip_assume_tac CL_inferTypeCore_proj_inv >>
      gvs [] >> irule CL_Rules_Infer_proj >> metis_tac [])
QED

(* Lean: ConLeche.Rules.inferIO_bridge_succ  Verify_Rules_InferBridge.lean:184 *)
Theorem CL_Rules_inferIO_bridge_succ:
  !(mu:CL_CheckMode) (env:CL_Env) (fuel:num) (eager:bool).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env fuel ==>
    CL_Rules_InferIOBridge mu eager env (fuel + 1)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule inferBridge_io_guard >> simp [] >> disch_tac >>
  fs [CL_Rules_WhnfBridge_def, CL_Rules_InferIOBridge_def] >>
  rpt gen_tac >> Cases_on ‘e’ >>
  simp [CL_inferTypeCoreIO_fvar_eq, CL_inferTypeCoreIO_sort_eq,
        CL_inferTypeCoreIO_const_eq, CL_inferTypeCoreIO_lit_eq] >> strip_tac
  >- metis_tac [CL_Rules_inferTypeCoreIO_bvar_inv]
  >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_fvar_inv >>
      gvs [] >> irule CL_Rules_Infer_fvar >> simp [])
  >- (drule_then SUBST_ALL_TAC CL_Rules_inferTypeCore_sort_inv >>
      irule CL_Rules_Infer_sort)
  >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_const_inv_full >>
      gvs [] >> irule CL_Rules_Infer_const >> metis_tac [])
  >- (drule_then strip_assume_tac CL_inferTypeCoreIO_app_inv >>
      gvs [] >> irule CL_Rules_Infer_app >> simp [] >> metis_tac [])
  >- (drule_then strip_assume_tac CL_inferTypeCoreIO_lam_inv >>
      gvs [] >> irule CL_Rules_Infer_lam >> simp [] >> metis_tac [])
  >- (drule_then strip_assume_tac CL_inferTypeCoreIO_forall_inv >>
      gvs [] >> irule CL_Rules_Infer_forallE >> metis_tac [CL_ensureSortCore_inv])
  >- (drule_then assume_tac CL_inferTypeCoreIO_letE_inv >>
      irule CL_Rules_Infer_letE >> simp [] >> metis_tac [])
  >- (rename1 ‘CL_Expr_lit lit’ >> Cases_on ‘lit’ >> gvs []
      >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_natLit_inv' >>
          gvs [] >> irule CL_Rules_Infer_natLit >> simp [])
      >- (drule_then strip_assume_tac CL_Rules_inferTypeCore_strLit_inv' >>
          gvs [] >> irule CL_Rules_Infer_strLit >> simp []))
  >- (drule_then strip_assume_tac CL_inferTypeCoreIO_proj_inv >>
      gvs [] >> irule CL_Rules_Infer_proj >> metis_tac [])
QED
