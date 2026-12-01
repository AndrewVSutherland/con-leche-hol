Theory CL3_Verify_InferLeaves_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CL_Verify_InferLemmas_1 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CL_Verify_Shift_2 CLT_Kernel_Level CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Verify_Shift CLT_Verify_InferLeaves
  CL_Verify_InstLevels_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem leaves_instantiate:
  !e a k. CL_Expr_LeavesBounded e /\ CL_Expr_LeavesBounded a ==>
    CL_Expr_LeavesBounded (CL_Expr_instantiate1 e a k)
Proof
  rw [CL_Expr_LeavesBounded_def] >>
  drule CL_Expr_fvarLeaves_instantiate1 >> metis_tac []
QED

Theorem leaves_parts:
  (CL_Expr_LeavesBounded (CL_Expr_fvar i ty) <=>
    CL_Expr_looseBVarsBounded 0 ty /\ CL_Expr_LeavesBounded ty) /\
  (CL_Expr_LeavesBounded (CL_Expr_app f a) <=>
    CL_Expr_LeavesBounded f /\ CL_Expr_LeavesBounded a) /\
  (CL_Expr_LeavesBounded (CL_Expr_lam ty b) <=>
    CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded b) /\
  (CL_Expr_LeavesBounded (CL_Expr_letE ty a b) <=>
    CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded a /\ CL_Expr_LeavesBounded b) /\
  (CL_Expr_LeavesBounded (CL_Expr_proj sn i e) <=> CL_Expr_LeavesBounded e)
Proof
  simp [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac [SND]
QED

Theorem found_type_bounded:
  CL_EnvWF env /\ CL_Env_findQ env n = SOME ci ==>
  CL_Expr_looseBVarsBounded 0 (CL_ConstantInfo_toConstantVal ci).type
Proof
  metis_tac [CL_EnvWF_def, CL_ConstWF_def, CL_Env_findQ_mem]
QED

(* Lean: ConLeche.inferTypeCore_looseBVars  Verify_InferLeaves.lean:905 *)
Theorem CL_inferTypeCore_looseBVars:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeCore mode eager env fuel d e = CL_Except_ok t ==>
       CL_Expr_WScoped d e ==>
       CL_Expr_looseBVarsBounded 0 e ==>
       CL_Expr_LeavesBounded e ==>
       CL_Expr_looseBVarsBounded 0 t)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `fuel`
  >- simp [CL_inferTypeCore_zero] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [ADD1, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def, leaves_parts] >>
  rpt strip_tac
  >- gvs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
  >- gvs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Expr_looseBVarsBounded_def]
  >- (rename1 `CL_inferTypeCore _ _ env _ _ (CL_Expr_const name us) = _` >>
      Cases_on `CL_Env_findQ env name` >>
      gvs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Except_bind_simps] >>
      gvs [AllCaseEqs(), CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
      metis_tac [found_type_bounded])
  >- (drule CL_inferTypeCore_app_inv >> strip_tac >> gvs [] >>
      `CL_Expr_looseBVarsBounded 0 tf` by metis_tac [] >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_forallE ty' body')` by
        metis_tac [CL_whnf_looseBVars] >>
      fs [CL_Expr_looseBVarsBounded_def] >>
      metis_tac [CL_Expr_looseBVarsBounded_instantiate1_gen, ADD_CLAUSES])
  >- (drule CL_inferTypeCore_lam_inv >> strip_tac >> gvs [] >>
      rename1 `CL_inferTypeCore _ _ _ fuel (d + 1)
        (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) = CL_Except_ok bt` >>
      `CL_Expr_LeavesBounded (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
        (irule leaves_instantiate >> simp [leaves_parts]) >>
      `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
        metis_tac [CL_Expr_WScoped_instantiate1] >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
        metis_tac [CL_looseBVarsBounded_instantiate1, ADD_CLAUSES] >>
      `CL_Expr_looseBVarsBounded 0 bt` by metis_tac [] >>
      simp [CL_Expr_looseBVarsBounded_def] >>
      metis_tac [CL_looseBVarsBounded_abstract1, ADD_CLAUSES])
  >- (drule CL_inferTypeCore_forall_inv >> strip_tac >>
      gvs [CL_Expr_looseBVarsBounded_def])
  >- (drule CL_inferTypeCore_letE_inv >> strip_tac >>
      rename1 `CL_inferTypeCore _ _ _ fuel d (CL_Expr_instantiate1 body v 0) = CL_Except_ok t` >>
      `CL_Expr_LeavesBounded (CL_Expr_instantiate1 body v 0)` by metis_tac [leaves_instantiate] >>
      `CL_Expr_WScoped d (CL_Expr_instantiate1 body v 0)` by metis_tac [CL_Expr_WScoped_instantiate1_gen] >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body v 0)` by
        metis_tac [CL_Expr_looseBVarsBounded_instantiate1_gen, ADD_CLAUSES] >>
      metis_tac [])
  >- (rename1 `CL_inferTypeCore _ _ _ _ _ (CL_Expr_lit lit) = _` >> Cases_on `lit` >>
      gvs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, AllCaseEqs(), CL_Expr_looseBVarsBounded_def])
  >- (drule CL_inferTypeCore_proj_inv >> strip_tac >> gvs [] >>
      `CL_Expr_looseBVarsBounded 0 tpe` by metis_tac [] >>
      `CL_Expr_looseBVarsBounded 0 te` by metis_tac [CL_whnf_looseBVars] >>
      metis_tac [CL_projEntry_typeAt_looseBVars, CL_looseBVarsBounded_getAppArgs])
QED
