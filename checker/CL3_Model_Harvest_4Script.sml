Theory CL3_Model_Harvest_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Level CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Pt CLT_Verify_Shift
  CL_Verify_Level_1 CLT_Verify_Denote CL_SetTheory_Derive_Univ_1 CLT_Verify_InferLeaves
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Model_Capstone_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1
  CL3_Model_Rules_Recompose_1 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_DeclRun_1 CL3_Model_CtxOkKit_1
  CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.propTypeRun_mem_univZero  Model_Harvest.lean:156 *)
Theorem CL_Model_propTypeRun_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ty:CL_Expr).
          CL_Expr_WScoped 0 ty ==>
          CL_Expr_looseBVarsBounded 0 ty ==>
          CL_Expr_LeavesBounded ty ==>
          CL_Expr_fvarLeaves ty = [] ==>
          CL_Semantics_PropTypeRun env ty ==>
          (!(psi:CL_Name -> num) (Ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 ty = SOME Ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho Ta) (CL_SetTheory_univZero L)))))
Proof
  rw [CL_Semantics_PropTypeRun_def] >>
  `CL_Model_Rules_RulesInputs L env (FST mp) psi` by
    metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Model_WhnfClaim L env (FST mp) psi FF /\
   CL_Model_InferClaim L env (FST mp) psi FF` by
    metis_tac [CL_Model_Rules_checkSoundAt] >>
  `CL_Model_InferReads L env (FST mp) psi FF` by
    metis_tac [CL_Model_inferReads_of] >>
  `CL_Model_SortSemAt L env (FST mp) psi FF` by
    metis_tac [CL_Model_sortSemAt_of_claims] >>
  `CL_Model_CtxOk L env (FST mp) psi 0 [] ty` by
    metis_tac [CL_Model_CtxOk_nil] >>
  `CL_Semantics_Sat L [] rho` by metis_tac [CL_Semantics_Sat_nil] >>
  `CL_whnf CL_CheckMode_verified F env FF 0 stype =
     CL_Except_ok (CL_Expr_sort u)` by metis_tac [CL_ensureSortCore_inv] >>
  `CL_Level_eval psi u = 0` by metis_tac [CL_Level_isEquiv_sound, CL_Level_eval_def] >>
  qpat_x_assum `CL_Model_SortSemAt _ _ _ _ _`
    (mp_tac o Q.SPECL [`0`, `ty`, `stype`, `u`, `[]`, `Ta`] o
      REWRITE_RULE [CL_Model_SortSemAt_def]) >>
  simp [CL_SetTheory_univ_zero]
QED
