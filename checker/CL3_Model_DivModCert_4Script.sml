Theory CL3_Model_DivModCert_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Semantics_DivModEval_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1
  CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4
  CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Model_CtxOkKit_1
  CL3_Model_DivModCert_1 CL3_Model_DivModCert_2 CL3_Model_DivModCert_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.certValue  Model_DivModCert.lean:380 *)
Theorem CL_Model_certValue:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num).
          (!(d:num) (e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             (?(ea:CL_Term_Term). CL_Verify_denote (FST mp) env psi d e = SOME ea)) ==>
          CL_Model_InferReads L env (FST mp) psi FF ==>
          CL_Model_InferClaim L env (FST mp) psi FF ==>
          CL_Model_DefEqClaim L env (FST mp) psi FF ==>
          (!(c:CL_Name) (annVal:CL_Expr) (st:CL_Expr list # CL_Expr) (proof:CL_Expr).
             CL_CertRunFacts CL_CheckMode_verified env FF c annVal st proof ==>
             (!(Deltaa:CL_Term_Term list).
                CL_Expr_WScoped 4
                  (CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
                     (MAP (CL_Expr_substConst0 c annVal) (FST st))) ==>
                CL_Expr_looseBVarsBounded 0
                  (CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
                     (MAP (CL_Expr_substConst0 c annVal) (FST st))) ==>
                CL_Expr_LeavesBounded
                  (CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
                     (MAP (CL_Expr_substConst0 c annVal) (FST st))) ==>
                CL_Model_CtxOk L env (FST mp) psi 4 Deltaa
                  (CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
                     (MAP (CL_Expr_substConst0 c annVal) (FST st))) ==>
                CL_Expr_WScoped 4 (CL_Expr_substConst0 c annVal (SND st)) ==>
                CL_Expr_looseBVarsBounded 0 (CL_Expr_substConst0 c annVal (SND st)) ==>
                CL_Expr_LeavesBounded (CL_Expr_substConst0 c annVal (SND st)) ==>
                CL_Model_CtxOk L env (FST mp) psi 4 Deltaa (CL_Expr_substConst0 c annVal (SND st)) ==>
                (!(vE:CL_Term_Term).
                   CL_Verify_denote (FST mp) env psi 4 (CL_Expr_substConst0 c annVal (SND st)) = SOME vE ==>
                   (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho vE) ==>
                   (!(rho:num -> 'V).
                      CL_Semantics_Sat L Deltaa rho ==> (?(w:'V). L.Mem w (CL_Semantics_interp L rho vE))))))))
Proof
  rpt strip_tac >>
  fs [CL_CertRunFacts_def] >>
  qabbrev_tac ‘applied = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
    (MAP (CL_Expr_substConst0 c annVal) (FST st))’ >>
  qabbrev_tac ‘stmt = CL_Expr_substConst0 c annVal (SND st)’ >>
  ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def] >>
  qpat_x_assum ‘!d e t. _’ (qspecl_then [‘4’, ‘applied’, ‘tp’] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum ‘CL_Model_InferReads _ _ _ _ _’
    (qspecl_then [‘4’, ‘applied’, ‘tp’, ‘Deltaa’, ‘ea’] mp_tac o
      REWRITE_RULE [CL_Model_InferReads_def]) >>
  simp [] >> strip_tac >>
  qpat_x_assum ‘CL_Model_InferClaim _ _ _ _ _’
    (qspecl_then [‘4’, ‘applied’, ‘tp’, ‘Deltaa’] mp_tac o
      REWRITE_RULE [CL_Model_InferClaim_def]) >>
  simp [] >> strip_tac >>
  ‘CL_Expr_WScoped 4 tp’ by metis_tac [CL_inferTypeCore_WScoped] >>
  ‘CL_Expr_looseBVarsBounded 0 tp’ by metis_tac [CL_inferTypeCore_looseBVars] >>
  ‘!l. MEM l (CL_Expr_fvarLeaves tp) ==> MEM l (CL_Expr_fvarLeaves applied)’
    by metis_tac [CL_inferTypeCore_fvarLeaves] >>
  ‘CL_Expr_LeavesBounded tp’ by
    (fs [CL_Expr_LeavesBounded_def] >> metis_tac []) >>
  ‘CL_Model_CtxOk L env (FST mp) psi 4 Deltaa tp’ by
    (irule CL_Model_CtxOk_of_subset >> metis_tac []) >>
  fs [CL_Model_WellDenotedTy_def, IMP_CONJ_THM, FORALL_AND_THM] >>
  qpat_x_assum ‘CL_Model_DefEqClaim _ _ _ _ _’
    (qspecl_then [‘4’, ‘tp’, ‘stmt’, ‘Deltaa’] mp_tac o
      REWRITE_RULE [CL_Model_DefEqClaim_def]) >>
  simp [] >> disch_tac >>
  ‘CL_Semantics_interp L rho ta = CL_Semantics_interp L rho vE’ by
    (irule CL_Model_eq_of_IsTy_of_ne_pt >> metis_tac []) >>
  qexists_tac ‘CL_Semantics_interp L rho ea’ >> metis_tac []
QED
