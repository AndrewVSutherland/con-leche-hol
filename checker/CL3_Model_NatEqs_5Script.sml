Theory CL3_Model_NatEqs_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Sat
  CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Claims_1
  CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natEqLaw_of_run  Model_NatEqs.lean:589 *)
Theorem CL_Model_natEqLaw_of_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (FF:num).
          CL_Model_DefEqClaim L env (FST mp) psi FF ==>
          (!(ciN:CL_ConstantInfo).
             CL_Env_findQ env CL_natName = SOME ciN ==>
             (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
             (!(rho:num -> 'V). CL_SetTheory_IsTy L (CL_Model_natLeafV L env (FST mp) psi rho)) ==>
             (!(lhs:CL_Expr) (rhs:CL_Expr) (la:CL_Term_Term) (ra:CL_Term_Term).
                CL_isDefEqCore CL_CheckMode_verified F env FF 2 lhs rhs = CL_Except_ok T ==>
                CL_Expr_WScoped 2 lhs ==>
                CL_Expr_looseBVarsBounded 0 lhs ==>
                CL_Expr_LeavesBounded lhs ==>
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves lhs) ==> FST l < 2 /\ SND l = CL_Expr_const CL_natName []) ==>
                CL_Expr_WScoped 2 rhs ==>
                CL_Expr_looseBVarsBounded 0 rhs ==>
                CL_Expr_LeavesBounded rhs ==>
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves rhs) ==> FST l < 2 /\ SND l = CL_Expr_const CL_natName []) ==>
                (!(SS:(num -> 'V) -> 'V).
                   (!(rho:num -> 'V).
                      CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) psi) rho ==>
                      CL_SetTheory_IsTy L (SS rho)) ==>
                   CL_Verify_denote (FST mp) env psi 2 lhs = SOME la ==>
                   (!(rho:num -> 'V).
                      CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) psi) rho ==>
                      CL_Semantics_WellDenoted L rho la /\ L.Mem (CL_Semantics_interp L rho la) (SS rho)) ==>
                   CL_Verify_denote (FST mp) env psi 2 rhs = SOME ra ==>
                   (!(rho:num -> 'V).
                      CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) psi) rho ==>
                      CL_Semantics_WellDenoted L rho ra /\ L.Mem (CL_Semantics_interp L rho ra) (SS rho)) ==>
                   (!(rho:num -> 'V) (x:'V) (y:'V).
                      L.Mem x (CL_Semantics_interp L rho (FST mp CL_natName psi)) ==>
                      L.Mem y (CL_Semantics_interp L rho (FST mp CL_natName psi)) ==>
                      CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) la =
                        CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) ra))))))
Proof
  rpt strip_tac >> PairCases_on ‘mp’ >> gvs [] >>
  ‘CL_Semantics_Sat (L:'V CL_SetTheory_ops) (CL_Model_natCtx2 L env mp0 psi)
      (CL_Semantics_cons y (CL_Semantics_cons x rho))’ by
    metis_tac [CL_Model_sat_natCtx2, CL_Model_natLeafV_def, CL_Model_natLeafAV_def] >>
  ‘CL_Model_CtxOk (L:'V CL_SetTheory_ops) env mp0 psi 2 (CL_Model_natCtx2 L env mp0 psi) lhs’ by
    metis_tac [CL_Model_ctxOk_natCtx2] >>
  ‘CL_Model_CtxOk (L:'V CL_SetTheory_ops) env mp0 psi 2 (CL_Model_natCtx2 L env mp0 psi) rhs’ by
    metis_tac [CL_Model_ctxOk_natCtx2] >>
  qpat_x_assum ‘CL_Model_DefEqClaim _ _ _ _ _’
    (mp_tac o Q.SPECL [‘2’, ‘lhs’, ‘rhs’, ‘CL_Model_natCtx2 (L:'V CL_SetTheory_ops) env mp0 psi’] o
      REWRITE_RULE [CL_Model_DefEqClaim_def]) >>
  rpt (impl_tac >- metis_tac []) >>
  disch_then (mp_tac o Q.SPECL [‘la’, ‘ra’]) >>
  rpt (impl_tac >- metis_tac []) >>
  disch_then (mp_tac o Q.SPEC ‘CL_Semantics_cons (y:'V) (CL_Semantics_cons x rho)’) >>
  metis_tac [CL_SetTheory_IsTy_eq_of_ne_pt]
QED
