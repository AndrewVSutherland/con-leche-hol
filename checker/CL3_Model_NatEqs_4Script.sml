Theory CL3_Model_NatEqs_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_Basis_Names
  CLT_Semantics_WellDenoted CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift
  CLT_Kernel_ExprOps CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctxOk_natCtx2  Model_NatEqs.lean:565 *)
Theorem CL_Model_ctxOk_natCtx2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ciN:CL_ConstantInfo).
          CL_Env_findQ env CL_natName = SOME ciN ==>
          (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
          (!(rho:num -> 'V). CL_SetTheory_IsTy L (CL_Model_natLeafV L env m psi rho)) ==>
          (!(e:CL_Expr).
             (!(l:num # CL_Expr).
                MEM l (CL_Expr_fvarLeaves e) ==> FST l < 2 /\ SND l = CL_Expr_const CL_natName []) ==>
             CL_Model_CtxOk L env m psi 2 (CL_Model_natCtx2 L env m psi) e)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  simp [CL_Model_CtxOk_def, CL_Model_natCtx2_def] >>
  rpt gen_tac >> disch_tac >>
  `FST l < 2 /\ SND l = CL_Expr_const CL_natName []` by metis_tac [] >>
  `CL_Verify_denote m env psi 2 (CL_Expr_const CL_natName []) =
   SOME (CL_Model_natLeafAV L env m psi)` by
    (simp [CL_Model_natLeafAV_def] >> metis_tac [CL_Model_denote_levelless_const]) >>
  `FST l = 0 \/ FST l = 1` by decide_tac >>
  simp [CL_Expr_fvarsBelow_def] >>
  qexists_tac `CL_Model_natLeafAV L env m psi` >>
  gvs [oEL_def] >>
  (conj_tac >- metis_tac [CL_Model_natLeafAV_interp_closed] >>
   fs [CL_Model_WellDenotedTy_def, CL_Model_natLeafV_def,
       CL_Model_natLeafAV_def, CL_Model_EnvModel_def])
QED
