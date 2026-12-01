Theory CL3_Model_DivModCert_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2
  CL3_Model_Tiers_3 CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_DivModCert_1
  CL3_Model_DivModCert_2 CL3_Model_DivModCert_3 CL3_Model_DivModCert_4 CL3_Model_DivModCert_5
  CL3_Model_DivModCert_6 CL3_Model_DivModCert_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.dmWalkInputs  Model_DivModCert.lean:997 *)
Theorem CL_Model_dmWalkInputs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          (!(rho0:num -> 'V).
             (!(n:CL_Name).
                MEM n (CL_natZeroName :: (CL_Model_dmBinNames c ++ CL_Model_dmUnNames c)) ==>
                (!(d':num).
                   CL_Verify_denote (FST mp) env psi d' (CL_Expr_substConst0 c value' (CL_Expr_const n [])) =
                     SOME (CL_Verify_acvalWith (FST mp) c A n psi))) /\
             (!(n:CL_Name).
                MEM n (CL_Model_dmBinNames c) ==>
                (!(rho:num -> 'V).
                   CL_Model_DmBinV L (CL_Semantics_interp L rho0 (FST mp CL_natName psi))
                     (CL_Semantics_interp L rho0 (FST mp CL_natName psi))
                     (CL_Semantics_interp L rho (CL_Verify_acvalWith (FST mp) c A n psi)))) /\
             (!(n:CL_Name).
                MEM n (CL_Model_dmUnNames c) ==>
                (!(rho:num -> 'V).
                   CL_Model_DmUnV L (CL_Semantics_interp L rho0 (FST mp CL_natName psi))
                     (CL_Semantics_interp L rho0 (FST mp CL_natName psi))
                     (CL_Semantics_interp L rho (CL_Verify_acvalWith (FST mp) c A n psi)))) /\
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (CL_Verify_acvalWith (FST mp) c A CL_natZeroName psi))
                  (CL_Semantics_interp L rho0 (FST mp CL_natName psi))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  conj_tac >-
    (rpt strip_tac >>
     metis_tac [SIMP_RULE std_ss [CL_Model_dmLeaf_def] CL_Model_DmFrame_read,
                CL_Model_mem_dmHeadNames]) >>
  `!rho. CL_Semantics_interp L rho (FST mp CL_natName psi) =
         CL_Semantics_interp L rho0 (FST mp CL_natName psi)` by
    metis_tac [CL_Model_acval_interp_closed] >>
  fs [CL_Model_DmFrame_def, CL_Model_dmLeaf_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac []
QED
