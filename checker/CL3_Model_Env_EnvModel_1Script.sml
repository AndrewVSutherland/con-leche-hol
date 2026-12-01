Theory CL3_Model_Env_EnvModel_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote_Pinned CLT_Verify_EnvPreds
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr CLT_Verify_Level
  CLT_Verify_EnvWF CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1
  CL3_Verify_Level_1 CL3_Verify_EnvPreds_1 CL3_Verify_Denote_Pinned_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.EnvModel.acval_pinned_free  Model_Env_EnvModel.lean:64 *)
Theorem CL_Model_EnvModel_acval_pinned_free:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          MEM n CL_reservedBasisNames ==>
          (!(psi:CL_Name -> num) (t:CL_Term_Term).
             (!(psi':CL_Name -> num). CL_Verify_pinnedStructT n psi' = SOME t) ==> m n psi = t)))
Proof
  rpt strip_tac >> fs [CL_Model_EnvModel_def] >>
  qpat_x_assum `CL_Verify_BasisPinnedTT _ _`
    (mp_tac o Q.SPECL [`n`, `ci`] o REWRITE_RULE [CL_Verify_BasisPinnedTT_def]) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.EnvModel.acval_pinned  Model_Env_EnvModel.lean:74 *)
Theorem CL_Model_EnvModel_acval_pinned:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          MEM n CL_reservedBasisNames ==>
          (!(psi:CL_Name -> num) (t:CL_Term_Term).
             CL_Verify_pinnedStructT n psi = SOME t ==>
             (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams =
               (CL_ConstantInfo_toConstantVal ci).levelParams ==>
             m n psi = t)))
Proof
  rpt strip_tac >> fs [CL_Model_EnvModel_def] >>
  qpat_x_assum `CL_Verify_BasisPinnedTT _ _`
    (mp_tac o Q.SPECL [`n`, `ci`] o REWRITE_RULE [CL_Verify_BasisPinnedTT_def]) >>
  simp [CL_Verify_pinVal_def, CL_Level_substFn_param_self] >> metis_tac []
QED

(* Lean: ConLeche.Model.EnvModel.empty  Model_Env_EnvModel.lean:93 *)
Definition CL_Model_EnvModel_empty_def:
  (CL_Model_EnvModel_empty : 'V CL_SetTheory_ops -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (L:'V CL_SetTheory_ops) =
    \(x:CL_Name) (x1:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_empty [0]
End
