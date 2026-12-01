Theory CL3_Model_IsModelBridge_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Basis CLT_Kernel_Name
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Verify_Denote_Pinned CLT3_IsModel CL_SetModel_Ops_3
  CLT_Kernel_Level CLT_SetModel_Ops CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty
  CLT_Kernel_Basis_Names CLT_SetTheory_Derive_Pt CLT_Verify_Level CL3_Model_OfEnvModelM_1 CL3_Model_Denotes_1
  CL3_Model_Denotes_2 CL3_Denotes_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2
  CL3_Model_IsModelBridge_3 CLT_Kernel_Basis_Eq CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.eval_eq  Model_IsModelBridge.lean:273 *)
Theorem CL_eval_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(phi:CL_Name -> num) (rho:num -> 'V) (u:CL_Level) (TT:'V) (L1:'V) (R:'V).
          L.Mem TT (CL_SetTheory_univ L (CL_Level_eval phi u)) ==>
          L.Mem L1 TT ==>
          L.Mem R TT ==>
          CL_SetTheory_app L
            (CL_SetTheory_app L
               (CL_SetTheory_app L
                  (CL_Expr_eval L (CL_posModel L (CL_Model_cvalOf L (FST m)) env) phi rho
                     (CL_Expr_const CL_eqName [u]))
                  TT)
               L1)
            R =
            CL_SetTheory_eqv L L1 R))
Proof
  rpt strip_tac >> simp [CL_Expr_eval_def] >>
  Cases_on `CL_Env_findQ env CL_eqName`
  >- simp [CL_posModel_def, CL_List_headD_def, CL_eqRel_def, CL_SetModel_app_lamV] >>
  rename1 `CL_Env_findQ env CL_eqName = SOME ci` >>
  `CL_Verify_BasisPinnedTT env (FST m)` by fs [CL_Model_EnvModel_def] >>
  `MEM CL_eqName CL_reservedBasisNames` by simp [CL_reservedBasisNames_def] >>
  `CL_Verify_PinCopy ci (CL_pinnedInfo CL_eqName)`
    by metis_tac [CL_Verify_BasisPinnedTT_def] >>
  `LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 1`
    by fs [CL_Verify_PinCopy_def, CL_pinnedInfo_def, CL_eqI_def, CL_eqA_def,
           CL_ConstantInfo_toConstantVal_def] >>
  `?E. CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho
                    (CL_Expr_const CL_eqName [u]) E`
    by (qexists_tac `CL_Model_cvalOf L (FST m) CL_eqName
             (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams [u])` >>
        irule CL_Denotes_const >> simp []) >>
  `CL_CvalLocal (CL_Model_cvalOf L (FST m)) env`
    by metis_tac [CL_cvalLocal_ofEnvModelM] >>
  `CL_AgreesOn L (CL_posModel L (CL_Model_cvalOf L (FST m)) env)
                (CL_Model_cvalOf L (FST m)) env`
    by metis_tac [CL_agreesOn_posModel] >>
  `CL_Expr_eval L (CL_posModel L (CL_Model_cvalOf L (FST m)) env) phi rho
                (CL_Expr_const CL_eqName [u]) = E`
    by metis_tac [CL_eval_of_Denotes] >>
  fs [CL_Expr_eval_def] >>
  metis_tac [CL_Model_eq_equality_of]
QED
