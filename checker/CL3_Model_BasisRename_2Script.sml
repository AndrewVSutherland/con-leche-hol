Theory CL3_Model_BasisRename_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_Pinned CLT_Verify_EnvPreds CLT_Verify_Level CLT_Verify_EnvWF CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_CoreDefs_1 CL3_Model_DivMod_1
  CL3_Model_DivMod_2 CL3_Verify_EnvGuards_1 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_BasisRename_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_basisRename_find_some[local]:
  CL_Verify_CopyEnv env env' /\ CL_Env_findQ env n = SOME c ==>
  ?c'. CL_Env_findQ env' n = SOME c' /\ CL_Verify_LpsCopy c c'
Proof
  rw [CL_Verify_CopyEnv_def] >> qpat_x_assum `!n. _ \/ _` (qspec_then `n` mp_tac) >> simp []
QED

Theorem CL_basisRename_find_none[local]:
  CL_Verify_CopyEnv env env' /\ CL_Env_findQ env n = NONE ==>
  CL_Env_findQ env' n = NONE
Proof
  rw [CL_Verify_CopyEnv_def] >> qpat_x_assum `!n. _ \/ _` (qspec_then `n` mp_tac) >> simp []
QED

Theorem CL_basisRename_lps_length[local]:
  CL_Verify_LpsCopy c c' ==>
  LENGTH (CL_ConstantInfo_toConstantVal c').levelParams =
  LENGTH (CL_ConstantInfo_toConstantVal c).levelParams
Proof
  rw [CL_Verify_LpsCopy_def] >> metis_tac []
QED

Theorem CL_basisRename_literal[local]:
  !env env' acval n phi us.
  CL_Verify_CopyEnv env env' /\
  (!n ci. CL_Env_findQ env n = SOME ci ==>
    !p1 p2. (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> p1 p = p2 p) ==>
    acval n p1 = acval n p2) /\
  (?ci. CL_Env_findQ env n = SOME ci /\
        LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = LENGTH us) ==>
  CL_Model_renAcval acval env env' n
    (CL_Level_substFn phi (CL_Verify_levelParamsAt env' n) us) =
  acval n (CL_Level_substFn phi (CL_Verify_levelParamsAt env n) us)
Proof
  rpt gen_tac >> strip_tac >> drule_all CL_basisRename_find_some >> strip_tac >>
  simp [CL_Verify_levelParamsAt_def] >>
  irule CL_Model_renAcval_inst >> metis_tac []
QED

Theorem CL_basisRename_subst_nil[local]:
  CL_Level_substFn phi ks [] = phi
Proof
  Cases_on `ks` >> simp [FUN_EQ_THM, CL_Level_substFn_def]
QED

Theorem CL_basisRename_literal_nil[local]:
  CL_Verify_CopyEnv env env' /\
  (!n ci. CL_Env_findQ env n = SOME ci ==>
    !p1 p2. (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> p1 p = p2 p) ==>
    acval n p1 = acval n p2) /\
  (?ci. CL_Env_findQ env n = SOME ci /\
        LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 0) ==>
  CL_Model_renAcval acval env env' n (CL_Level_substFn phi [] []) =
  acval n (CL_Level_substFn phi [] [])
Proof
  strip_tac >>
  qspecl_then [`env`,`env'`,`acval`,`n`,`phi`,`[]`] mp_tac CL_basisRename_literal >>
  impl_tac >- (asm_rewrite_tac [listTheory.LENGTH] >> metis_tac []) >>
  simp [CL_basisRename_subst_nil]
QED

Theorem CL_basisRename_denote_ind[local]:
  !acval env phi d e. !env'.
    CL_Verify_CopyEnv env env' /\
    (!n ci. CL_Env_findQ env n = SOME ci ==>
      !p1 p2. (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> p1 p = p2 p) ==>
      acval n p1 = acval n p2) ==>
    CL_Verify_denote (CL_Model_renAcval acval env env') env' phi d e =
    CL_Verify_denote acval env phi d e
Proof
  ho_match_mp_tac CL_Verify_denote_ind >>
  rpt conj_tac >> rpt strip_tac >>
  simp [Once CL_Verify_denote_def] >> simp [Once CL_Verify_denote_def]
  >- (Cases_on `CL_Env_findQ env n`
      >- (drule_all CL_basisRename_find_none >> simp []) >- (
      drule_all CL_basisRename_find_some >> strip_tac >>
      drule CL_basisRename_lps_length >> simp [] >> strip_tac >>
      simp [] >> IF_CASES_TAC >> simp [] >>
      once_rewrite_tac [EQ_SYM_EQ] >> irule CL_Model_renAcval_inst >> metis_tac []))
  >- (BasicProvers.TOP_CASE_TAC >> gvs [])
  >- (BasicProvers.TOP_CASE_TAC >> gvs [])
  >- (BasicProvers.TOP_CASE_TAC >> gvs [])
  >- (BasicProvers.TOP_CASE_TAC >> gvs [] >> BasicProvers.TOP_CASE_TAC >> gvs [])
  >- (fs [CL_Verify_CopyEnv_def])
  >- (drule_then strip_assume_tac (iffLR CL_Verify_CopyEnv_def) >>
      Cases_on `CL_natLitSupported env` >> fs [] >>
      `CL_Model_renAcval acval env env' CL_natZeroName (CL_Level_substFn phi [] []) =
       acval CL_natZeroName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_natZeroOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_natSuccName (CL_Level_substFn phi [] []) =
       acval CL_natSuccName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_natSuccOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      simp [])
  >- (drule_then strip_assume_tac (iffLR CL_Verify_CopyEnv_def) >>
      Cases_on `CL_strLitSupported env` >> fs [] >>
      `CL_Model_renAcval acval env env' CL_natZeroName (CL_Level_substFn phi [] []) =
       acval CL_natZeroName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_natZeroOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_natSuccName (CL_Level_substFn phi [] []) =
       acval CL_natSuccName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_natSuccOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_stringOfListName (CL_Level_substFn phi [] []) =
       acval CL_stringOfListName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_stringOfListTyOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_charName (CL_Level_substFn phi [] []) =
       acval CL_charName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_charTyOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_charOfNatName (CL_Level_substFn phi [] []) =
       acval CL_charOfNatName (CL_Level_substFn phi [] [])` by
        (irule CL_basisRename_literal_nil >> asm_rewrite_tac [] >>
         irule CL_Verify_charOfNatTyOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_listNilName (CL_Level_substFn phi (CL_Verify_levelParamsAt env' CL_listNilName) [CL_Level_zero]) =
       acval CL_listNilName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero])` by
        (irule CL_basisRename_literal >> simp [] >>
         irule CL_Verify_listNilTyOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      `CL_Model_renAcval acval env env' CL_listConsName (CL_Level_substFn phi (CL_Verify_levelParamsAt env' CL_listConsName) [CL_Level_zero]) =
       acval CL_listConsName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero])` by
        (irule CL_basisRename_literal >> simp [] >>
         irule CL_Verify_listConsTyOk_len >> fs [CL_strLitSupported_def, CL_natLitSupported_def]) >>
      simp [])
QED

(* Lean: ConLeche.Model.denote_ren  Model_BasisRename.lean:84 *)
Theorem CL_Model_denote_ren:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_CopyEnv env env' ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
             acval n psi1 = acval n psi2)) ==>
       (!(phi:CL_Name -> num) (d:num) (e:CL_Expr).
          CL_Verify_denote (CL_Model_renAcval acval env env') env' phi d e =
            CL_Verify_denote acval env phi d e))
Proof
  rpt strip_tac >> irule CL_basisRename_denote_ind >> simp []
QED
