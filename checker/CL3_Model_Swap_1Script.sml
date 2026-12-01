Theory CL3_Model_Swap_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_SetTheory_Core CLT_Verify_Denote_Pinned CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Basis_Names CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Verify_Level CL3_Verify_Extend_Recs_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_EnvExt_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem swap_levelParamsAt_cong[local]:
  !env1 env2 n.
    OPTION_MAP (\ci. (CL_ConstantInfo_toConstantVal ci).levelParams)
      (CL_Env_findQ env1 n) =
    OPTION_MAP (\ci. (CL_ConstantInfo_toConstantVal ci).levelParams)
      (CL_Env_findQ env2 n) ==>
    CL_Verify_levelParamsAt env1 n = CL_Verify_levelParamsAt env2 n
Proof
  rpt gen_tac >> simp [CL_Verify_levelParamsAt_def] >>
  Cases_on `CL_Env_findQ env1 n` >> Cases_on `CL_Env_findQ env2 n` >> simp []
QED

(* Lean: ConLeche.Model.denote_env_ext  Model_Swap.lean:60 *)
Theorem CL_Model_denote_env_ext:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env1:CL_Env) (env2:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name).
       OPTION_MAP (\(ci:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal ci).levelParams)
         (CL_Env_findQ env1 n) =
         OPTION_MAP (\(ci:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal ci).levelParams)
           (CL_Env_findQ env2 n)) ==>
    (CL_natLitSupported env1 <=> CL_natLitSupported env2) ==>
    (CL_strLitSupported env1 <=> CL_strLitSupported env2) ==>
    (!(sn:CL_Name) (i:num). CL_Env_findProjQ env1 sn i = CL_Env_findProjQ env2 sn i) ==>
    (!(d:num) (e:CL_Expr). CL_Verify_denote acval env1 phi d e = CL_Verify_denote acval env2 phi d e)
Proof
  qsuff_tac `!acval env1 phi d e env2.
    (!n. OPTION_MAP (\ci. (CL_ConstantInfo_toConstantVal ci).levelParams)
                  (CL_Env_findQ env1 n) =
         OPTION_MAP (\ci. (CL_ConstantInfo_toConstantVal ci).levelParams)
                  (CL_Env_findQ env2 n)) /\
    (CL_natLitSupported env1 <=> CL_natLitSupported env2) /\
    (CL_strLitSupported env1 <=> CL_strLitSupported env2) /\
    (!sn i. CL_Env_findProjQ env1 sn i = CL_Env_findProjQ env2 sn i) ==>
    CL_Verify_denote acval env2 phi d e = CL_Verify_denote acval env1 phi d e`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
  simp [CL_Verify_denote_def]
  >~ [`CL_Env_findQ env1 n`] >-
    (qpat_x_assum `!n. OPTION_MAP _ _ = _` (qspec_then `n` assume_tac) >>
     Cases_on `CL_Env_findQ env1 n` >> Cases_on `CL_Env_findQ env2 n` >> fs [])
  >~ [`CL_Verify_charListT _ _ _ _ _ _`] >-
    (`CL_Verify_levelParamsAt env1 CL_listNilName =
      CL_Verify_levelParamsAt env2 CL_listNilName` by
       (irule swap_levelParamsAt_cong >> simp []) >>
     `CL_Verify_levelParamsAt env1 CL_listConsName =
      CL_Verify_levelParamsAt env2 CL_listConsName` by
       (irule swap_levelParamsAt_cong >> simp []) >>
     simp []) >>
  rpt (CASE_TAC >> fs [])
QED
