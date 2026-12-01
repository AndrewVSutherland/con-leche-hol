Theory CL3_Model_Fold_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Basis_Quot CLT_Kernel_Basis_Quot
  CLT3_Kernel_CoreDefs CLT3_Kernel_Basis CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Level CLT3_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Basis CLT_Kernel_Name CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote_Pinned
  CLT3_Kernel_Basis_Names CLT_Verify_EnvPreds CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CL_Kernel_Name_1 CL3_Semantics_DeclRun_1 CL3_Semantics_Bridge_Sound_1 CL3_Semantics_Decl_1
  CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3 CL3_Model_Harvest_1 CL3_Model_Harvest_2
  CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Model_Harvest_7
  CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Model_BasisAtBlock_1 CL3_Model_BasisAtBlock_2
  CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5 CL3_Model_BasisAtBlock_6
  CL3_Model_BasisAtBlock_7 CL3_Model_BasisAtBlock_8 CL3_Model_BasisAtBlock_9 CL3_Model_BasisAtBlock_10
  CL3_Verify_BasisBlock_1 CL3_Verify_BasisBlock_2 CL3_Kernel_CoreDefs_1 CL3_Semantics_DeclWF_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRunFacts_1 CL3_Model_Inductives_BlockRunFacts_2
  CL3_Model_Inductives_RunEnv_1 CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Kernel_Install_1 CL3_Model_Env_EnvModel_1 CL3_Semantics_Inductives_DeclBlock_1
  CL3_Semantics_Inductives_DeclBlock_2 CL3_Model_Fold_1 CL3_Model_Fold_2 CL3_Model_Fold_3 CL3_Model_Fold_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem covered_leaf_mono[local]:
  (!a. P a ==> Q a) ==>
  CL_Model_CoveredRel L env mp env2 P ==>
  CL_Model_CoveredRel L env mp env2 Q
Proof
  simp [CL_Model_CoveredRel_def] >> metis_tac []
QED

Theorem quot_at_leaf_shape[local]:
  (!cv. CL_ConstantInfo_name (CL_quotAt CL_QuotKind_sound cv) = CL_quotSoundName) /\
  (!k cv. k <> CL_QuotKind_sound ==> ~CL_ConstantInfo_isStmtKind (CL_quotAt k cv))
Proof
  conj_tac >- simp [CL_quotAt_def, CL_Verify_atLps_name, CL_quotPin_def,
    CL_BasisKind_decls_def, CL_quotBasis_def, CL_QuotKind_slot_def,
    CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_quotSoundA_def,
    CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
    CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def] >>
  rpt gen_tac >> Cases_on `k` >> simp [CL_quotAt_def, CL_quotPin_def, CL_BasisKind_decls_def,
    CL_quotBasis_def, CL_QuotKind_slot_def, CL_List_getD_def, CL_Option_getD_def,
    oEL_def, CL_quotA_def, CL_quotMkA_def, CL_quotLiftA_def, CL_quotIndA_def,
    CL_ConstantInfo_atLps_def, CL_ConstantInfo_isStmtKind_def]
QED

Theorem quot_sound_pinned[local]:
  MEM CL_quotSoundName CL_reservedBasisNames /\
  !psi. CL_Verify_pinnedStructT CL_quotSoundName psi = SOME CL_Term_Term_prf
Proof
  simp [CL_reservedBasisNames_def, CL_Verify_pinnedStructT_def,
    CL_quotSoundName_def, CL_quotName_def, CL_quotMkName_def,
    CL_quotLiftName_def, CL_quotIndName_def, CL_natName_def,
    CL_natZeroName_def, CL_natSuccName_def, CL_emptyName_def, CL_falseName_def] >>
  EVAL_TAC >> simp []
QED

Theorem plainStep_natFacts[local]:
  CL_Model_PlainStep env env2 ==> CL_Model_NatFacts env ==> CL_Model_NatFacts env2
Proof
  rw [CL_Model_PlainStep_def] >> metis_tac [CL_Model_NatFacts_append]
QED

(* Lean: ConLeche.Model.declStep_agrees  Model_Fold.lean:352 *)
Theorem CL_Model_declStep_agrees:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_NatFacts env ==>
       CL_Semantics_DeclRun FF (CL_Semantics_DeclIndRunDispatchK FF env) env d env2 ==>
       CL_Model_CoveredRel L env mp env2 (CL_Model_DeclProofLeaf L (FST mp) env d) /\ CL_Model_NatFacts env2)
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_EnvWF env2` by metis_tac [CL_Semantics_declRun_envWF, CL_Model_EnvModel_def] >>
  Cases_on `d` >> fs [CL_Semantics_DeclRun_def, CL_Semantics_DeclKindRun_def]
  >~ [`CL_Declaration_defnDecl cv v h`]
  >- (rename1 `CL_Declaration_defnDecl cv v h` >> fs [CL_basisNamesOk_def] >>
      `CL_Model_PlainStep env env2` by
        (qpat_x_assum `CL_Semantics_DeclDefnRun _ _ _ _ _ _` mp_tac >>
         rw [CL_Semantics_DeclDefnRun_def] >> irule CL_Model_PlainStep_cons >>
         simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
      `CL_Model_CoverStepLeaf L env mp env2 cv.name (CL_Model_SemPropType L (FST mp) env cv.type)`
        by metis_tac [CL_Model_harvestDefn] >>
      conj_tac >- (irule covered_leaf_mono >>
        qexists_tac `\a. CL_Model_SemPropType L (FST mp) env cv.type ==> a cv.name = (\_. CL_Term_Term_prf)` >>
        conj_tac >- simp [CL_Model_DeclProofLeaf_def, CL_declConstants_def, CL_ConstantInfo_toConstantVal_def] >>
        metis_tac [CL_Model_CoverStepLeaf_covered]) >>
      metis_tac [plainStep_natFacts])
  >~ [`CL_Declaration_thmDecl cv v`]
  >- (rename1 `CL_Declaration_thmDecl cv v` >> fs [CL_basisNamesOk_def] >>
      `CL_Model_PlainStep env env2` by
        (qpat_x_assum `CL_Semantics_DeclThmRun _ _ _ _ _` mp_tac >>
         rw [CL_Semantics_DeclThmRun_def] >> irule CL_Model_PlainStep_cons >>
         simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
      `CL_Model_CoverStepLeaf L env mp env2 cv.name T` by metis_tac [CL_Model_harvestThm] >>
      conj_tac >- (irule covered_leaf_mono >>
        qexists_tac `\a. a cv.name = (\_. CL_Term_Term_prf)` >>
        conj_tac >- simp [CL_Model_DeclProofLeaf_def, CL_declConstants_def, CL_ConstantInfo_toConstantVal_def] >>
        drule CL_Model_CoverStepLeaf_covered >>
        disch_then (qspecl_then [`env`,`env2`,`mp`,`cv.name`,`T`] mp_tac) >> simp []) >>
      metis_tac [plainStep_natFacts])
  >~ [`CL_Declaration_opaqueDecl cv v`]
  >- (rename1 `CL_Declaration_opaqueDecl cv v` >> fs [CL_basisNamesOk_def] >>
      `CL_Model_PlainStep env env2` by
        (qpat_x_assum `CL_Semantics_DeclOpaqueRun _ _ _ _ _` mp_tac >>
         rw [CL_Semantics_DeclOpaqueRun_def] >> irule CL_Model_PlainStep_cons >>
         simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
      `CL_Model_CoverStepLeaf L env mp env2 cv.name (CL_Model_SemPropType L (FST mp) env cv.type)`
        by metis_tac [CL_Model_harvestOpaque] >>
      conj_tac >- (irule covered_leaf_mono >>
        qexists_tac `\a. CL_Model_SemPropType L (FST mp) env cv.type ==> a cv.name = (\_. CL_Term_Term_prf)` >>
        conj_tac >- simp [CL_Model_DeclProofLeaf_def, CL_declConstants_def, CL_ConstantInfo_toConstantVal_def] >>
        metis_tac [CL_Model_CoverStepLeaf_covered]) >>
      metis_tac [plainStep_natFacts])
  >~ [`CL_Declaration_axiomDecl cv`]
  >- (rename1 `CL_Declaration_axiomDecl cv` >>
      `CL_Model_AxiomStepPB L` by metis_tac [CL_Model_axiomStepPB_of] >>
      `CL_Model_CoverStepLeaf L env mp env2 cv.name
         (cv.name = CL_quotSoundName \/ cv.name <> CL_sorryAxName /\ CL_Model_SemPropType L (FST mp) env cv.type)`
        by metis_tac [CL_Model_AxiomStepPB_def] >>
      conj_tac >- (irule covered_leaf_mono >>
        qexists_tac `\a. (cv.name = CL_quotSoundName \/ cv.name <> CL_sorryAxName /\
          CL_Model_SemPropType L (FST mp) env cv.type) ==> a cv.name = (\_. CL_Term_Term_prf)` >>
        conj_tac >- (simp [CL_Model_DeclProofLeaf_def, CL_declConstants_def] >>
          Cases_on `cv.name = CL_quotSoundName` >> Cases_on `cv.name = CL_sorryAxName` >>
          gvs [GSYM CL_ConstantInfo_name_def, quot_at_leaf_shape, CL_ConstantInfo_toConstantVal_def] >>
          simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
        metis_tac [CL_Model_CoverStepLeaf_covered]) >>
      metis_tac [plainStep_natFacts, CL_Model_plainStep_axiom])
  >~ [`CL_Declaration_quotDecl k cv`]
  >- (rename1 `CL_Declaration_quotDecl k cv` >>
      `CL_Model_CoverStep L env mp env2` by metis_tac [CL_Model_declQuotPB_at] >>
      `CL_Model_CoveredRel L env mp env2 (\a. T) /\ CL_Model_NatFacts env2`
        by metis_tac [CL_Model_PlainStep_close, CL_Model_plainStep_quot] >>
      qpat_x_assum `CL_Model_CoveredRel L env mp env2 _`
        (mp_tac o REWRITE_RULE [CL_Model_CoveredRel_def]) >>
      disch_then (qx_choose_then `mp2` strip_assume_tac) >>
      simp [CL_Model_CoveredRel_def] >> qexists_tac `mp2` >>
      simp [CL_Model_DeclProofLeaf_def, CL_declConstants_def] >>
      Cases_on `k = CL_QuotKind_sound` >> simp [quot_at_leaf_shape] >>
      `CL_Env_findQ env2 CL_quotSoundName = SOME (CL_quotAt CL_QuotKind_sound cv)` by
        (fs [CL_Semantics_DeclQuotRun_def] >>
         simp [CL_Env_findQ_cons, quot_at_leaf_shape]) >>
      simp [GSYM CL_ConstantInfo_name_def, quot_at_leaf_shape, FUN_EQ_THM] >>
      metis_tac [CL_Model_EnvModel_acval_pinned_free, quot_sound_pinned])
  >~ [`CL_Declaration_indDecl block nP`]
  >- (rename1 `CL_Declaration_indDecl block nP` >>
      fs [CL_Semantics_DeclIndRunDispatchK_def] >>
      Cases_on `CL_readBlock nP block` >> fs [] >>
      rename1 `CL_readBlock nP block = CL_Except_ok p` >>
      `!a. CL_Model_DeclProofLeaf L (FST mp) env (CL_Declaration_indDecl block nP) a` by
        metis_tac [CL_Model_DeclProofLeaf_def, CL_Model_stmtKind_of_ind] >>
      Cases_on `CL_basisNameHit block` >> fs [CL_basisNamesOk_def]
      >- (rename1 `CL_readBlock nP block = CL_Except_ok p` >>
          `!c. MEM c block ==> ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames`
            by fs [EVERY_MEM] >>
          drule CL_Model_declBlock >>
          disch_then (qspecl_then [`FF`,`env`,`env2`,`block`,`nP`,`p`,`mp`] mp_tac) >>
          simp [CL_Model_CoveredRel_def] >> metis_tac []) >>
      rename1 `CL_basisNameHit block = SOME kind` >>
      `kind <> CL_BasisKind_quotK` by
        (fs [CL_basisNameHit_def, FIND_thm, AllCaseEqs ()]) >>
      `CL_Semantics_BasisInstallRun env (CL_BasisKind_storedAt kind block) env2`
        by metis_tac [CL_Model_basisInstallRun_of_block] >>
      `CL_Model_CoverStep L env mp env2` by metis_tac [CL_Model_declBasisPB_at] >>
      conj_tac >- (irule covered_leaf_mono >> qexists_tac `\a. T` >>
        simp [] >> metis_tac [CL_Model_CoverTo_covered]) >>
      metis_tac [CL_Model_natFacts_basis])
QED
