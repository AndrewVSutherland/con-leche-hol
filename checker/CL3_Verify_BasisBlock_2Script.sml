Theory CL3_Verify_BasisBlock_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Kernel_Basis_Names CLT3_Kernel_Basis
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Error CLT_Kernel_Basis CLT_Kernel_Level CLT_Kernel_Expr
  CLT3_Kernel_Name CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Basis_Nat CLT3_Kernel_ExprOps
  CLT_Verify_EnvPreds CLT3_Kernel_Install CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_ExprOps
  CLT_Kernel_Basis_Builder CLT3_Kernel_Env CL_Kernel_Name_1 CLT3_Kernel_Basis_Nat CLT3_Kernel_Canon
  CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_FieldTele CL3_Verify_EnvPreds_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Install_1 CL3_Verify_BasisBlock_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stripPis_three:
  CL_Expr_stripPis 3 (CL_Expr_forallE a (CL_Expr_forallE b (CL_Expr_forallE c d))) =
    SOME ([a; b; c], d)
Proof
  REWRITE_TAC [numLib.num_CONV ``3``, numLib.num_CONV ``2``,
               numLib.num_CONV ``1``, CL_Expr_stripPis_def] >> simp []
QED

(* Lean: ConLeche.natBlock_install  Verify_BasisBlock.lean:259 *)
Theorem CL_natBlock_install:
  !(nP:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_listBeqBy CL_pinCopyOk block CL_natBasis ==>
    CL_readBlock nP block = CL_Except_ok p ==>
    CL_blockConstants p = CL_BasisKind_storedAt CL_BasisKind_natK block /\
    CL_blockTables p p.members = SOME []
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  drule_then mp_tac CL_listBeqBy_pinCopyOk_dropCaps >>
  impl_tac
  >- (simp [CL_natBasis_def] >> rpt strip_tac >>
      gvs [CL_natA_def, CL_natZeroA_def, CL_natSuccA_def,
           CL_natRecA_def, CL_ConstantInfo_dropCaps_def]) >>
  disch_tac >>
  `CL_readBlock nP (MAP2 (\pin c. CL_ConstantInfo_atLps pin
       (CL_ConstantInfo_toConstantVal c).levelParams) CL_natBasis block) = CL_Except_ok p`
    by metis_tac [CL_readBlock_dropCaps] >>
  pop_assum mp_tac >>
  qpat_x_assum `CL_readBlock nP block = _` kall_tac >>
  qpat_x_assum `MAP _ block = _` kall_tac >>
  Cases_on `block` >> fs [CL_natBasis_def, CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b1 CL_natA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk tail (_ :: _)` >>
  Cases_on `tail` >> fs [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b2 CL_natZeroA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk tail (_ :: _)` >>
  Cases_on `tail` >> fs [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b3 CL_natSuccA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk tail (_ :: _)` >>
  Cases_on `tail` >> fs [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b4 CL_natRecA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk tail []` >>
  Cases_on `tail` >> fs [CL_listBeqBy_def] >>
  qpat_x_assum `CL_pinCopyOk b1 _` (mp_tac o REWRITE_RULE [CL_pinCopyOk_def]) >>
  qpat_x_assum `CL_pinCopyOk b2 _` (mp_tac o REWRITE_RULE [CL_pinCopyOk_def]) >>
  qpat_x_assum `CL_pinCopyOk b3 _` (mp_tac o REWRITE_RULE [CL_pinCopyOk_def]) >>
  qpat_x_assum `CL_pinCopyOk b4 _` (mp_tac o REWRITE_RULE [CL_pinCopyOk_def]) >>
  simp [CL_natA_def, CL_natZeroA_def, CL_natSuccA_def, CL_natRecA_def,
        CL_ConstantInfo_toConstantVal_def] >>
  rpt strip_tac >>
  qpat_x_assum `LENGTH _ = 1` mp_tac >>
  Cases_on `(CL_ConstantInfo_toConstantVal b4).levelParams` >> simp [] >>
  simp [CL_BasisKind_storedAt_def, CL_BasisKind_installed_def] >>
  strip_tac >> gvs [] >>
  fs [CL_readBlock_def, CL_blockSplit_def, CL_blockSplitCtors_def,
      CL_blockSplitRecs_def, CL_blockMemberCounts_def, CL_blockCounts_def,
      CL_blockGroups_def, CL_recTargetOf_def, CL_Except_map_def, FIND_thm,
      CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def, CL_ConstantInfo_toConstantVal_def,
      CL_natA_def, CL_natZeroA_def, CL_natSuccA_def, CL_natRecA_def,
      CL_BasisDSL_type1_def, CL_BasisDSL_pi_def, CL_BasisDSL_piI_def,
      CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def, CL_BasisDSL_bv_def, CL_BasisDSL_u_def,
      CL_BasisDSL_ap2_def, CL_BasisDSL_ap4_def, CL_BasisDSL_rule_def, CL_BasisDSL_lm_def,
      CL_natT_def, CL_natRecMotive_def, CL_natRecSucc_def,
      CL_Level_subst_def, CL_Level_subst_go_def, CL_Expr_piBinders_def,
      CL_Expr_instantiateLevelParams_def, CL_Expr_stripPis_def, stripPis_three, CL_Expr_getAppFn_def,
      CL_Option_getD_def, CL_List_headD_def, CL_List_findIdxQ_def, CL_List_findIdxQ_go_def] >>
  Cases_on `nP` >> gvs [] >>
  simp [CL_blockConstants_def, CL_blockFormers_def, CL_blockCtors_def,
        CL_BlockShape_ctorGroups_def, CL_blockRecs_def, CL_blockCapsAt_def,
        CL_blockIsRec_def, CL_recFire_def, CL_formerZ_def, CL_formerResSort_def,
        CL_Expr_piResult_def, CL_Level_zeronessOf_def, CL_PropWhen_isNever_def,
        CL_BlockShape_memberNames_def, CL_BlockShape_k_def, CL_List_zipIdx_def,
        CL_List_getD_def, oEL_def, CL_Option_getD_def, CL_natI_def, CL_natA_def,
        CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_type1_def, CL_Expr_instantiateLevelParams_def, CL_Level_subst_def,
        CL_Expr_piDomsMentionAny_def, CL_Expr_mentionsAnyConst_def,
        CL_RecRuleFire_atLps_def, CL_natZeroA_def, CL_natSuccA_def, CL_natRecA_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_piI_def, CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def,
        CL_BasisDSL_bv_def, CL_BasisDSL_u_def, CL_BasisDSL_ap2_def, CL_BasisDSL_ap4_def,
        CL_BasisDSL_rule_def, CL_BasisDSL_lm_def, CL_natT_def, CL_natRecMotive_def,
        CL_natRecSucc_def, CL_Level_subst_go_def, CL_blockTables_def,
        CL_MemberShape_structCtorQ_def]
QED

(* Lean: ConLeche.blockInstall_pinned  Verify_BasisBlock.lean:306 *)
Theorem CL_blockInstall_pinned:
  !(nP:num) (block:CL_ConstantInfo list) (kind:CL_BasisKind) (p:CL_BlockShape).
    CL_basisNameHit block = SOME kind ==>
    CL_pinListOk block (CL_BasisKind_decls kind) ==>
    CL_readBlock nP block = CL_Except_ok p ==>
    CL_blockConstants p = CL_BasisKind_storedAt kind block /\ CL_blockTables p p.members = SOME []
Proof
  rpt gen_tac >> simp [CL_pinListOk_def] >> rpt disch_tac >>
  Cases_on `kind` >> fs [CL_BasisKind_decls_def] >>
  TRY (metis_tac [CL_eqBlock_install, CL_natBlock_install,
                  CL_emptyBlock_install, CL_falseBlock_install]) >>
  qpat_x_assum `CL_basisNameHit _ = SOME CL_BasisKind_quotK` mp_tac >>
  simp [CL_basisNameHit_def, FIND_thm] >> rpt (COND_CASES_TAC >> fs [])
QED
