Theory CL3_Verify_BasisBlock_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_FieldTele
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Error CLT_Kernel_Level CLT3_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Level CLT3_Kernel_Basis
  CLT3_Kernel_Canon CLT_Kernel_PropWhen CLT_Kernel_Basis_Empty CLT_Kernel_CoreDefs CLT3_Kernel_ExprOps
  CLT3_Kernel_Install CLT3_Kernel_Basis_Empty CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Basis_Builder
  CLT_Verify_EnvPreds CL_Kernel_Name_1 CLT_Kernel_Basis_Names CLT_Kernel_Basis_False CLT3_Kernel_Basis_False
  CLT_Kernel_Basis_Eq CLT3_Kernel_Basis_Eq CL3_Verify_EnvPreds_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.BasisKind.storedAt  Verify_BasisBlock.lean:24 *)
Definition CL_BasisKind_storedAt_def:
  (CL_BasisKind_storedAt : CL_BasisKind -> CL_ConstantInfo list -> CL_ConstantInfo list) (kind:CL_BasisKind)
    (block:CL_ConstantInfo list) =
    MAP2
      (\(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
         CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal c).levelParams)
      (CL_BasisKind_installed kind)
      block
End

(* Lean: ConLeche.ConstantInfo.dropCaps  Verify_BasisBlock.lean:32 *)
Definition CL_ConstantInfo_dropCaps_def:
  (CL_ConstantInfo_dropCaps : CL_ConstantInfo -> CL_ConstantInfo) (CL_ConstantInfo_indInfo cv _) =
    CL_ConstantInfo_indInfo cv
      (<| eta := F ; all := [] ; nparams := 0 ; nIdx := 0 ; ctors := [] ; neverZero := F |> : CL_IndCaps) /\
  (CL_ConstantInfo_dropCaps : CL_ConstantInfo -> CL_ConstantInfo) (c:CL_ConstantInfo) = c
End

(* Lean: ConLeche.blockSplitRecs_dropCaps  Verify_BasisBlock.lean:37 *)
Theorem CL_blockSplitRecs_dropCaps:
  !(block:CL_ConstantInfo list).
    CL_blockSplitRecs (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_dropCaps x) block) =
      CL_blockSplitRecs block
Proof
Induct >> simp [CL_blockSplitRecs_def] >>
  Cases >> simp [CL_blockSplitRecs_def, CL_ConstantInfo_dropCaps_def]
QED

(* Lean: ConLeche.blockSplitCtors_dropCaps  Verify_BasisBlock.lean:47 *)
Theorem CL_blockSplitCtors_dropCaps:
  !(block:CL_ConstantInfo list).
    CL_blockSplitCtors (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_dropCaps x) block) =
      CL_blockSplitCtors block
Proof
Induct >> simp [CL_blockSplitCtors_def] >>
  Cases >> simp [CL_blockSplitCtors_def, CL_blockSplitRecs_def,
                 CL_ConstantInfo_dropCaps_def, CL_blockSplitRecs_dropCaps]
QED

(* Lean: ConLeche.blockSplit_dropCaps  Verify_BasisBlock.lean:60 *)
Theorem CL_blockSplit_dropCaps:
  !(block:CL_ConstantInfo list).
    CL_blockSplit (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_dropCaps x) block) = CL_blockSplit block
Proof
Induct >> simp [CL_blockSplit_def] >>
  Cases >> simp [CL_blockSplit_def, CL_blockSplitCtors_def, CL_blockSplitRecs_def,
                 CL_ConstantInfo_dropCaps_def, CL_blockSplitCtors_dropCaps,
                 CL_blockSplitRecs_dropCaps]
QED

(* Lean: ConLeche.readBlock_dropCaps  Verify_BasisBlock.lean:77 *)
Theorem CL_readBlock_dropCaps:
  !(nP:num) (block:CL_ConstantInfo list).
    CL_readBlock nP (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_dropCaps x) block) = CL_readBlock nP block
Proof
rpt gen_tac >>
  `OPTION_MAP (\x. CL_ConstantInfo_name x) (CL_List_headQ (MAP (\x. CL_ConstantInfo_dropCaps x) block)) =
   OPTION_MAP (\x. CL_ConstantInfo_name x) (CL_List_headQ block)` by
    (Cases_on `block` >> simp [CL_List_headQ_def] >>
     Cases_on `h` >> simp [CL_ConstantInfo_dropCaps_def, CL_ConstantInfo_name_def,
                            CL_ConstantInfo_toConstantVal_def]) >>
  ASM_REWRITE_TAC [CL_readBlock_def, CL_blockSplit_dropCaps, LET_THM]
QED

Theorem pin_cv_beqP_sound_local:
  !a b. CL_ConstantVal_beqP a b ==> a = b
Proof
  simp [CL_ConstantVal_beqP_def, CL_ConstantVal_component_equality]
QED

Theorem pin_fire_beqP_sound_local:
  !a b. CL_RecRuleFire_beqP a b ==> a = b
Proof
  Cases_on `a` >> Cases_on `b` >> simp [CL_RecRuleFire_beqP_def]
QED

Theorem pin_rules_beqP_sound_local:
  !xs ys. CL_listBeqBy CL_RecRule_beqP xs ys ==> xs = ys
Proof
  `!a b. CL_RecRule_beqP a b ==> a = b` by
    (simp [CL_RecRule_beqP_def, CL_RecRule_component_equality] >>
     metis_tac [pin_fire_beqP_sound_local]) >>
  Induct >> Cases_on `ys` >> simp [CL_listBeqBy_def] >> metis_tac []
QED

Theorem pin_ci_beqP_sound_local:
  !a b. CL_ConstantInfo_beqP a b ==> a = b
Proof
  rpt gen_tac >> Cases_on `a` >> Cases_on `b` >>
  simp [CL_ConstantInfo_beqP_def] >>
  metis_tac [pin_cv_beqP_sound_local, pin_rules_beqP_sound_local]
QED

(* Lean: ConLeche.pinCopyOk_dropCaps  Verify_BasisBlock.lean:87 *)
Theorem CL_pinCopyOk_dropCaps:
  !(c:CL_ConstantInfo) (pin:CL_ConstantInfo).
    CL_pinCopyOk c pin ==>
    CL_ConstantInfo_dropCaps pin = pin ==>
    CL_ConstantInfo_dropCaps c = CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal c).levelParams
Proof
Cases_on `c` >> Cases_on `pin` >>
  simp [CL_pinCopyOk_def, CL_ConstantInfo_atLps_def,
        CL_ConstantInfo_dropCaps_def, CL_pinAgrees_def] >>
  rpt strip_tac >>
  TRY (drule pin_ci_beqP_sound_local >> simp []) >>
  TRY (drule pin_cv_beqP_sound_local >> simp []) >>
  gvs [CL_ConstantInfo_beqP_def, CL_ConstantInfo_dropCaps_def]
QED

(* Lean: ConLeche.listBeqBy_pinCopyOk_dropCaps  Verify_BasisBlock.lean:113 *)
Theorem CL_listBeqBy_pinCopyOk_dropCaps:
  !(block:CL_ConstantInfo list) (pins:CL_ConstantInfo list).
    CL_listBeqBy CL_pinCopyOk block pins ==>
    (!(pin:CL_ConstantInfo). MEM pin pins ==> CL_ConstantInfo_dropCaps pin = pin) ==>
    MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_dropCaps x) block =
      MAP2
        (\(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
           CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal c).levelParams)
        pins
        block
Proof
Induct >> Cases_on `pins` >> simp [CL_listBeqBy_def, MAP2] >>
  rpt strip_tac >> metis_tac [CL_pinCopyOk_dropCaps]
QED

Theorem listBeqBy_length_local:
  !f (l:'a list) (r:'a list). CL_listBeqBy f l r ==> LENGTH l = LENGTH r
Proof
  gen_tac >> Induct >> Cases_on `r` >> simp [CL_listBeqBy_def]
QED

val copyDefs =
  [CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
   CL_ConstantInfo_toConstantVal_def, CL_Expr_instantiateLevelParams_def,
   CL_Level_subst_def, CL_Level_subst_go_def,
   CL_BasisDSL_prop_def, CL_BasisDSL_type1_def, CL_BasisDSL_pi_def,
   CL_BasisDSL_piI_def, CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def,
   CL_BasisDSL_bv_def, CL_BasisDSL_u_def, CL_BasisDSL_u1_def,
   CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def, CL_BasisDSL_lm_def,
   CL_BasisDSL_lmI_def, CL_BasisDSL_rule_def, CL_RecRuleFire_atLps_def];

Theorem stripPis_positive_local:
  !n ty body. 0 < n ==>
    CL_Expr_stripPis n (CL_Expr_forallE ty body) =
    OPTION_MAP (\(bs,e). (ty :: bs,e)) (CL_Expr_stripPis (n - 1) body)
Proof
  Cases_on `n` >> simp [CL_Expr_stripPis_def, pairTheory.LAMBDA_PROD]
QED

val readDefs =
  [CL_readBlock_def, CL_blockSplit_def, CL_blockSplitCtors_def, CL_blockSplitRecs_def,
   CL_ConstantInfo_name_def, CL_List_headQ_def, CL_Option_getD_def,
   CL_blockMemberCounts_def, CL_blockCounts_def, CL_Except_map_def,
   CL_Expr_piBinders_def, CL_recTargetOf_def, CL_Expr_stripPis_def,
   stripPis_positive_local, CL_Expr_getAppFn_def, CL_List_findIdxQ_def, CL_List_findIdxQ_go_def,
   CL_blockGroups_def, CL_List_headD_def, FIND_thm];

val installDefs =
  [CL_blockConstants_def, CL_blockFormers_def, CL_blockCtors_def,
   CL_BlockShape_ctorGroups_def, CL_blockRecs_def, CL_blockCapsAt_def,
   CL_blockIsRec_def, CL_recFire_def, CL_formerZ_def, CL_formerResSort_def,
   CL_Expr_piResult_def, CL_Level_zeronessOf_def, CL_PropWhen_isNever_def,
   CL_BlockShape_memberNames_def, CL_BlockShape_k_def,
   CL_List_zipIdx_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
   CL_blockTables_def, CL_MemberShape_structCtorQ_def,
   CL_Expr_piDomsMentionAny_def, CL_Expr_mentionsAnyConst_def];

fun prep_basis basis pins =
  rpt gen_tac >> disch_tac >>
  drule CL_listBeqBy_pinCopyOk_dropCaps >>
  impl_tac >- (rw [basis, MEM] >> gvs (CL_ConstantInfo_dropCaps_def :: pins)) >>
  disch_tac >>
  disch_then (mp_tac o ONCE_REWRITE_RULE [GSYM CL_readBlock_dropCaps]) >>
  asm_rewrite_tac [] >> strip_tac >>
  drule listBeqBy_length_local >> simp [basis, LENGTH_EQ_NUM_compute] >>
  strip_tac >> gvs [basis, CL_listBeqBy_def, CL_pinCopyOk_def, MAP2,
                    CL_BasisKind_storedAt_def, CL_BasisKind_installed_def];

(* Lean: ConLeche.emptyBlock_install  Verify_BasisBlock.lean:130 *)
Theorem CL_emptyBlock_install:
  !(nP:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_listBeqBy CL_pinCopyOk block CL_emptyBasis ==>
    CL_readBlock nP block = CL_Except_ok p ==>
    CL_blockConstants p = CL_BasisKind_storedAt CL_BasisKind_emptyK block /\
    CL_blockTables p p.members = SOME []
Proof
prep_basis CL_emptyBasis_def [CL_emptyA_def, CL_emptyRecA_def] >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_emptyI ps1` >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_emptyRecA ps2` >>
  gvs [CL_emptyA_def, CL_emptyRecA_def, CL_ConstantInfo_toConstantVal_def,
       LENGTH_EQ_NUM_compute] >>
  Cases_on `nP = 0` >>
  gvs (readDefs @ copyDefs @ [CL_emptyA_def, CL_emptyRecA_def]) >>
  simp (installDefs @ copyDefs @ [CL_emptyI_def, CL_emptyA_def])
QED

(* Lean: ConLeche.falseBlock_install  Verify_BasisBlock.lean:168 *)
Theorem CL_falseBlock_install:
  !(nP:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_listBeqBy CL_pinCopyOk block CL_falseBasis ==>
    CL_readBlock nP block = CL_Except_ok p ==>
    CL_blockConstants p = CL_BasisKind_storedAt CL_BasisKind_falseK block /\
    CL_blockTables p p.members = SOME []
Proof
prep_basis CL_falseBasis_def [CL_falseA_def, CL_falseRecA_def] >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_falseI ps1` >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_falseRecA ps2` >>
  gvs [CL_falseA_def, CL_falseRecA_def, CL_ConstantInfo_toConstantVal_def,
       LENGTH_EQ_NUM_compute] >>
  Cases_on `nP = 0` >>
  gvs (readDefs @ copyDefs @ [CL_falseA_def, CL_falseRecA_def]) >>
  simp (installDefs @ copyDefs @ [CL_falseI_def, CL_falseA_def])
QED

Theorem basis_levels_distinct_local:
  CL_BasisDSL_u1N <> CL_BasisDSL_uN /\ CL_BasisDSL_uN <> CL_BasisDSL_u1N
Proof
  EVAL_TAC
QED

(* Lean: ConLeche.eqBlock_install  Verify_BasisBlock.lean:206 *)
Theorem CL_eqBlock_install:
  !(nP:num) (block:CL_ConstantInfo list) (p:CL_BlockShape).
    CL_listBeqBy CL_pinCopyOk block CL_eqBasis ==>
    CL_readBlock nP block = CL_Except_ok p ==>
    CL_blockConstants p = CL_BasisKind_storedAt CL_BasisKind_eqK block /\
    CL_blockTables p p.members = SOME []
Proof
prep_basis CL_eqBasis_def [CL_eqA_def, CL_eqReflA_def, CL_eqRecA_def] >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_eqI ps1` >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_eqReflA ps2` >>
  qmatch_goalsub_abbrev_tac `CL_ConstantInfo_atLps CL_eqRecA ps3` >>
  gvs [CL_eqA_def, CL_eqReflA_def, CL_eqRecA_def,
       CL_ConstantInfo_toConstantVal_def, LENGTH_EQ_NUM_compute] >>
  Cases_on `2 = nP` >> Cases_on `nP <= 3` >>
  gvs (readDefs @ copyDefs @ [CL_eqA_def, CL_eqReflA_def, CL_eqRecA_def,
       CL_eqRecMotive_def, basis_levels_distinct_local]) >>
  gvs [AllCaseEqs()] >>
  simp (installDefs @ copyDefs @ [CL_eqI_def, CL_eqA_def, CL_eqReflA_def,
       CL_eqRecA_def, CL_eqRecMotive_def, basis_levels_distinct_local])
QED
