Theory CL3_Model_BasisAtBlock_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Basis_Eq CLT3_Kernel_Level CLT_Kernel_Env CLT_Kernel_Basis_Names CLT3_Kernel_Basis CLT_Term_Syntax
  CLT_Kernel_Basis_Builder CLT_Kernel_Level CLT_Verify_EnvPreds CLT_Kernel_Basis_Eq CLT_Kernel_Expr
  CLT_Kernel_Basis CLT_Kernel_Name CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Nat CLT_Kernel_Basis_False
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Env CLT_Verify_EnvWF CL_Kernel_Name_1 CLT3_Kernel_Canon
  CL_Kernel_Expr_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3 CL3_Model_BasisRename_4
  CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Verify_EnvPreds_1 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2
  CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5 CL3_Model_BasisEq_6 CL3_Model_BasisEq_7
  CL3_Model_BasisEq_8 CL3_Model_BasisEq_9 CL3_Model_BasisEq_10 CL3_Model_BasisEq_11 CL3_Model_BasisEq_12
  CL3_Model_BasisEq_13 CL3_Semantics_Decl_1 CL3_Model_BasisBlocks_1 CL3_Model_BasisBlocks_2
  CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5 CL3_Model_BasisBlocks_6
  CL3_Model_BasisBlocks_7 CL3_Model_BasisBlocks_8 CL3_Model_BasisBlocks_9 CL3_Model_BasisBlocks_10
  CL3_Model_BasisBlocks_11 CL3_Model_BasisBlocks_12 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Semantics_EqTower_1 CL3_Verify_BasisBlock_1 CL3_Verify_BasisBlock_2 CL3_Model_BasisEmpty_1
  CL3_Model_BasisEmpty_2 CL3_Model_BasisEmpty_3 CL3_Model_BasisEmpty_4 CL3_Model_BasisFalse_1
  CL3_Model_BasisFalse_2 CL3_Model_BasisFalse_3 CL3_Model_BasisFalse_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisAtBlock_1
  CL3_Model_BasisAtBlock_2 CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5
  CL3_Model_BasisAtBlock_6 CL3_Model_BasisAtBlock_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
Theorem basis_char_eq:
  (m < 55296 /\ n < 55296) ==> (CL_Char_ofNatAux m = CL_Char_ofNatAux n <=> m = n)
Proof
  strip_tac >> CONV_TAC (LAND_CONV (REWR_CONV CL_Char_ofNatAux_eq_compute)) >> simp []
QED

Theorem basis_run_ren:
  !kappa block kind E env2.
  CL_listBeqBy CL_pinCopyOk block (CL_BasisKind_decls kind) /\
  MAP (\p. (CL_ConstantInfo_toConstantVal p).levelParams) (CL_BasisKind_decls kind) =
    MAP (\p. (CL_ConstantInfo_toConstantVal p).levelParams) (CL_BasisKind_installed kind) /\
  (!p. MEM p (CL_BasisKind_installed kind) ==>
       MEM (CL_ConstantInfo_name p) CL_reservedBasisNames /\
       CL_pinnedInfo (CL_ConstantInfo_name p) = p /\
       (kappa ==>
        (!cv mI rP isK rules. p <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
        (CL_ConstantInfo_toConstantVal p).levelParams = [] /\ CL_ConstantInfo_atLps p [] = p)) /\
  CL_Semantics_BasisInstallRun E (CL_BasisKind_storedAt kind block) env2 ==>
  ?env1. CL_Semantics_BasisInstallRun E (CL_BasisKind_installed kind) env1 /\
    CL_Model_RenRel kappa (CL_BasisKind_installed kind) E env1 env2
Proof
  rpt gen_tac >> strip_tac >>
  `CL_Model_PinPairs kappa (CL_BasisKind_installed kind) (CL_BasisKind_storedAt kind block)` by
    (PURE_REWRITE_TAC [CL_BasisKind_storedAt_def] >>
     mp_tac (Q.SPECL [`kappa`, `block`, `CL_BasisKind_decls kind`,
                    `CL_BasisKind_installed kind`] CL_Model_pinPairs_of_ok) >>
     asm_rewrite_tac []) >>
  metis_tac [CL_Model_renRel_chain, CL_Model_RenRel_refl]
QED

Theorem basis_closed_pins:
  !kind.
  (kind = CL_BasisKind_natK \/ kind = CL_BasisKind_emptyK \/ kind = CL_BasisKind_falseK \/
   kind = CL_BasisKind_eqK) ==>
  MAP (\p. (CL_ConstantInfo_toConstantVal p).levelParams) (CL_BasisKind_decls kind) =
    MAP (\p. (CL_ConstantInfo_toConstantVal p).levelParams) (CL_BasisKind_installed kind) /\
  (!p. MEM p (CL_BasisKind_installed kind) ==>
       MEM (CL_ConstantInfo_name p) CL_reservedBasisNames /\
       CL_pinnedInfo (CL_ConstantInfo_name p) = p /\
       (kind <> CL_BasisKind_eqK ==>
        (!cv mI rP isK rules. p <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
        (CL_ConstantInfo_toConstantVal p).levelParams = [] /\ CL_ConstantInfo_atLps p [] = p))
Proof
  gen_tac >> strip_tac >> simp [CL_BasisKind_installed_def] >> (conj_tac >- EVAL_TAC) >>
  gen_tac >> simp [] >> strip_tac >> gvs [] >> EVAL_TAC >> simp [basis_char_eq]
QED

Theorem basis_keep_finish:
  !L E mp env1 env2 pins.
  CL_SetTheory L /\
  CL_Model_EnvModel L E (FST mp) /\ CL_Model_EnvModelM L E (FST mp) (SND mp) /\
  CL_Model_CoverStep L E mp env1 /\ CL_Model_RenRel T pins E env1 env2 /\ CL_EnvWF env2 /\
  (!p. MEM p pins ==> CL_Model_pinRulesLF p) ==>
  CL_Model_CoverStep L E mp env2
Proof
  rw [CL_Model_CoverStep_def, CL_Model_CoverTo_def] >>
  rename1 `CL_Model_CoverRel L E env1 (FST mp) (FST m1)` >>
  `!p. MEM p pins ==> !cv mI rP isK rules.
        p = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
        !r. MEM r rules ==> (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams = []` by
    (mp_tac (Q.SPEC `pins` CL_Model_hlf_of) >> asm_rewrite_tac []) >>
  qpat_x_assum `CL_SetTheory L` (fn st =>
    mp_tac (Q.SPECL [`E`, `env1`, `env2`, `pins`, `mp`] (MATCH_MP CL_Model_coverStep_keep st)) >>
    impl_tac >- simp [] >> disch_then (qspec_then `m1` mp_tac) >>
    asm_rewrite_tac [] >> strip_tac >>
    rename1 `FST m2 = CL_Model_renAcval (FST m1) env1 env2` >>
    qexists_tac `m2` >>
    mp_tac (Q.SPECL [`T`, `pins`, `E`, `env1`, `env2`, `mp`] (MATCH_MP CL_Model_CoverRel_ren st)) >>
    impl_tac >- simp [] >> disch_then (qspec_then `m1` mp_tac) >>
    impl_tac >- simp [] >> disch_then (qspec_then `m2` mp_tac) >>
    asm_rewrite_tac [] >> metis_tac [])
QED

Theorem basis_keep_at:
  CL_SetTheory L /\ CL_Model_EnvModel L E (FST mp) /\ CL_Model_EnvModelM L E (FST mp) (SND mp) /\
  (kind = CL_BasisKind_natK \/ kind = CL_BasisKind_emptyK \/ kind = CL_BasisKind_falseK) /\
  CL_pinListOk block (CL_BasisKind_decls kind) /\
  CL_Semantics_BasisInstallRun E (CL_BasisKind_storedAt kind block) env2 /\ CL_EnvWF env2 ==>
  CL_Model_CoverStep L E mp env2
Proof
  strip_tac >> fs [CL_pinListOk_def] >>
  `?env1. CL_Semantics_BasisInstallRun E (CL_BasisKind_installed kind) env1 /\
          CL_Model_RenRel T (CL_BasisKind_installed kind) E env1 env2` by
    (match_mp_tac (Q.SPECL [`T`, `block`, `kind`, `E`, `env2`] basis_run_ren) >>
     mp_tac (Q.SPEC `kind` basis_closed_pins) >>
     metis_tac [CL_BasisKind_distinct]) >>
  `CL_Model_CoverStep L E mp env1` by
    metis_tac [CL_Model_declBasisPB_natK, CL_Model_declBasisPB_emptyK, CL_Model_declBasisPB_falseK] >>
  match_mp_tac (Q.SPECL [`L`, `E`, `mp`, `env1`, `env2`, `CL_BasisKind_installed kind`] basis_keep_finish) >>
  gvs [CL_BasisKind_installed_def] >> rpt strip_tac >> gvs [] >>
  EVAL_TAC >> simp [basis_char_eq, CL_ConstantInfo_toConstantVal_def]
QED

Theorem basis_eq_link:
  CL_pinListOk block (CL_BasisKind_decls CL_BasisKind_eqK) ==>
  ?p q. p <> q /\ CL_BasisKind_storedAt CL_BasisKind_eqK block =
      [CL_ConstantInfo_atLps CL_eqI [q]; CL_ConstantInfo_atLps CL_eqReflA [q];
       CL_ConstantInfo_atLps CL_eqRecA [p;q]]
Proof
  simp [CL_pinListOk_def, CL_BasisKind_decls_def, CL_eqBasis_def] >>
  Cases_on `block` >> simp [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b1 CL_eqA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk bs [CL_eqReflA; CL_eqRecA]` >>
  Cases_on `bs` >> simp [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b2 CL_eqReflA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk cs [CL_eqRecA]` >>
  Cases_on `cs` >> simp [CL_listBeqBy_def] >>
  rename1 `CL_pinCopyOk b3 CL_eqRecA` >>
  rename1 `CL_listBeqBy CL_pinCopyOk ds []` >>
  Cases_on `ds` >> simp [CL_listBeqBy_def] >>
  simp [CL_pinCopyOk_def] >> strip_tac >>
  `CL_Model_conKind b1 = 3 /\ (CL_ConstantInfo_toConstantVal b1).name = CL_eqName` by
    (qpat_x_assum `CL_pinAgrees b1 _` (mp_tac o MATCH_MP CL_Model_pinAgrees_cv) >>
     simp [CL_Model_conKind_atLps, CL_Model_conKind_def, CL_eqA_def,
           CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def, CL_ConstantVal_atLps_def] >>
     strip_tac >>
     first_assum (mp_tac o AP_TERM ``(\cv:CL_ConstantVal. cv.name)``) >> simp []) >>
  `CL_Model_conKind b2 = 4 /\ (CL_ConstantInfo_toConstantVal b2).name = CL_eqReflName` by
    (qpat_x_assum `CL_pinAgrees b2 _` (mp_tac o MATCH_MP CL_Model_pinAgrees_cv) >>
     simp [CL_Model_conKind_atLps, CL_Model_conKind_def, CL_eqReflA_def,
           CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def, CL_ConstantVal_atLps_def] >>
     strip_tac >>
     first_assum (mp_tac o AP_TERM ``(\cv:CL_ConstantVal. cv.name)``) >> simp []) >>
  `CL_Model_conKind b3 = 5` by
    (qpat_x_assum `CL_pinAgrees b3 _` (mp_tac o MATCH_MP CL_Model_pinAgrees_cv) >>
     simp [CL_Model_conKind_atLps, CL_Model_conKind_def, CL_eqRecA_def]) >>
  Cases_on `b1` >> gvs [CL_Model_conKind_def] >>
  Cases_on `b2` >> gvs [CL_Model_conKind_def] >>
  Cases_on `b3` >> gvs [CL_Model_conKind_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_eqName <> CL_eqReflName /\ CL_BasisDSL_u1N <> CL_BasisDSL_uN` by (EVAL_TAC >> simp [basis_char_eq]) >>
  fs [CL_blockLinksOk_def, CL_constNamedQ_def, FIND_thm, CL_ConstantInfo_name_def,
      CL_ConstantInfo_toConstantVal_def, CL_List_headQ_def, CL_Option_getD_def,
      CL_eqA_def, CL_eqReflA_def, CL_eqRecA_def, CL_BasisDSL_rule_def, CL_pinLinkOk_def] >>
  fs [CL_ConstantInfo_toConstantVal_def] >>
  rpt (qpat_x_assum `LENGTH _ = 1` mp_tac >> simp [LENGTH_EQ_NUM_compute] >> strip_tac) >>
  qpat_x_assum `LENGTH _ = 2` mp_tac >> simp [LENGTH_EQ_NUM_compute] >> strip_tac >>
  fs [CL_Level_subst_def, CL_Level_subst_go_def, CL_BasisKind_storedAt_def,
      CL_BasisKind_installed_def, MAP2_DEF, CL_ConstantInfo_toConstantVal_def] >>
  imp_res_tac CL_nodup_of_nameNodup >>
  gvs [CL_eqReflA_def, CL_eqRecA_def, CL_BasisDSL_rule_def] >> metis_tac []
QED

Theorem basis_eq_at:
  CL_SetTheory L /\ CL_Model_EnvModel L E (FST mp) /\ CL_Model_EnvModelM L E (FST mp) (SND mp) /\
  CL_pinListOk block (CL_BasisKind_decls CL_BasisKind_eqK) /\
  CL_Semantics_BasisInstallRun E (CL_BasisKind_storedAt CL_BasisKind_eqK block) env2 /\ CL_EnvWF env2 ==>
  CL_Model_CoverStep L E mp env2
Proof
  strip_tac >>
  `?env1. CL_Semantics_BasisInstallRun E (CL_BasisKind_installed CL_BasisKind_eqK) env1 /\
          CL_Model_RenRel F (CL_BasisKind_installed CL_BasisKind_eqK) E env1 env2` by
    (match_mp_tac (Q.SPECL [`F`, `block`, `CL_BasisKind_eqK`, `E`, `env2`] basis_run_ren) >>
     mp_tac (Q.SPEC `CL_BasisKind_eqK` basis_closed_pins) >>
     simp [] >> fs [CL_pinListOk_def]) >>
  qpat_x_assum `CL_SetTheory L` (fn st =>
    mp_tac (Q.SPECL [`E`, `env1`, `mp`] (MATCH_MP CL_Model_declBasisPB_eqK st)) >>
    asm_rewrite_tac [] >> strip_tac >>
    rename1 `CL_Model_CoverRel L E env1 (FST mp) (FST m1)` >>
    drule_then strip_assume_tac basis_eq_link >>
    rename1 `CL_BasisKind_storedAt CL_BasisKind_eqK block =
              [CL_ConstantInfo_atLps CL_eqI [q]; CL_ConstantInfo_atLps CL_eqReflA [q];
               CL_ConstantInfo_atLps CL_eqRecA [p;q]]` >>
    `env1 = <| consts := CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts; tables := E.tables |>` by
      (qpat_x_assum `CL_Semantics_BasisInstallRun E _ env1` mp_tac >>
       simp [CL_BasisKind_installed_def, CL_Semantics_BasisInstallRun_def]) >>
    (qpat_x_assum `env1 = _` SUBST_ALL_TAC) >>
    `env2 = <| consts := CL_ConstantInfo_atLps CL_eqRecA [p;q] ::
                         CL_ConstantInfo_atLps CL_eqReflA [q] ::
                         CL_ConstantInfo_atLps CL_eqI [q] :: E.consts; tables := E.tables |>` by
      (qpat_x_assum `CL_Semantics_BasisInstallRun E _ env2` mp_tac >>
       simp [CL_Semantics_BasisInstallRun_def]) >>
    qpat_x_assum `env2 = _` (fn henv =>
      let val target = rhs (concl henv) in
      SUBST_ALL_TAC henv >>
    mp_tac (Q.SPECL [`E`, `^target`, `CL_BasisKind_installed CL_BasisKind_eqK`, `q`, `p`]
                    (MATCH_MP CL_Model_coverStep_eq st)) >>
    rpt (impl_tac >- simp []) >> disch_then (qspec_then `mp` mp_tac) >>
    impl_tac >- simp [] >> disch_then (qspec_then `m1` mp_tac) >>
    asm_rewrite_tac [] >> strip_tac >>
    rename1 `FST m2 = CL_Model_renAcval (FST m1) _ _` >>
    simp [CL_Model_CoverStep_def, CL_Model_CoverTo_def] >> qexists_tac `m2` >>
    mp_tac (Q.SPECL [`F`, `CL_BasisKind_installed CL_BasisKind_eqK`, `E`,
                     `<| consts := CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts; tables := E.tables |>`,
                     `^target`, `mp`] (MATCH_MP CL_Model_CoverRel_ren st)) >>
    impl_tac >- simp [] >> disch_then (qspec_then `m1` mp_tac) >>
    impl_tac >- simp [] >> disch_then (qspec_then `m2` mp_tac) >>
    asm_rewrite_tac [] >> metis_tac []
      end))
QED

(* Lean: ConLeche.Model.declBasisPB_at  Model_BasisAtBlock.lean:862 *)
Theorem CL_Model_declBasisPB_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L E (FST mp) /\ CL_Model_EnvModelM L E (FST mp) (SND mp) ==>
       (!(kind:CL_BasisKind) (block:CL_ConstantInfo list).
          kind <> CL_BasisKind_quotK ==>
          CL_pinListOk block (CL_BasisKind_decls kind) ==>
          CL_Semantics_BasisInstallRun E (CL_BasisKind_storedAt kind block) env2 ==>
          CL_EnvWF env2 ==>
          CL_Model_CoverStep L E mp env2))
Proof
  rpt strip_tac >> Cases_on `kind` >> gvs [] >>
  metis_tac [basis_keep_at, basis_eq_at]
QED
