Theory CL3_Model_BasisAtBlock_5
Ancestors
  CLT_Prelude CLT3_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Kernel_PropWhen CL_Verify_Denote_1 CLT_Kernel_Env CLT_Term_Syntax
  CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_Positivity CLT_Kernel_Basis CLT_Kernel_Basis_Builder
  CLT_SetTheory_Derive_Pt CLT_Kernel_Level CL_Verify_Denote_Lemmas_1 CLT_Verify_EnvPreds CLT_Kernel_Basis_Eq
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_CoreDefs CLT_Semantics_Interp
  CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_StructParts
  CLT_Verify_Denote_Pinned CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_SetTheory_Core CL_Verify_EnvWF_1
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Verify_Level CLT_Verify_Denote CL_Kernel_Expr_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
  CL3_Model_BasisRename_4 CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Model_BasisEq_1
  CL3_Model_BasisEq_2 CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5 CL3_Model_BasisEq_6
  CL3_Model_BasisEq_7 CL3_Model_BasisEq_8 CL3_Model_BasisEq_9 CL3_Model_BasisEq_10 CL3_Model_BasisEq_11
  CL3_Model_BasisEq_12 CL3_Model_BasisEq_13 CL3_Kernel_PropWhen_1 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Kernel_Env_1 CL3_Kernel_Env_2 CL3_Semantics_EqTower_1 CL3_Model_BasisLfp_1
  CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6
  CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11
  CL3_Model_BasisLfp_12 CL3_Model_BasisLfp_13 CL3_Model_BasisLfp_14 CL3_Model_BasisLfp_15 CL3_Model_BasisLfp_16
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_EqTower_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_EnvPreds_1 CL3_Model_BasisAtBlock_1 CL3_Model_BasisAtBlock_2
  CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eq_block_names:
  CL_ConstantInfo_name CL_eqI = CL_eqName /\
  CL_ConstantInfo_name CL_eqReflA = CL_eqReflName /\
  CL_ConstantInfo_name CL_eqRecA = CL_Name_str CL_eqName (CL_Str "rec") /\
  (!c ps. CL_ConstantInfo_name (CL_ConstantInfo_atLps c ps) = CL_ConstantInfo_name c)
Proof
  simp [CL_eqI_def,CL_eqA_def,CL_eqReflA_def,CL_eqRecA_def,
        CL_ConstantInfo_name_def,CL_ConstantInfo_toConstantVal_def] >>
  Cases >> simp [CL_ConstantInfo_atLps_def,CL_ConstantVal_atLps_def,
                 CL_ConstantInfo_toConstantVal_def]
QED

Theorem eq_block_names_distinct:
  CL_eqName <> CL_eqReflName /\ CL_eqReflName <> CL_eqName /\
  CL_eqName <> CL_Name_str CL_eqName (CL_Str "rec") /\
  CL_Name_str CL_eqName (CL_Str "rec") <> CL_eqName /\
  CL_eqReflName <> CL_Name_str CL_eqName (CL_Str "rec") /\
  CL_Name_str CL_eqName (CL_Str "rec") <> CL_eqReflName /\
  MEM (CL_Name_str CL_eqName (CL_Str "rec")) CL_reservedBasisNames /\
  CL_BasisDSL_u1N <> CL_BasisDSL_uN
Proof
  EVAL_TAC
QED

Theorem eq_block_link:
  !env p p1.
    p1 <> p ==>
    CL_Env_findQ env (CL_Name_str CL_eqName (CL_Str "rec")) =
       SOME (CL_ConstantInfo_atLps CL_eqRecA [p1;p]) ==>
    CL_Env_findQ env CL_eqReflName = SOME (CL_ConstantInfo_atLps CL_eqReflA [p]) ==>
    CL_Verify_PinLinked env (CL_Name_str CL_eqName (CL_Str "rec"))
       (CL_ConstantInfo_atLps CL_eqRecA [p1;p])
Proof
  rpt strip_tac >>
  simp [CL_Verify_PinLinked_def, CL_ConstantInfo_atLps_def, CL_eqRecA_def,
        CL_BasisDSL_rule_def, CL_ConstantInfo_toConstantVal_def,
        CL_RecRuleFire_atLps_def, CL_ConstantVal_atLps_def] >>
  rpt gen_tac >> strip_tac >>
  gvs [CL_ConstantInfo_atLps_def, CL_eqReflA_def, CL_ConstantVal_atLps_def,
       CL_ConstantInfo_toConstantVal_def] >>
  gen_tac >> strip_tac >>
  Cases_on `us` >> gvs [] >> Cases_on `t` >> gvs [] >>
  simp [CL_pinnedInfo_def, eq_block_names_distinct, CL_eqRecA_def, CL_eqReflA_def,
        CL_ConstantInfo_toConstantVal_def, CL_Level_subst_def, CL_Level_subst_go_def]
QED

Theorem eq_refl_shape:
  !p. CL_ConstantInfo_atLps CL_eqReflA [p] =
    CL_ConstantInfo_ctorInfo
      <|name := CL_eqReflName; levelParams := [p];
        type := CL_Expr_forallE (CL_Expr_sort (CL_Level_param p))
          (CL_Expr_forallE (CL_Expr_bvar 0)
            (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_param p])
              (CL_Expr_bvar 1)) (CL_Expr_bvar 0)) (CL_Expr_bvar 0)))|> 2 0 CL_eqName
Proof
  simp [CL_ConstantInfo_atLps_def, CL_eqReflA_def, CL_ConstantInfo_toConstantVal_def,
        CL_ConstantVal_atLps_def, CL_BasisDSL_piI_def,CL_BasisDSL_pi_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_u_def, CL_BasisDSL_bv_def, CL_BasisDSL_ap3_def,
        CL_BasisDSL_cnst_def, CL_Expr_instantiateLevelParams_def, CL_Level_subst_def,
        CL_Level_subst_go_def]
QED

Theorem eq_member_el:
  !D i. i < LENGTH D.names ==> CL_Model_LfpDatum_member D i = EL i D.names
Proof
  simp [CL_Model_LfpDatum_member_def,CL_List_getD_def,oEL_THM,CL_Option_getD_def]
QED

Theorem eq_refl_nest:
  !p. CL_nestCanonCrest [CL_eqName] [CL_Level_param p] 2
       (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqReflA [p])).type =
      SOME (CL_Expr_app (CL_Expr_fvar 2 (CL_Expr_sort CL_Level_zero))
                        (CL_Expr_fvar 1 (CL_Expr_sort CL_Level_zero)))
Proof
  simp [eq_refl_shape, CL_ConstantInfo_toConstantVal_def] >> EVAL_TAC >> simp []
QED

Theorem eq_refl_prefix:
  !ac env psi p ds body.
    CL_Verify_denote ac env psi 0 (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqReflA [p])).type =
      SOME (CL_Semantics_mkPisAV ds body) ==>
    2 <= LENGTH ds ==>
    TAKE 2 ds = [CL_Term_Term_sort (psi p); CL_Term_Term_bvar 0]
Proof
  rpt gen_tac >> simp [eq_refl_shape, CL_ConstantInfo_toConstantVal_def] >>
  Cases_on `ds` >> simp [] >> rename1 `LENGTH ds` >> Cases_on `ds` >> simp [] >>
  strip_tac >> strip_tac >> drule CL_Verify_denote_forallE_inv >>
  simp [CL_Semantics_mkPisAV_def, CL_Verify_denote_sort, CL_Level_eval_def] >>
  strip_tac >> gvs [] >>
  fs [CL_Expr_instantiate1_def, CL_Expr_liftLooseBVars_def] >>
  drule CL_Verify_denote_forallE_inv >>
  simp [CL_Verify_denote_fvar, CL_Semantics_mkPisAV_def] >> metis_tac []
QED



Theorem eq_env_rebuild:
  !E:CL_Env. <|consts := E.consts; tables := E.tables|> = E
Proof
  simp [CL_Env_component_equality]
QED

Theorem eq_refl_original_ctor[local]:
  CL_eqReflA = CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_eqReflA) 2 0 CL_eqName
Proof
  EVAL_TAC
QED

Theorem eq_refl_original_head[local]:
  CL_Expr_getAppFn (SND (THE (CL_Expr_stripPis 2 (CL_ConstantInfo_toConstantVal CL_eqReflA).type))) =
    CL_Expr_const CL_eqName [CL_Level_param CL_BasisDSL_uN]
Proof
  EVAL_TAC
QED

Theorem eq_refl_member[local]:
  !env D c j. CL_Model_LfpOwn env D ==> c < D.k ==> j < D.nctors c ==>
    CL_Env_findQ env (D.ctorName c j) = SOME CL_eqReflA ==>
    CL_Model_LfpDatum_member D c = CL_eqName
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Env_findQ _ _ = SOME CL_eqReflA`
    (assume_tac o ONCE_REWRITE_RULE [eq_refl_original_ctor]) >>
  qpat_x_assum `CL_Model_LfpOwn _ _` (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [CL_Model_LfpOwn_def]) >>
  disch_then (qspec_then `c` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> gvs [] >>
  qpat_x_assum `SOME _ = CL_Expr_stripPis _ _` (mp_tac o AP_TERM
     ``\z:(CL_Expr list # CL_Expr) option. CL_Expr_getAppFn (SND (THE z))``) >>
  simp [CL_Expr_getAppFn_mkAppN,CL_Expr_getAppFn_def,eq_refl_original_head]
QED

(* Lean: ConLeche.Model.coverStep_eq  Model_BasisAtBlock.lean:427 *)
Theorem CL_Model_coverStep_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Env) (env':CL_Env) (L0:CL_ConstantInfo list) (p:CL_Name) (p1:CL_Name).
       p1 <> p ==>
       (!(mpE:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L E (FST mpE) /\ CL_Model_EnvModelM L E (FST mpE) (SND mpE) ==>
          (!(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L
               <| consts := (CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts) ; tables := E.tables |>
               (FST mp) /\
             CL_Model_EnvModelM L
               <| consts := (CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts) ; tables := E.tables |>
               (FST mp)
               (SND mp) ==>
             (!(psi:CL_Name -> num). FST mp CL_eqName psi = CL_Semantics_eqValT psi) ==>
             (!(psi:CL_Name -> num). FST mp CL_eqReflName psi = CL_Semantics_eqReflValT psi) ==>
             CL_Model_RenRel F L0 E
               <| consts := (CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts) ; tables := E.tables |>
               env' ==>
             CL_EnvWF env' ==>
             env' =
               <| consts := (CL_ConstantInfo_atLps CL_eqRecA [p1; p] ::
                             CL_ConstantInfo_atLps CL_eqReflA [p] ::
                               CL_ConstantInfo_atLps CL_eqI [p] :: E.consts) ;
                  tables := E.tables |> ==>
             (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
                FST mp' =
                  CL_Model_renAcval (FST mp)
                    <| consts := (CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts) ; tables := E.tables |>
                    env' /\
                (CL_Model_LfpCover L
                   <| consts := (CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts) ; tables := E.tables |>
                   (SND mp)
                   [] ==>
                 CL_Model_LfpCover L env' (SND mp') [])))))
Proof
  rpt strip_tac >> gvs [] >>
  qabbrev_tac `src = <|consts := CL_eqRecA :: CL_eqReflA :: CL_eqI :: E.consts; tables := E.tables|>` >>
  qabbrev_tac `dst = <|consts := CL_ConstantInfo_atLps CL_eqRecA [p1;p] ::
    CL_ConstantInfo_atLps CL_eqReflA [p] :: CL_ConstantInfo_atLps CL_eqI [p] :: E.consts; tables := E.tables|>` >>
  `CL_Env_findQ src CL_eqName = SOME CL_eqI /\
   CL_Env_findQ src CL_eqReflName = SOME CL_eqReflA /\
   CL_Env_findQ src (CL_Name_str CL_eqName (CL_Str "rec")) = SOME CL_eqRecA /\
   CL_Env_findQ dst CL_eqName = SOME (CL_ConstantInfo_atLps CL_eqI [p]) /\
   CL_Env_findQ dst CL_eqReflName = SOME (CL_ConstantInfo_atLps CL_eqReflA [p]) /\
   CL_Env_findQ dst (CL_Name_str CL_eqName (CL_Str "rec")) = SOME (CL_ConstantInfo_atLps CL_eqRecA [p1;p]) /\
   (!n. CL_eqName <> n ==> CL_eqReflName <> n ==> CL_Name_str CL_eqName (CL_Str "rec") <> n ==>
    CL_Env_findQ src n = CL_Env_findQ E n /\ CL_Env_findQ dst n = CL_Env_findQ E n)` by
     simp [Abbr`src`, Abbr`dst`, CL_Env_findQ_cons, eq_block_names, eq_block_names_distinct,eq_env_rebuild] >>
  fs [CL_Model_RenRel_def] >>
  `CL_Verify_CopyEnv src dst` by metis_tac [CL_Verify_RenEnv_copy] >>
  `CL_Model_EnvModel L E (FST mpE) /\ CL_Model_EnvModel L src (FST mp)` by simp [] >>
  `CL_EnvWF E /\ CL_RecCtorsStored E /\ CL_Verify_BasisPinnedTT E (FST mpE)` by
    fs [CL_Model_EnvModel_def] >>
  `!n ci. CL_Env_findQ dst n = SOME ci ==> MEM n CL_reservedBasisNames ==> CL_Verify_PinLinked dst n ci` by (
    rpt gen_tac >> strip_tac >> strip_tac >>
    Cases_on `n = CL_Name_str CL_eqName (CL_Str "rec")` >-
      (gvs [] >> metis_tac [eq_block_link]) >>
    Cases_on `n = CL_eqReflName` >-
      gvs [CL_Verify_PinLinked_def, CL_ConstantInfo_atLps_def, CL_eqReflA_def] >>
    Cases_on `n = CL_eqName` >-
      gvs [CL_Verify_PinLinked_def, CL_ConstantInfo_atLps_def, CL_eqI_def] >>
    `CL_Env_findQ E n = SOME ci` by metis_tac [] >>
    `CL_Verify_PinLinked E n ci` by metis_tac [CL_Verify_BasisPinnedTT_def] >>
    qpat_x_assum `CL_Verify_PinLinked E n ci` mp_tac >>
    simp [CL_Verify_PinLinked_def] >> disch_tac >> rpt gen_tac >> strip_tac >>
    rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    `?cv0 a b TT0. CL_Env_findQ E rl.ctor = SOME (CL_ConstantInfo_ctorInfo cv0 a b TT0)` by
      metis_tac [CL_RecCtorsStored_def] >>
    `CL_Env_findQ dst rl.ctor = CL_Env_findQ E rl.ctor` by metis_tac [IS_SOME_EXISTS] >>
    metis_tac []) >>
  `!n cv mI rP isK rules.
       CL_Env_findQ dst n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       ~MEM n CL_reservedBasisNames \/ ~isK ==>
       !r. MEM r rules ==> CL_Env_findQ dst r.ctor = CL_Env_findQ src r.ctor /\
       !cvj a b iT. CL_Env_findQ src r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
          CL_Model_ctorTypeFamily (CL_Env_findQ dst) cvj = CL_Model_ctorTypeFamily (CL_Env_findQ src) cvj` by (
    rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
    Cases_on `n = CL_Name_str CL_eqName (CL_Str "rec")` >-
      gvs [eq_block_names_distinct, CL_ConstantInfo_atLps_def, CL_eqRecA_def] >>
    Cases_on `n = CL_eqReflName` >- gvs [CL_ConstantInfo_atLps_def, CL_eqReflA_def] >>
    Cases_on `n = CL_eqName` >- gvs [CL_ConstantInfo_atLps_def, CL_eqI_def] >>
    `CL_Env_findQ E n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)` by metis_tac [] >>
    `?cv0 a b TT0. CL_Env_findQ E r.ctor = SOME (CL_ConstantInfo_ctorInfo cv0 a b TT0)` by
      metis_tac [CL_RecCtorsStored_def] >>
    `CL_Env_findQ dst r.ctor = CL_Env_findQ E r.ctor /\ CL_Env_findQ src r.ctor = CL_Env_findQ E r.ctor` by
      metis_tac [IS_SOME_EXISTS] >>
    conj_tac >- simp [] >>
    rpt gen_tac >> strip_tac >> irule CL_Model_ctorFamily_ind_congr >>
    `CL_Expr_constsResolve E cvj.type` by (
      `CL_Env_findQ E r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a' b' iT)` by metis_tac [] >>
      `MEM (CL_ConstantInfo_ctorInfo cvj a' b' iT) E.consts` by metis_tac [CL_Env_findQ_mem] >>
      qpat_x_assum `CL_EnvWF E` (mp_tac o CONJUNCT1 o REWRITE_RULE [CL_EnvWF_def]) >>
      disch_then (qspec_then `CL_ConstantInfo_ctorInfo cvj a' b' iT` mp_tac) >>
      simp [CL_ConstWF_def,CL_ConstantInfo_toConstantVal_def]) >>
    rpt gen_tac >> strip_tac >>
    drule_all CL_Expr_findQ_isSome_of_piResult_getAppFn_const >>
    metis_tac []) >>
  `!blocks. (!D. MEM D blocks ==>
       CL_Model_LfpClause L (CL_Model_renAcval (FST mp) src dst) D /\
       CL_Model_LfpStored L dst D /\
       CL_Model_LfpReads L (CL_Model_renAcval (FST mp) src dst) dst D /\
       CL_Model_LfpCtorReads L (CL_Model_renAcval (FST mp) src dst) dst D /\
       CL_Model_LfpCaps L dst D) ==>
     ?out. (CL_Model_EnvModel L dst (FST out) /\ CL_Model_EnvModelM L dst (FST out) (SND out)) /\
       FST out = CL_Model_renAcval (FST mp) src dst /\ SND out = blocks` by (
     rpt gen_tac >> strip_tac >>
     qspecl_then [`L`] mp_tac CL_Model_EnvModelM_renameCore >> simp [] >>
     disch_then (qspecl_then [`src`,`dst`,`mp`] mp_tac) >> simp [] >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `blocks` mp_tac) >> simp []) >>
  Cases_on `CL_Model_LfpCover L src (SND mp) []` >| [ALL_TAC, (first_x_assum (qspec_then `[]` mp_tac) >> simp [] >> metis_tac [])] >>
  fs [CL_Model_LfpCover_def] >>
  `!D. MEM D (SND mp) ==> ~MEM CL_eqName D.names ==>
       ((!i. i < D.k ==> CL_Env_findQ dst (CL_Model_LfpDatum_member D i) = CL_Env_findQ src (CL_Model_LfpDatum_member D i)) /\
        (!c. c < D.N ==> !j. j < D.nctors c ==> CL_Env_findQ dst (D.ctorName c j) = CL_Env_findQ src (D.ctorName c j)))` by (
    rpt gen_tac >> strip_tac >> disch_tac >>
    `CL_Model_LfpStored L src D` by metis_tac [CL_Model_EnvModelM_def] >>
    `CL_Model_LfpOwn src D /\ LENGTH D.names = D.k /\ D.N = D.k` by metis_tac [] >>
    `!i. i < D.k ==> MEM (CL_Model_LfpDatum_member D i) D.names` by simp [eq_member_el, EL_MEM] >>
    qpat_x_assum `CL_Model_LfpStored _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_LfpStored_def]) >>
    conj_tac >- (
      rpt gen_tac >> strip_tac >>
      `?cv caps. CL_Env_findQ src (CL_Model_LfpDatum_member D i) = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
      `CL_eqName <> CL_Model_LfpDatum_member D i` by metis_tac [] >>
      `CL_eqReflName <> CL_Model_LfpDatum_member D i /\ CL_Name_str CL_eqName (CL_Str "rec") <> CL_Model_LfpDatum_member D i` by
         (gvs [CL_eqReflA_def, CL_eqRecA_def] >> metis_tac [CL_ConstantInfo_distinct, optionTheory.SOME_11]) >>
      metis_tac []) >>
    rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    `?cv a b iT. CL_Env_findQ src (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv a b iT)` by metis_tac [] >>
    `CL_eqName <> D.ctorName c j /\ CL_Name_str CL_eqName (CL_Str "rec") <> D.ctorName c j` by
      (gvs [CL_eqI_def, CL_eqRecA_def] >> metis_tac [CL_ConstantInfo_distinct, optionTheory.SOME_11]) >>
    `CL_eqReflName <> D.ctorName c j` by (
      strip_tac >>
      `c < D.k` by simp [] >>
      `CL_Env_findQ src (D.ctorName c j) = SOME CL_eqReflA` by metis_tac [] >>
      drule_all eq_refl_member >> metis_tac []) >>
    metis_tac []) >>
  `CL_Verify_ConstRen CL_eqI (CL_ConstantInfo_atLps CL_eqI [p])` by
    (drule CL_Verify_RenEnv_find >> disch_then (qspec_then `CL_eqName` mp_tac) >> simp []) >>
  `!psi d e. CL_Verify_denote (CL_Model_renAcval (FST mp) src dst) dst psi d e =
         CL_Verify_denote (FST mp) src psi d e` by (
    irule CL_Model_denote_ren >> simp [] >> fs [CL_Model_EnvModel_def]) >>
  `!q. CL_Level_substFn q [CL_BasisDSL_uN] [CL_Level_param p] CL_uN = q p` by
    simp [CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def, CL_Level_substFn_def, CL_Level_eval_def] >>
  `!psi. CL_Verify_denote (CL_Model_renAcval (FST mp) src dst) dst psi 0
     (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqI [p])).type =
     SOME (CL_Term_Term_pi (CL_Term_Term_sort (psi p))
       (CL_Term_Term_pi (CL_Term_Term_bvar 0) (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_sort 0))))` by (
    `!psi d. CL_Verify_denote (FST mp) src psi d (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqI [p])).type =
             CL_Verify_denote (FST mp) src
                (CL_Level_substFn psi [CL_BasisDSL_uN] [CL_Level_param p]) d (CL_ConstantInfo_toConstantVal CL_eqI).type` by (
      mp_tac (Q.SPECL [`L`] CL_Model_denote_pair) >>
      simp [] >> disch_then (qspecl_then [`src`,`FST mp`] mp_tac) >> simp [] >>
      disch_then (qspecl_then [`CL_eqI`,`CL_ConstantInfo_atLps CL_eqI [p]`] mp_tac) >> simp [] >>
      simp [CL_eqI_def,CL_eqA_def,CL_ConstantInfo_toConstantVal_def,CL_ConstantInfo_atLps_def,CL_ConstantVal_atLps_def]) >>
    simp [CL_Model_denote_eqA_type, CL_Model_eqTy_def]) >>
  `(!psi. CL_Model_renAcval (FST mp) src dst CL_eqName psi = CL_Semantics_eqValT (CL_Level_substFn psi [CL_BasisDSL_uN] [CL_Level_param p])) /\
   (!psi. CL_Model_renAcval (FST mp) src dst CL_eqReflName psi = CL_Semantics_eqReflValT (CL_Level_substFn psi [CL_BasisDSL_uN] [CL_Level_param p]))` by
    simp [CL_Model_renAcval_def,CL_Model_renTr_def,CL_eqI_def,CL_eqA_def,CL_eqReflA_def,
          CL_ConstantInfo_toConstantVal_def,CL_ConstantInfo_atLps_def,CL_ConstantVal_atLps_def] >>
  qabbrev_tac `eqD = CL_Model_eqLfp L CL_eqName CL_eqReflName (\psi. psi p)` >>
  `CL_Model_LfpClause L (CL_Model_renAcval (FST mp) src dst) eqD` by (
    simp [Abbr`eqD`] >> irule CL_Model_eqLfp_clause >>
    simp [CL_Model_eqValT_app3,CL_Model_eqReflValT_interp]) >>
  `CL_Model_LfpStored L dst eqD` by (
    simp [Abbr`eqD`] >> irule CL_Model_eqLfp_stored >>
    simp [eq_refl_shape, CL_ConstantInfo_atLps_def, CL_eqI_def]) >>
  `CL_Model_LfpReads L (CL_Model_renAcval (FST mp) src dst) dst eqD` by (
    simp [Abbr`eqD`] >> irule CL_Model_eqLfp_reads >>
    simp [] >>
    qexistsl_tac [`<|eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1; ctors := [CL_eqReflName]; neverZero := F|>`,
      `CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqI [p])`] >>
    simp [CL_eqI_def, CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def] >>
    qpat_x_assum `!psi. CL_Verify_denote (CL_Model_renAcval (FST mp) src dst) dst psi 0 _ = SOME _` mp_tac >>
    simp [CL_eqI_def, CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Model_LfpCaps L dst eqD` by (
    simp [Abbr`eqD`] >> irule CL_Model_eqLfp_caps >>
    simp [] >> conj_tac >- (
      simp [eq_refl_shape] >>
      qexistsl_tac [`[CL_Expr_sort (CL_Level_param p); CL_Expr_bvar 0]`,`[CL_Expr_bvar 0]`] >> EVAL_TAC) >>
    qexistsl_tac [`<|eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1; ctors := [CL_eqReflName]; neverZero := F|>`,
      `CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqI [p])`] >>
    simp [CL_eqI_def,CL_eqA_def,CL_ConstantInfo_atLps_def,CL_ConstantVal_atLps_def,
          CL_ConstantInfo_toConstantVal_def,CL_BasisDSL_piI_def,CL_BasisDSL_pi_def,
          CL_BasisDSL_prop_def,CL_Expr_instantiateLevelParams_def,CL_Level_subst_def,
          CL_formerZ_def,CL_formerResSort_def,CL_Level_zeronessOf_def,CL_PropWhen_holds_def,CL_Expr_piResult_def]) >>
  `CL_Model_LfpCtorReads L (CL_Model_renAcval (FST mp) src dst) dst eqD` by (
    simp [Abbr`eqD`,CL_Model_LfpCtorReads_def,CL_Model_eqLfp_def,CL_Model_LfpDatum_member_def,
          CL_List_getD_def,CL_Option_getD_def] >>
    simp [Once eq_refl_shape,CL_Expr_hasFvar_def] >>
    rpt conj_tac
    >- simp [oEL_THM,CL_eqI_def,CL_ConstantInfo_atLps_def,CL_ConstantVal_atLps_def]
    >- (rpt strip_tac >>
        drule_all (SIMP_RULE (srw_ss()) [eq_refl_shape,CL_ConstantInfo_toConstantVal_def] eq_refl_prefix) >> simp [])
    >- (simp [SIMP_RULE (srw_ss()) [eq_refl_shape,CL_ConstantInfo_toConstantVal_def] eq_refl_nest,
              CL_Verify_denote_app,CL_Verify_denote_fvar,CL_Semantics_mkPisAV_def,
              CL_Term_Term_mkAppN_def,CL_Semantics_FieldsEqOn_def] >> EVAL_TAC)) >>
  qabbrev_tac `kept = FILTER (\D. ~MEM CL_eqName D.names) (SND mp)` >>
  `!D. MEM D kept <=> MEM D (SND mp) /\ ~MEM CL_eqName D.names` by
    simp [Abbr`kept`,MEM_FILTER,CONJ_COMM] >>
  qpat_x_assum `!blocks. _ ==> ?out. _` (qspec_then `eqD::kept` mp_tac) >>
  impl_tac >- (
    rpt gen_tac >> simp [] >> strip_tac >> simp [] >>
    irule CL_Model_lfp_keep >> simp []) >>
  strip_tac >> qexists_tac `out` >> simp [] >>
  `eqD.k = 1 /\ eqD.N = 1 /\ eqD.names = [CL_eqName] /\ eqD.nctors 0 = 1 /\
      eqD.ctorName 0 0 = CL_eqReflName /\ CL_Model_LfpDatum_member eqD 0 = CL_eqName` by
    simp [Abbr`eqD`,CL_Model_eqLfp_def,CL_Model_LfpDatum_member_def,CL_List_getD_def,CL_Option_getD_def,oEL_THM] >>
  `!D. MEM D (SND mp) ==> MEM CL_eqName D.names ==> D.names = [CL_eqName]` by (
    rpt gen_tac >> strip_tac >> simp [MEM_EL] >> strip_tac >>
    `LENGTH D.names = D.k` by metis_tac [] >>
    `CL_Model_LfpDatum_member D n = CL_eqName` by simp [eq_member_el] >>
    qpat_x_assum `!D. MEM D (SND mp) ==> !mm. mm < D.k ==> !cv caps. _ ==> caps.all = D.names`
      (qspec_then `D` mp_tac) >>
    simp [] >> disch_then (qspec_then `n` mp_tac) >> simp [CL_eqI_def]) >>
  `!C n. C <> CL_eqName ==> CL_Model_ctorLook (CL_Env_findQ dst) C n = CL_Model_ctorLook (CL_Env_findQ src) C n` by (
    rpt gen_tac >> strip_tac >> Cases_on `n = CL_eqName` >-
      gvs [CL_Model_ctorLook_def,CL_eqI_def,CL_ConstantInfo_atLps_def,CL_Model_ctorEntry_def] >>
    Cases_on `n = CL_Name_str CL_eqName (CL_Str "rec")` >-
      gvs [CL_Model_ctorLook_def,CL_eqRecA_def,CL_ConstantInfo_atLps_def,CL_Model_ctorEntry_def] >>
    Cases_on `n = CL_eqReflName` >-
      (gvs [CL_Model_ctorLook_def,eq_refl_shape,CL_eqReflA_def,CL_Model_ctorEntry_def] >>
       EVAL_TAC >> simp [] >> fs [EVAL ``CL_eqName``]) >>
    `CL_Env_findQ dst n = CL_Env_findQ src n` by metis_tac [] >>
    simp [CL_Model_ctorLook_def]) >>
  `CL_Model_LfpOwn dst eqD` by (
    irule CL_Model_lfpOwn_one >> conj_tac >- simp [] >>
    qexistsl_tac [`CL_eqName`,
      `<|eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1; ctors := [CL_eqReflName]; neverZero := F|>`,
      `[(CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqReflA [p]),2,0)]`,
      `CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_eqI [p])`] >>
    simp [CL_eqI_def,CL_ConstantInfo_atLps_def,CL_ConstantVal_atLps_def,CL_ConstantInfo_toConstantVal_def,
      CL_List_filterMap_def,CL_Model_nestPick_def,CL_Model_ctorLook_def] >>
    simp [eq_refl_shape,Abbr`eqD`,CL_Model_eqLfp_def,CL_Model_ctorEntry_def,CL_ConstantInfo_toConstantVal_def] >>
    EVAL_TAC >> simp [] >> rpt conj_tac >-
      (qexists_tac `[CL_Expr_bvar 1;CL_Expr_bvar 0;CL_Expr_bvar 0]` >> EVAL_TAC) >>
    CONV_TAC (RAND_CONV (fn tm =>
      let val v = genvar (#1 (dom_rng (type_of tm)))
      in SYM (ETA_CONV (mk_abs (v,mk_comb (tm,v)))) end)) >>
    qexists_tac `CL_eqName` >> EVAL_TAC) >>
  simp [CL_Model_LfpCover_def] >> strip_tac >> rpt conj_tac
  >- (
    rpt gen_tac >> strip_tac >> strip_tac >> Cases_on `n = CL_eqName` >-
      (qexists_tac `eqD` >> simp []) >>
    `n <> CL_eqReflName /\ n <> CL_Name_str CL_eqName (CL_Str "rec")` by
      (conj_tac >> strip_tac >> gvs [eq_refl_shape,CL_eqRecA_def,CL_ConstantInfo_atLps_def]) >>
    `CL_Env_findQ src n = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
    qpat_x_assum `!n cv caps. CL_Env_findQ src n = SOME (CL_ConstantInfo_indInfo cv caps) ==> _`
      (qspecl_then [`n`,`cv`,`caps`] mp_tac) >> simp [] >> strip_tac >>
    Cases_on `MEM CL_eqName D.names` >- (
      `D.names = [CL_eqName] /\ LENGTH D.names = D.k` by simp [] >>
      `mm = 0` by (
        qpat_x_assum `LENGTH D.names = D.k` (fn hlen =>
          qpat_x_assum `D.names = [CL_eqName]` (fn hnames =>
            qpat_x_assum `mm < D.k` (mp_tac o REWRITE_RULE [GSYM hlen,hnames,listTheory.LENGTH]))) >>
        decide_tac) >>
      gvs [CL_Model_LfpDatum_member_def,CL_List_getD_def,CL_Option_getD_def,oEL_THM]) >>
    qexists_tac `D` >> simp [] >> qexists_tac `mm` >> simp [])
  >- (rw [] >> simp [])
  >- (rw [] >> simp [])
  >- (
    rpt gen_tac >> strip_tac >- gvs [CL_eqI_def,CL_ConstantInfo_atLps_def] >>
    rpt strip_tac >>
    `CL_Env_findQ src (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
    qpat_x_assum `!D. MEM D (SND mp) ==> !mm. mm < D.k ==> !cv caps. _ ==> caps.all = D.names`
      (qspec_then `D` mp_tac) >> simp [] >> disch_then (qspec_then `mm` mp_tac) >> simp [])
  >- (
    rpt gen_tac >> strip_tac >- simp [] >>
    `CL_Model_LfpOwn src D /\ D.N = D.k /\ LENGTH D.names = D.k` by simp [] >>
    irule CL_Model_LfpOwn_monoOn >> qexists_tac `src` >> simp [] >>
    rpt strip_tac >> irule CL_Model_nestContainer_congr >> simp [] >>
    `MEM (CL_Model_LfpDatum_member D c) D.names` by simp [eq_member_el,EL_MEM] >> gen_tac >>
    `CL_Model_LfpDatum_member D c <> CL_eqName` by (strip_tac >> fs []) >> simp [])
  >- (rw [] >> simp [])
QED
