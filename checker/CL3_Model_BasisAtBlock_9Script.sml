Theory CL3_Model_BasisAtBlock_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Basis
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_SetTheory_Core CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL_Kernel_Name_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3 CL3_Model_BasisRename_4
  CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Kernel_Env_1 CL3_Kernel_Env_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisAtBlock_1
  CL3_Model_BasisAtBlock_2 CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5
  CL3_Model_BasisAtBlock_6 CL3_Model_BasisAtBlock_7 CL3_Model_BasisAtBlock_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem coverHead_lookup:
  !E ci n.
    CL_Env_findQ <| consts := ci :: E.consts; tables := E.tables |> n =
      if CL_ConstantInfo_name ci = n then SOME ci else CL_Env_findQ E n
Proof
  gen_tac >> qspec_then `E` strip_assume_tac CL_Env_literal_nchotomy >> asm_simp_tac (srw_ss()) [CL_Env_findQ_cons]
QED

Theorem coverHead_resolves:
  !E n cv a b iT.
    CL_EnvWF E /\ CL_Env_findQ E n = SOME (CL_ConstantInfo_ctorInfo cv a b iT) ==>
    CL_Expr_constsResolve E cv.type
Proof
  simp [CL_EnvWF_def, CL_ConstWF_def] >> rpt strip_tac >>
  drule CL_Env_findQ_mem >> strip_tac >> res_tac >>
  fs [CL_ConstantInfo_toConstantVal_def]
QED

Theorem coverHead_quot:
  CL_ConstantInfo_name CL_quotA = CL_quotName /\
  MEM CL_quotName CL_reservedBasisNames /\
  CL_pinnedInfo CL_quotName = CL_quotA
Proof
  EVAL_TAC
QED

Theorem coverHead_quotCaps:
  !ps cv caps.
    CL_ConstantInfo_atLps CL_quotA ps = CL_ConstantInfo_indInfo cv caps ==>
    caps.all = []
Proof
  simp [CL_quotA_def, CL_ConstantInfo_atLps_def] >> rw []
QED

Theorem coverHead_stripThree:
  !x y z body. CL_Expr_stripPis 3 (CL_Expr_forallE x (CL_Expr_forallE y (CL_Expr_forallE z body))) =
      SOME ([x;y;z],body)
Proof
  REWRITE_TAC [GSYM (EVAL ``SUC (SUC (SUC 0))``), CL_Expr_stripPis_def] >> simp []
QED

Theorem coverHead_quotMkShape:
  !ps. ?cv bs us.
    CL_ConstantInfo_atLps CL_quotMkA ps = CL_ConstantInfo_ctorInfo cv 2 1 CL_quotName /\
    CL_Expr_stripPis 3 cv.type =
      SOME (bs, CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName us) (CL_Expr_bvar 2)) (CL_Expr_bvar 1))
Proof
  simp [CL_quotMkA_def, CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
        CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_piI_def, CL_BasisDSL_pi_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
        CL_Expr_instantiateLevelParams_def, coverHead_stripThree] 
QED

Theorem coverHead_quotMkEntry:
  !CC. CC <> CL_quotName ==> CL_Model_ctorEntry CC CL_quotMkA = NONE
Proof
  simp [CL_quotMkA_def, CL_Model_ctorEntry_def, CL_BasisDSL_piI_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_ap2_def, CL_BasisDSL_cnst_def,
        coverHead_stripThree, CL_Expr_getAppFn_def]
QED

Theorem coverHead_entry:
  !pin ps CC.
    (!cv a b iT. pin = CL_ConstantInfo_ctorInfo cv a b iT ==> pin = CL_quotMkA) /\
    CC <> CL_quotName ==>
    CL_Model_ctorEntry CC (CL_ConstantInfo_atLps pin ps) = CL_Model_ctorEntry CC pin
Proof
  Cases_on `pin` >>
  TRY (simp [CL_ConstantInfo_atLps_def, CL_Model_ctorEntry_def] >> NO_TAC) >>
  simp [] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 SUBST1_TAC assume_tac) >>
  simp [coverHead_quotMkEntry] >>
  qspec_then `ps` strip_assume_tac coverHead_quotMkShape >>
  asm_simp_tac (srw_ss()) [CL_Model_ctorEntry_def, CL_Expr_getAppFn_def]
QED

Theorem coverHead_ctorResult:
  !cv a b iT bs us args C.
    CL_quotMkA = CL_ConstantInfo_ctorInfo cv a b iT /\
    CL_Expr_stripPis (a+b) cv.type = SOME (bs, CL_Expr_mkAppN (CL_Expr_const C us) args) ==>
    C = CL_quotName
Proof
  rpt gen_tac >> strip_tac >> CCONTR_TAC >>
  `CL_Model_ctorEntry C CL_quotMkA = NONE` by metis_tac [coverHead_quotMkEntry] >>
  `CL_Expr_getAppFn (CL_Expr_mkAppN (CL_Expr_const C us) args) = CL_Expr_const C us` by
    simp [CL_Expr_getAppFn_mkAppN, CL_Expr_getAppFn_def] >>
  metis_tac [CL_Model_ctorEntry_self, NOT_SOME_NONE]
QED

Theorem coverHead_atLpsInd:
  !pin ps cv caps.
    CL_ConstantInfo_atLps pin ps = CL_ConstantInfo_indInfo cv caps ==>
    ?cv0 caps0. pin = CL_ConstantInfo_indInfo cv0 caps0
Proof
  Cases_on `pin` >> simp [CL_ConstantInfo_atLps_def]
QED

(* Lean: ConLeche.Model.coverStep_head  Model_BasisAtBlock.lean:979 *)
Theorem CL_Model_coverStep_head:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Env) (env:CL_Env) (env':CL_Env) (pin:CL_ConstantInfo) (p':CL_ConstantInfo) (L0:CL_ConstantInfo list) (mpE:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L E (FST mpE) /\ CL_Model_EnvModelM L E (FST mpE) (SND mpE) ==>
       (!(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
          CL_Model_RenRel F L0 E env env' ==>
          CL_EnvWF env' ==>
          env = <| consts := (pin :: E.consts) ; tables := E.tables |> ==>
          env' = <| consts := (p' :: E.consts) ; tables := E.tables |> ==>
          CL_ConstantInfo_name p' = CL_ConstantInfo_name pin ==>
          p' = CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal p').levelParams ==>
          CL_Env_findQ E (CL_ConstantInfo_name pin) = NONE ==>
          (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             p' = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
             (!(r:CL_RecRule). MEM r rules ==> r.fire <> CL_RecRuleFire_plain)) ==>
          (!(cv:CL_ConstantVal) (caps:CL_IndCaps). pin = CL_ConstantInfo_indInfo cv caps ==> pin = CL_quotA) ==>
          (!(cv:CL_ConstantVal) (a:num) (b:num) (iT:CL_Name).
             pin = CL_ConstantInfo_ctorInfo cv a b iT ==>
             pin = CL_quotMkA /\
             (?(q:CL_Name). CL_Env_findQ E CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]))) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
             FST mp' = CL_Model_renAcval (FST mp) env env' /\
             (CL_Model_LfpCover L env (SND mp) [] ==> CL_Model_LfpCover L env' (SND mp') []))))
Proof
  rpt strip_tac >>
  `CL_Env_findQ env (CL_ConstantInfo_name pin) = SOME pin /\
   CL_Env_findQ env' (CL_ConstantInfo_name pin) = SOME p'` by
    (qpat_x_assum `env = _` (SUBST1_TAC) >>
     qpat_x_assum `env' = _` (SUBST1_TAC) >> asm_simp_tac std_ss [coverHead_lookup]) >>
  `!n. CL_ConstantInfo_name pin <> n ==>
     CL_Env_findQ env n = CL_Env_findQ E n /\ CL_Env_findQ env' n = CL_Env_findQ E n` by
    (qpat_x_assum `env = _` SUBST1_TAC >> qpat_x_assum `env' = _` SUBST1_TAC >>
     asm_simp_tac std_ss [coverHead_lookup]) >>
  `!n. IS_SOME (CL_Env_findQ E n) ==> CL_ConstantInfo_name pin <> n` by
    (rpt strip_tac >> metis_tac [IS_SOME_EXISTS, NOT_SOME_NONE]) >>
  `!n. CL_ConstantInfo_name pin <> n ==> CL_Env_findQ env' n = CL_Env_findQ env n` by
    metis_tac [] >>
  `CL_RecCtorsStored E /\ CL_Verify_BasisPinnedTT E (FST mpE) /\ CL_EnvWF E` by
    fs [CL_Model_EnvModel_def] >>
  `CL_Verify_RenEnv env env'` by fs [CL_Model_RenRel_def] >>
  `CL_RecCtorsStored env'` by metis_tac [CL_Model_recCtors_ren] >>
  `!n ci. CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==>
     CL_Verify_PinLinked env' n ci` by
    (simp [CL_Verify_PinLinked_def] >> rpt strip_tac >>
     Cases_on `CL_ConstantInfo_name pin = n` >- metis_tac [SOME_11] >>
     `CL_Env_findQ E n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)` by metis_tac [] >>
     `IS_SOME (CL_Env_findQ E rl.ctor)` by metis_tac [CL_RecCtorsStored_def, IS_SOME_EXISTS] >>
     `CL_Env_findQ E rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)` by metis_tac [] >>
     `CL_Verify_PinLinked E n (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
       metis_tac [CL_Verify_BasisPinnedTT_def] >>
     fs [CL_Verify_PinLinked_def]) >>
  `!n cv mI rP isK rules.
     CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
     ~MEM n CL_reservedBasisNames \/ ~isK ==>
     !r. MEM r rules ==>
       CL_Env_findQ env' r.ctor = CL_Env_findQ env r.ctor /\
       !cvj a b iT. CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
         CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj =
         CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj` by
    (rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >> disch_tac >>
     `?cv0 a0 b0 iT0. CL_Env_findQ env' r.ctor = SOME (CL_ConstantInfo_ctorInfo cv0 a0 b0 iT0)` by
       metis_tac [CL_RecCtorsStored_def] >>
     `CL_ConstantInfo_name pin <> r.ctor` by
       (Cases_on `CL_ConstantInfo_name pin = n` >-
          (strip_tac >> fs []) >>
        `CL_Env_findQ E n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)` by metis_tac [] >>
        `IS_SOME (CL_Env_findQ E r.ctor)` by metis_tac [CL_RecCtorsStored_def, IS_SOME_EXISTS] >>
        metis_tac []) >>
     conj_tac >- metis_tac [] >>
     rpt strip_tac >> irule CL_Model_ctorFamily_ind_congr >> rpt strip_tac >>
     `CL_Env_findQ E r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT)` by metis_tac [] >>
     `CL_Expr_constsResolve E cvj.type` by metis_tac [coverHead_resolves] >>
     `IS_SOME (CL_Env_findQ E TT)` by metis_tac [CL_Expr_findQ_isSome_of_piResult_getAppFn_const] >>
     metis_tac []) >>
  `!blocks. (!D. MEM D blocks ==>
       CL_Model_LfpClause L (CL_Model_renAcval (FST mp) env env') D /\
       CL_Model_LfpStored L env' D /\
       CL_Model_LfpReads L (CL_Model_renAcval (FST mp) env env') env' D /\
       CL_Model_LfpCtorReads L (CL_Model_renAcval (FST mp) env env') env' D /\
       CL_Model_LfpCaps L env' D) ==>
     ?mp'. (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
       FST mp' = CL_Model_renAcval (FST mp) env env' /\ SND mp' = blocks` by
    (qpat_x_assum `CL_Model_RenRel _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_RenRel_def]) >>
     qpat_x_assum `CL_SetTheory L` (fn th =>
       mp_tac (Q.SPECL [`env`,`env'`,`mp`] (MATCH_MP CL_Model_EnvModelM_renameCore th))) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     ntac 5 (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  Cases_on `CL_Model_LfpCover L env (SND mp) []` >| [ALL_TAC,
    (qpat_x_assum `!blocks. _` (qspec_then `[]` mp_tac) >> simp [] >> metis_tac [])] >>
  `!D mm. MEM D (SND mp) ==> mm < D.k ==> CL_Model_LfpDatum_member D mm <> CL_quotName` by
    (rpt gen_tac >> disch_tac >> disch_tac >> strip_tac >>
     `?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by
        metis_tac [CL_Model_LfpCover_member_find] >>
     `CL_Verify_BasisPinnedTT env (FST mp)` by fs [CL_Model_EnvModel_def] >>
     `CL_Verify_PinCopy (CL_ConstantInfo_indInfo cv caps) CL_quotA` by
       metis_tac [CL_Verify_BasisPinnedTT_def,coverHead_quot] >>
     `caps.all = []` by metis_tac [CL_Verify_PinCopy_def,coverHead_quotCaps] >>
     metis_tac [CL_Model_LfpCover_all_ne]) >>
  `!D. MEM D (SND mp) ==>
     (!mm. mm < D.k ==> CL_Env_findQ env' (CL_Model_LfpDatum_member D mm) =
                          CL_Env_findQ env (CL_Model_LfpDatum_member D mm)) /\
     (!c j. c < D.N ==> j < D.nctors c ==> CL_Env_findQ env' (D.ctorName c j) =
                                            CL_Env_findQ env (D.ctorName c j))` by
    (rpt gen_tac >> disch_tac >> conj_tac >-
       (rpt strip_tac >> qpat_x_assum `!n. _ <> n ==> CL_Env_findQ env' n = CL_Env_findQ env n` match_mp_tac >> strip_tac >>
        `?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by
          metis_tac [CL_Model_LfpCover_member_find] >>
        metis_tac [SOME_11, coverHead_quot]) >>
     rpt strip_tac >> qpat_x_assum `!n. _ <> n ==> CL_Env_findQ env' n = CL_Env_findQ env n` match_mp_tac >> strip_tac >>
     `c < D.k /\ CL_Model_LfpOwn env D` by
       (qpat_x_assum `CL_Model_LfpCover L env (SND mp) []`
          (MAP_EVERY (qspec_then `D` mp_tac) o (fn xs => List.drop (xs,5)) o CONJUNCTS o REWRITE_RULE [CL_Model_LfpCover_def]) >>
        metis_tac []) >>
     `?cv a b iT bs args. CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv a b iT) /\
       CL_Expr_stripPis (a+b) cv.type = SOME (bs, CL_Expr_mkAppN
         (CL_Expr_const (CL_Model_LfpDatum_member D c) (MAP CL_Level_param cv.levelParams)) args)` by
       (qpat_x_assum `CL_Model_LfpOwn env D`
          (qspec_then `c` mp_tac o List.last o CONJUNCTS o REWRITE_RULE [CL_Model_LfpOwn_def]) >>
        metis_tac []) >>
     `pin = CL_ConstantInfo_ctorInfo cv a b iT` by metis_tac [SOME_11] >>
     `CL_quotMkA = CL_ConstantInfo_ctorInfo cv a b iT` by metis_tac [] >>
     metis_tac [coverHead_ctorResult]) >>
  `CL_Verify_CopyEnv env env'` by metis_tac [CL_Verify_RenEnv_copy] >>
  qpat_x_assum `!blocks. _` (qspec_then `SND mp` mp_tac) >> impl_tac >-
    (gen_tac >> disch_tac >>
     qpat_x_assum `!D. MEM D (SND mp) ==> _ /\ _` (qspec_then `D` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `CL_SetTheory L` (fn th =>
       mp_tac (Q.SPECL [`env`,`env'`,`mp`] (MATCH_MP CL_Model_lfp_keep th))) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `D` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- metis_tac [] >> disch_then ACCEPT_TAC) >>
  strip_tac >> qexists_tac `mp'` >>
  (qpat_x_assum `env = _` (K ALL_TAC) >> qpat_x_assum `env' = _` (K ALL_TAC) >>
   asm_simp_tac std_ss []) >>
  `!CC. CC <> CL_quotName ==> !n.
     CL_Model_ctorLook (CL_Env_findQ env') CC n = CL_Model_ctorLook (CL_Env_findQ env) CC n` by
    (rpt gen_tac >> disch_tac >> irule CL_Model_ctorLook_congr >> gen_tac >>
     Cases_on `n = CL_ConstantInfo_name pin` >-
       (`CL_Model_ctorEntry CC p' = CL_Model_ctorEntry CC pin` by
          (qpat_x_assum `p' = CL_ConstantInfo_atLps _ _`
             (fn th => CONV_TAC (LAND_CONV (RAND_CONV (K th)))) >>
           irule coverHead_entry >> metis_tac []) >>
        qexistsl_tac [`pin`,`p'`] >> metis_tac []) >>
     Cases_on `CL_Env_findQ E n` >> metis_tac []) >>
  qpat_x_assum `CL_Model_LfpCover L env (SND mp) []` mp_tac >>
  simp [CL_Model_LfpCover_def] >> strip_tac >> rpt conj_tac
  >- (rpt gen_tac >> rpt disch_tac >> Cases_on `n = CL_ConstantInfo_name pin` >-
        (`?cv0 caps0. pin = CL_ConstantInfo_indInfo cv0 caps0` by
            metis_tac [coverHead_atLpsInd, SOME_11] >>
         metis_tac [coverHead_quot]) >>
      qpat_x_assum `!n cv caps. CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) ==> _`
        (qspecl_then [`n`,`cv`,`caps`] (irule)) >>
      metis_tac [])
  >- first_assum ACCEPT_TAC
  >- (gen_tac >> disch_tac >>
      qpat_x_assum `!D. MEM D (SND mp) ==> _ /\ _` (qspec_then `D` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      mp_tac (Q.SPECL [`env`,`env'`,`D`] CL_Model_LfpOwn_monoOn) >>
      impl_tac >- metis_tac [] >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- metis_tac [] >>
      impl_tac >- (rpt strip_tac >> irule CL_Model_nestContainer_congr >> metis_tac []) >>
      disch_then ACCEPT_TAC)
QED
