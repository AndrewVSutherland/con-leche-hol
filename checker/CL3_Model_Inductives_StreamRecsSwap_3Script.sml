Theory CL3_Model_Inductives_StreamRecsSwap_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Verify_EnvPreds
  CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT3_Kernel_FEnv CLT_Verify_Denote_Pinned CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CL_Verify_InstLevels_1 CLT_Kernel_Level CLT_SetTheory_Core
  CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Kernel_Inductives_IotaEq
  CLT3_Kernel_CoreDefs CL_Verify_Level_1 CLT_Verify_EnvWF CLT_Verify_Level CLT_Model_Currency CLT_Verify_Denote
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Verify_Extend_RecsTy_1 CL3_Model_Inductives_StreamRecsSem_1
  CL3_Model_Inductives_StreamRecsSem_2 CL3_Model_Inductives_StreamRecsSem_3
  CL3_Model_Inductives_StreamRecsSem_4 CL3_Model_Inductives_StreamRecsSem_5
  CL3_Model_Inductives_StreamRecsSem_6 CL3_Verify_Extend_Recs_1 CL3_Model_Inductives_BlockCover_2
  CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4 CL3_Model_Inductives_BlockCover_5
  CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_EnvPreds_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Swap_1 CL3_Model_Swap_2 CL3_Model_Swap_3 CL3_Kernel_Inductives_BlockTail_1
  CL3_Verify_Denote_Pinned_1 CL3_Model_Env_Laws_1 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_StreamRecsSwap_1 CL3_Model_Inductives_StreamRecsSwap_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stream_swap_record_id[simp]:
  !(cv:CL_ConstantVal). (<| name := cv.name; levelParams := cv.levelParams; type := cv.type |> : CL_ConstantVal) = cv
Proof
  gen_tac >> qspec_then `cv` strip_assume_tac CL_ConstantVal_literal_nchotomy >> simp []
QED

Theorem stream_swap_rule_id[simp]:
  !(r:CL_RecRule). (<| ctor := r.ctor; nfields := r.nfields; fire := r.fire; rhs := r.rhs |> : CL_RecRule) = r
Proof
  gen_tac >> qspec_then `r` strip_assume_tac CL_RecRule_literal_nchotomy >> simp []
QED

Theorem stream_swap_type_transport:
  !(L:'V CL_SetTheory_ops) envG mG phi (cvG:CL_ConstantVal) (TT:CL_Expr) mI rP.
    CL_SetTheory L ==> rP <= mI ==>
    CL_Model_AcvalParamsAt envG mG ==>
    (TT = cvG.type \/
      !psi. ?TS TG.
        CL_Verify_denote mG envG psi 0 TT = SOME TS /\
        CL_Verify_denote mG envG psi 0 cvG.type = SOME TG /\
        (!rho. CL_Model_TEqAt L (mI + 1) rho TS TG) /\
        (!pre idx rest body u.
          CL_Expr_stripPis rP TT = SOME (pre, rest) ==>
          CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
          CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
          !rho ws restS. LENGTH ws = mI + 1 ==>
            CL_Model_TeleFitPA L rho TS ws restS ==>
            L.Mem (CL_Semantics_interp L rho restS) (CL_SetTheory_univ L (CL_Level_eval psi u)))) ==>
    !(us:CL_Level list).
                LENGTH us = LENGTH cvG.levelParams ==>
                (!(TS:CL_Term_Term).
                   CL_Verify_denote mG envG phi 0 (CL_Expr_instantiateLevelParams cvG.levelParams us TT) =
                     SOME TS ==>
                   (?(TG:CL_Term_Term).
                      CL_Verify_denote mG envG phi 0
                        (CL_Expr_instantiateLevelParams cvG.levelParams us cvG.type) =
                        SOME TG /\
                      (!(rho:num -> 'V) (xs:CL_Term_Term list) (rest:CL_Term_Term).
                         LENGTH xs <= mI + 1 ==>
                         CL_Model_TeleFitPA L rho TS xs rest ==>
                         (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho TG xs rest')) /\
                      (!(rho:num -> 'V) (xs:CL_Term_Term list) (rest:CL_Term_Term).
                         LENGTH xs <= mI + 1 ==>
                         CL_Model_TeleFitPA L rho TG xs rest ==>
                         (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho TS xs rest')) /\
                      (!(rho:num -> 'V) (ws:CL_Term_Term list) (restS:CL_Term_Term) (restG:CL_Term_Term).
                         LENGTH ws = mI + 1 ==>
                         CL_Model_TeleFitPA L rho TS ws restS ==>
                         CL_Model_TeleFitPA L rho TG ws restG ==>
                         (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                            CL_Expr_stripPis rP (CL_Expr_instantiateLevelParams cvG.levelParams us cvG.type) =
                              SOME (pre, rest) ==>
                            CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                            CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                            L.Mem (CL_Semantics_interp L rho restG)
                              (CL_SetTheory_univ L (CL_Level_eval phi u))) ==>
                         (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                            CL_Expr_stripPis rP (CL_Expr_instantiateLevelParams cvG.levelParams us TT) =
                              SOME (pre, rest) ==>
                            CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                            CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                            L.Mem (CL_Semantics_interp L rho restS)
                              (CL_SetTheory_univ L (CL_Level_eval phi u))))))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> strip_tac
  >- (gvs [] >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      rpt strip_tac >>
      metis_tac [CL_Model_TeleFitPA_rest_unique]) >>
  rpt gen_tac >> disch_tac >>
  drule CL_Model_denote_instLevels >> disch_then (fn th => simp [th]) >>
  first_x_assum (qspec_then `CL_Level_substFn phi cvG.levelParams us` strip_assume_tac) >>
  gvs [] >> rpt conj_tac
  >- metis_tac [CL_Model_TEqAt_fit]
  >- metis_tac [CL_Model_TEqAt_fit, CL_Model_TEqAt_symm] >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >>
  simp [CL_Expr_stripPis_instantiateLevelParams, OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs [] >>
  Cases_on `p` >> fs [] >>
  qpat_x_assum `CL_Expr_stripPis _ (CL_Expr_instantiateLevelParams _ _ _) = SOME _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Expr_stripPis_instantiateLevelParams, OPTION_MAP_EQ_SOME]) >>
  Cases_on `p` >> gvs [] >>
  qspecl_then [`cvG.levelParams`,`us`,`q`,`mI-rP`,`r'`,`u`] mp_tac CL_Model_motiveLevelQ_instantiateLevelParams >>
  impl_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> first_assum ACCEPT_TAC) >>
  strip_tac >> gvs [CL_Level_eval_subst] >> metis_tac []
QED

(* Lean: ConLeche.Model.storedSwap_sem  Model_Inductives_StreamRecsSwap.lean:269 *)
Theorem CL_Model_storedSwap_sem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (q:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num) (mpG:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L (CL_consBlockRecsT q 0 out envC) (FST mpG) /\
       CL_Model_EnvModelM L (CL_consBlockRecsT q 0 out envC) (FST mpG) (SND mpG) ==>
       LENGTH out = LENGTH q.recs ==>
       (!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          MEM g out ==> ~CL_reservedRecName (FST g).name) ==>
       (!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          MEM g out ==> ~MEM (FST g).name CL_reservedBasisNames) ==>
       CL_streamRecsCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF)
         (CL_mkFEnv (CL_consBlockRecsT q 0 out envC))
         q.recs
         out =
         CL_Except_ok () ==>
       CL_RecCtorsStored (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) /\
       CL_Verify_BasisPinnedTT (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) (FST mpG) /\
       CL_ProjOkT (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) /\
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) m3 ==>
          m3 = FST mpG ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRules L (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) m3 phi)) /\
       (!(c:CL_ConstantInfo).
          MEM c (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC).consts ==>
          ~MEM c (CL_consBlockRecsT q 0 out envC).consts ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (FST mpG) (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) psi 0
                 (CL_ConstantInfo_toConstantVal c).type =
                 SOME ta) /\
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mpG) (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) psi 0
               (CL_ConstantInfo_toConstantVal c).type =
               SOME ta ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta)) /\
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mpG) (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) psi 0
               (CL_ConstantInfo_toConstantVal c).type =
               SOME ta ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (FST mpG (CL_ConstantInfo_name c) psi))
                  (CL_Semantics_interp L rho ta)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt (disch_tac ORELSE gen_tac) >>
  qabbrev_tac `envG = CL_consBlockRecsT q 0 out envC` >>
  qabbrev_tac `envS = CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC` >>
  qabbrev_tac `ops = CL_fueledOps CL_CheckMode_verified FF` >>
  qabbrev_tac `fe = CL_mkFEnv envG` >>
  `CL_FEnv_ok fe` by simp [Abbr`fe`, CL_FEnv_ok_mkFEnv] >>
  `CL_SwapTyList envG.consts envS.consts` by
    (simp [Abbr`envG`, Abbr`envS`] >>
     irule CL_Model_swapTyList_streamRecs >> simp [CL_SwapTyList_of_eq]) >>
  `CL_SwapCongr envG envS` by
    (irule CL_SwapTyList_congrEnv >>
     conj_tac >- (simp [Abbr`envS`, Abbr`envG`, CL_Model_consBlockRecsT_tables] >> NO_TAC) >>
     first_assum ACCEPT_TAC) >>
  `!psi d e. CL_Verify_denote (FST mpG) envS psi d e =
             CL_Verify_denote (FST mpG) envG psi d e` by
    metis_tac [CL_Model_denote_swap] >>
  `!n ci. (!cv mI rP isK rules. ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          CL_Env_findQ envG n = SOME ci ==> CL_Env_findQ envS n = SOME ci` by
    fs [CL_SwapCongr_def] >>
  `!c cvj cnP cnF iT. CL_Env_findQ envS c = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
                     CL_Env_findQ envG c = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)` by
    (fs [CL_SwapCongr_def] >> metis_tac [CL_ConstantInfo_distinct]) >>
  `!cvj. CL_Model_ctorTypeFamily (CL_Env_findQ envS) cvj =
         CL_Model_ctorTypeFamily (CL_Env_findQ envG) cvj` by
    (simp [CL_Model_ctorTypeFamily_def] >> gen_tac >>
     Cases_on `CL_Expr_getAppFn (CL_Expr_piResult cvj.type)` >> simp [] >>
     rename1 `CL_ctorFamily (CL_Env_findQ envS) k = _` >>
     qpat_x_assum `CL_SwapTyList envG.consts envS.consts`
       (strip_assume_tac o Q.SPEC `k` o MATCH_MP (Q.SPECL [`envG`,`envS`] CL_swapTy_findQ_corrEnv)) >>
     simp [CL_ctorFamily_def]) >>
  qabbrev_tac `PP = \j rc g. oEL j q.recs = SOME rc /\ oEL j out = SOME g /\
                                  CL_streamRecCheck_CheckM ops fe rc g = CL_Except_ok ()` >>
  `CL_StreamCorr q PP envS envG` by
    (simp [Abbr`envS`, Abbr`envG`] >> irule CL_StreamCorr_consBlockRecsT >>
     simp [CL_StreamCorr_refl, Abbr`PP`] >>
     metis_tac [CL_streamRecsCheck_inv]) >>
  `!j rc g. PP j rc g ==>
       CL_BlockShape_majorIdxAt q j = rc.mI /\
       LENGTH (MAP (\r:CL_RecRule. r.rhs) rc.rules) = LENGTH (SND (SND g)) /\
       (rc.cvR.type = (FST g).type \/
        CL_recTyCheck_CheckM ops fe (FST g).name (FST g).levelParams (rc.mI + 1) rc.cvR.type (FST g).type = CL_Except_ok ()) /\
       CL_streamRulesCheck_CheckM ops fe (FST g).name (FST g).levelParams rc.rP rc.rules (SND (SND g)) = CL_Except_ok ()` by
    (simp [Abbr`PP`, LENGTH_MAP] >> rpt strip_tac >>
     TRY (simp [CL_BlockShape_majorIdxAt_def, CL_List_getD_def, CL_Option_getD_def] >> NO_TAC) >>
     metis_tac [CL_streamRecCheck_inv, CL_streamRecCompare_inv, CL_streamRulesCheck_inv]) >>
  sg `!j g. MEM (CL_recEntryG q j g) envG.consts ==>
     CL_Expr_looseBVarsBounded 0 (FST g).type /\
     (!psi. ?ta. CL_Verify_denote (FST mpG) envG psi 0 (FST g).type = SOME ta) /\
     (!psi ta. CL_Verify_denote (FST mpG) envG psi 0 (FST g).type = SOME ta ==>
                !rho. CL_Model_WellDenotedTy L rho ta) /\
     (!psi ta. CL_Verify_denote (FST mpG) envG psi 0 (FST g).type = SOME ta ==>
                !rho. L.Mem (CL_Semantics_interp L rho (FST mpG (FST g).name psi)) (CL_Semantics_interp L rho ta)) /\
     (!r. MEM r (CL_generatedRules (CL_BlockShape_rulePrefixAt q j) (FST (SND g)) (SND (SND g))) ==>
          CL_Expr_looseBVarsBounded 0 r.rhs)`
  >- (rpt gen_tac >> disch_tac >>
     `CL_ConstWF envG (CL_recEntryG q j g)` by fs [CL_Model_EnvModel_def, CL_EnvWF_def] >>
     qpat_x_assum `CL_Model_EnvModelM _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     disch_then (fn th => MAP_EVERY (fn h =>
       qpat_assum `MEM (CL_recEntryG q j g) envG.consts`
         (fn hm => mp_tac (MATCH_MP (SPEC (rand (rator (concl hm))) h) hm)))
       (List.take (CONJUNCTS th,3))) >>
     simp [CL_recEntryG_def, CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_name_def] >>
     fs [CL_ConstWF_def, CL_recEntryG_def, CL_ConstantInfo_toConstantVal_def] >>
     rpt (disch_tac ORELSE gen_tac) >> metis_tac []) >>
  qpat_x_assum `CL_StreamCorr _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_StreamCorr_def]) >>
  rpt conj_tac
  >- (simp [CL_RecCtorsStored_def] >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `!n ci. CL_Env_findQ envS n = SOME ci ==> _` (drule_then strip_assume_tac)
      >- (fs [CL_Model_EnvModel_def, CL_RecCtorsStored_def] >>
          metis_tac [CL_ConstantInfo_distinct]) >>
      fs [CL_recEntryS_def, CL_recEntryG_def] >> gvs [] >>
      qpat_x_assum `!j rc g. PP j rc g ==> _` (drule_then (assume_tac o CONJUNCT1 o CONJUNCT2)) >>
      qspecl_then [`CL_BlockShape_rulePrefixAt q j`,`FST (SND g)`,`MAP (\x:CL_RecRule. x.rhs) rc.rules`,`SND (SND g)`] mp_tac CL_streamRule_corr >>
      impl_tac >- simp [] >> disch_then (qspec_then `r` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
      `r.ctor = rG.ctor` by (qpat_x_assum `r = _` (fn h => mp_tac (AP_TERM ``CL_RecRule_ctor`` h)) >> simp []) >>
      fs [CL_Model_EnvModel_def, CL_RecCtorsStored_def] >>
      metis_tac [CL_ConstantInfo_distinct])
  >- (simp [CL_Verify_BasisPinnedTT_def] >> rpt gen_tac >> disch_tac >> disch_tac >>
      qpat_x_assum `!n ci. CL_Env_findQ envS n = SOME ci ==> _` (drule_then strip_assume_tac)
      >- (fs [CL_Model_EnvModel_def, CL_Verify_BasisPinnedTT_def] >>
          metis_tac [CL_Verify_PinLinked_mono]) >>
      fs [Abbr`PP`, oEL_EQ_EL] >> metis_tac [MEM_EL])
  >- (simp [CL_ProjOkT_def] >> rpt gen_tac >> disch_tac >>
      irule CL_TableHead_mono >> qexists_tac `envG` >>
      fs [CL_Model_EnvModel_def, CL_ProjOkT_def] >>
      metis_tac [CL_SwapCongr_tableEq])
  >- (rpt gen_tac >> disch_tac >> disch_tac >> gvs [] >>
      simp [CL_Model_RecRules_def] >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      `!phi. CL_Model_RecRules L envG (FST mpG) phi` by fs [CL_Model_EnvModelM_def] >>
      `CL_Model_AcvalParamsAt envG (FST mpG)` by fs [CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def] >>
      qpat_x_assum `!n ci. CL_Env_findQ envS n = SOME ci ==> _` (drule_then strip_assume_tac)
      >- (`CL_Model_RecRuleLaw L envG (FST mpG) phi n cv mI rP isK rl` by
            metis_tac [CL_Model_RecRules_def] >>
          `rP <= mI` by (fs [CL_Model_RecRuleLaw_def] >> metis_tac []) >>
          `!us. LENGTH us = LENGTH cv.levelParams ==>
               ?ra. CL_Verify_denote (FST mpG) envG phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME ra /\
                    !rho. CL_Semantics_WellDenoted L rho ra` by (fs [CL_Model_RecRuleLaw_def] >> metis_tac []) >>
          qspec_then `L` mp_tac CL_Model_recRuleLaw_stored >>
          impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspecl_then [`isK`,`envG`,`envS`,`FST mpG`] mp_tac) >>
          disch_then (fn th => qpat_assum `CL_Model_EnvModel L envG (FST mpG)`
            (fn h => qspec_then `FST mpG` mp_tac (MATCH_MP th h))) >>
          simp [] >> rpt (impl_tac >- first_assum ACCEPT_TAC) >>
          disch_then (qspecl_then [`phi`,`n`,`cv`,`cv.type`,`mI`,`rP`,`rl`,`rl.rhs`] mp_tac) >>
          simp [stream_swap_record_id, stream_swap_rule_id] >>
          impl_tac >- (qspecl_then [`L`,`envG`,`FST mpG`,`phi`,`cv`,`cv.type`,`mI`,`rP`] mp_tac stream_swap_type_transport >> simp []) >>
          impl_tac >- (rpt (gen_tac ORELSE disch_tac) >> first_x_assum (qspec_then `us` mp_tac) >> simp [] >> strip_tac >> gvs []) >> simp []) >>
      qpat_x_assum `CL_ConstantInfo_recInfo _ _ _ _ _ = CL_recEntryS _ _ _ _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_recEntryS_def]) >> gvs [] >>
      qpat_x_assum `!j rc g. PP j rc g ==> _` (drule_then (fn th => MAP_EVERY assume_tac [CONJUNCT1 th, CONJUNCT1 (CONJUNCT2 th), CONJUNCT1 (CONJUNCT2 (CONJUNCT2 th)), CONJUNCT2 (CONJUNCT2 (CONJUNCT2 th))])) >>
      qspecl_then [`CL_BlockShape_rulePrefixAt q j`,`FST (SND g)`,`MAP (\x:CL_RecRule. x.rhs) rc.rules`,`SND (SND g)`] mp_tac CL_streamRule_corr >>
      impl_tac >- simp [] >> disch_then (qspec_then `rl` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
      `MEM (CL_recEntryG q j g) envG.consts` by (qpat_assum `CL_Env_findQ envG _ = SOME (CL_recEntryG q j g)`
          (ACCEPT_TAC o MATCH_MP CL_Env_findQ_mem)) >>
      qpat_x_assum `!j g. MEM (CL_recEntryG q j g) envG.consts ==> _` (drule_then strip_assume_tac) >>
      `CL_Model_RecRuleLaw L envG (FST mpG) phi (FST g).name (FST g) (CL_BlockShape_majorIdxAt q j)
         (CL_BlockShape_rulePrefixAt q j) (CL_recKExpected q (FST (SND g))) rG` by
        (qpat_assum `!phi. CL_Model_RecRules L envG (FST mpG) phi`
          (qspecl_then [`phi`,`(FST g).name`,`FST g`,`CL_BlockShape_majorIdxAt q j`,
           `CL_BlockShape_rulePrefixAt q j`,`CL_recKExpected q (FST (SND g))`,
           `CL_generatedRules (CL_BlockShape_rulePrefixAt q j) (FST (SND g)) (SND (SND g))`] mp_tac
            o REWRITE_RULE [CL_Model_RecRules_def]) >>
         impl_tac >- fs [CL_recEntryG_def] >>
         disch_then (qspec_then `rG` mp_tac) >> simp []) >>
      `CL_BlockShape_rulePrefixAt q j <= rc.mI` by (fs [CL_Model_RecRuleLaw_def] >> metis_tac []) >>
      `!us. LENGTH us = LENGTH (FST g).levelParams ==>
           ?ra. CL_Verify_denote (FST mpG) envG phi 0 (CL_Expr_instantiateLevelParams (FST g).levelParams us rG.rhs) = SOME ra /\
                !rho. CL_Semantics_WellDenoted L rho ra` by (fs [CL_Model_RecRuleLaw_def] >> metis_tac []) >>
      qspec_then `L` mp_tac CL_Model_recRuleLaw_stored >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspecl_then [`CL_recKExpected q (FST (SND g))`,`envG`,`envS`,`FST mpG`] mp_tac) >>
      disch_then (fn th => qpat_assum `CL_Model_EnvModel L envG (FST mpG)`
            (fn h => qspec_then `FST mpG` mp_tac (MATCH_MP th h))) >>
      simp [] >> rpt (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`phi`,`(FST g).name`,`FST g`,`rc.cvR.type`,`rc.mI`,`CL_BlockShape_rulePrefixAt q j`,`rG`,`rl.rhs`] mp_tac) >>
      impl_tac >- (
        qspecl_then [`L`,`envG`,`FST mpG`,`phi`,`FST g`,`rc.cvR.type`,`rc.mI`,`CL_BlockShape_rulePrefixAt q j`]
          mp_tac stream_swap_type_transport >> simp [] >>
        impl_tac >- (
          qpat_x_assum `rc.cvR.type = _ \/ _` strip_assume_tac >> simp [] >>
          disj2_tac >>
          qspec_then `L` mp_tac CL_Model_storedTy_sem >> simp [] >>
          disch_then (qspecl_then [`envG`,`mpG`] mp_tac) >> simp [] >>
          disch_then (qspecl_then [`FF`,`(FST g).name`,`(FST g).levelParams`,`rc.mI+1`,`rc.cvR.type`,`(FST g).type`] mp_tac) >>
          gs [Abbr`ops`,Abbr`fe`] >> rpt (impl_tac >- first_assum ACCEPT_TAC) >>
          `CL_BlockShape_rulePrefixAt q j < rc.mI + 1` by decide_tac >>
          disch_tac >> gen_tac >> first_x_assum (qspec_then `psi` strip_assume_tac) >>
          qexistsl_tac [`TS`,`TG`] >> simp [] >> rpt strip_tac >>
          first_x_assum (qspecl_then [`CL_BlockShape_rulePrefixAt q j`,`pre`,`idx`,`rest`,`body`,`u`] mp_tac) >> simp [] >>
          disch_then (qspecl_then [`rho`,`ws`,`restS`] mp_tac) >> simp []) >>
        simp []) >>
      impl_tac >- (
        `?r0. oEL i rc.rules = SOME r0 /\ r0.rhs = rl.rhs` by
          (qexists_tac `EL i rc.rules` >> fs [oEL_EQ_EL, EL_MAP, LENGTH_MAP]) >>
        sg `rl.rhs = rG.rhs \/ CL_ruleAgree_CheckM ops fe (FST g).name r0.ctor (FST g).levelParams rl.rhs rG.rhs = CL_Except_ok ()`
        >- (qpat_assum `CL_FEnv_ok fe` (fn h => mp_tac (MATCH_MP (Q.SPECL [`ops`,`fe`] CL_streamRulesCheck_inv) h)) >>
           disch_then (qspecl_then [`(FST g).name`,`(FST g).levelParams`,`rc.rP`,`rc.rules`,`SND (SND g)`] mp_tac) >>
           impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspecl_then [`i`,`r0`,`rG.rhs`] mp_tac o CONJUNCT2) >> simp [])
        >- (fs [] >> rpt (gen_tac ORELSE disch_tac) >> first_x_assum (qspec_then `us` mp_tac) >> simp [] >> strip_tac >> gvs []) >>
        qpat_assum `CL_Model_AcvalParamsAt envG (FST mpG)`
          (fn h => simp [MATCH_MP CL_Model_denote_instLevels h]) >>
        qspec_then `L` mp_tac CL_Model_storedRhs_sem >> simp [] >>
        disch_then (qspecl_then [`envG`,`mpG`] mp_tac) >> simp [] >>
        disch_then (qspecl_then [`FF`,`(FST g).name`,`r0.ctor`,`(FST g).levelParams`,`rl.rhs`,`rG.rhs`] mp_tac) >>
        gs [Abbr`ops`,Abbr`fe`] >> rpt (impl_tac >- first_assum ACCEPT_TAC) >>
        disch_tac >> rpt (gen_tac ORELSE disch_tac) >>
        first_x_assum (qspecl_then [`CL_Level_substFn phi (FST g).levelParams us`,`RaG`] mp_tac) >>
        qpat_assum `CL_Model_AcvalParamsAt envG (FST mpG)` (fn h => fs [MATCH_MP CL_Model_denote_instLevels h])) >>
      qpat_x_assum `rl = _` (fn h => PURE_ONCE_REWRITE_TAC [GSYM h]) >> gs [])
  >- (    gen_tac >> disch_tac >> disch_tac >>
    qpat_x_assum `!c. MEM c envS.consts ==> _` (drule_then strip_assume_tac) >> gvs [] >>
    qpat_x_assum `!j rc g. PP j rc g ==> _` (drule_then (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) >>
    qpat_x_assum `!j g. MEM (CL_recEntryG q j g) envG.consts ==> _` (drule_then strip_assume_tac) >>
    simp [CL_recEntryS_def, CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_name_def] >>
    sg `!psi. ?TS. CL_Verify_denote (FST mpG) envG psi 0 rc.cvR.type = SOME TS /\
       (!rho. CL_Model_WellDenotedTy L rho TS) /\
       !rho. L.Mem (CL_Semantics_interp L rho (FST mpG (FST g).name psi)) (CL_Semantics_interp L rho TS)`
    >- (qpat_x_assum `rc.cvR.type = _ \/ _` strip_assume_tac
        >- (gvs [] >> rpt gen_tac >> first_x_assum (qspec_then `psi` strip_assume_tac) >> metis_tac []) >>
        qspec_then `L` mp_tac CL_Model_storedTy_sem >> simp [] >>
        disch_then (qspecl_then [`envG`,`mpG`] mp_tac) >> simp [] >>
        disch_then (qspecl_then [`FF`,`(FST g).name`,`(FST g).levelParams`,`rc.mI+1`,`rc.cvR.type`,`(FST g).type`] mp_tac) >>
        gs [Abbr`ops`,Abbr`fe`] >> rpt (impl_tac >- first_assum ACCEPT_TAC) >>
        disch_tac >> gen_tac >> first_x_assum (qspec_then `psi` strip_assume_tac) >> qexists_tac `TS` >> simp [] >>
        gen_tac >> `CL_Semantics_interp L rho TS = CL_Semantics_interp L rho TG` by metis_tac [CL_Model_TEqAt_interp_eq] >> metis_tac []) >>
    rpt conj_tac >> rpt (disch_tac ORELSE gen_tac) >>
    qpat_x_assum `!psi. ?TS. CL_Verify_denote _ _ _ _ _ = SOME TS /\ _` (qspec_then `psi` strip_assume_tac) >> gvs [])
QED
