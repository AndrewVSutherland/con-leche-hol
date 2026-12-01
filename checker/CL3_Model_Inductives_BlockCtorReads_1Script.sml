Theory CL3_Model_Inductives_BlockCtorReads_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Tower_TowerKit_1 CL_Verify_Shift_1 CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1
  CL_Verify_Denote_Inst_1 CL_Verify_Denote_ErasedEq_1 CL_Model_OpenedCtx_1 CL_Kernel_ExprOps_1
  CL_Verify_Subst_1 CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Env CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_BlockHoleRead_1
  CL3_Model_Inductives_BlockHoleRead_2 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5
  CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8
  CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.formerHoleTy_read  Model_Inductives_BlockCtorReads.lean:38 *)
Theorem CL_Model_formerHoleTy_read:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!(psi:CL_Name -> num) (TT:CL_Expr) (n:num).
       ~CL_Expr_hasFvar TT ==>
       IS_SOME (CL_Expr_stripPis n TT) ==>
       (!(ab:CL_Term_Term list) (B:CL_Term_Term).
          n <= LENGTH ab ==>
          CL_Verify_denote acval env psi 0 TT = SOME (CL_Semantics_mkPisAV ab B) ==>
          (?(ty:CL_Expr).
             CL_instPisWith (CL_Model_canonParams n) TT = SOME ty /\
             CL_Expr_WScoped n ty /\
             (!(d:num).
                n <= d ==>
                CL_Verify_denote acval env psi d ty =
                  SOME (CL_Term_Term_liftN (d - n) (CL_Semantics_mkPisAV (DROP n ab) B) 0)))))
Proof
  rpt strip_tac >>
  qspecl_then [`n`,`TT`,`0`] mp_tac CL_Model_openPisAtFvars_of_stripPis_isSome >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `CL_instPisWith fvs TT = SOME oo` by metis_tac [CL_Model_instPisWith_of_openPis] >>
  `CL_Model_Expr_ErasedEqL fvs (CL_Model_canonParams n)` by (
    qspecl_then [`fvs`,`CL_Model_canonParams n`,`0`] irule CL_Model_erasedEqL_of_fvarIdx >>
    simp [CL_Model_canonParams_length] >> rpt conj_tac
    >- metis_tac [SIMP_RULE (srw_ss ()) [] (Q.SPECL [`n`,`TT`,`0`,`fvs`,`oo`] CL_openPisAtFvars_index)]
    >- metis_tac [CL_Model_canonParams_getElemQ]
    >- metis_tac [CL_Verify_openPisAtFvars_length]) >>
  qspecl_then [`fvs`,`CL_Model_canonParams n`,`TT`,`TT`,`oo`] mp_tac
    CL_Model_instPisWith_erasedEq >>
  simp [CL_Expr_ErasedEq_rfl] >> strip_tac >>
  qspecl_then [`acval`,`env`,`psi`,`n`,`0`,`TT`,`fvs`,`oo`,
    `CL_Semantics_mkPisAV ab B`] mp_tac CL_Model_denote_openPis >>
  simp [CL_Model_stripPisAV_mkPisAV_take] >> strip_tac >> gvs [] >>
  `CL_Expr_WScoped n r'` by (
    qspecl_then [`n`,`CL_Model_canonParams n`,`TT`,`r'`] mp_tac CL_wscoped_instPisWith >>
    simp [CL_Expr_WScoped_of_not_hasFvar] >> disch_then irule >> rpt strip_tac >>
    pop_assum (strip_assume_tac o SIMP_RULE (srw_ss ()) [MEM_EL, CL_Model_canonParams_length]) >>
    rename1 `i < n` >> gvs [] >>
    `oEL i (CL_Model_canonParams n) = SOME (EL i (CL_Model_canonParams n))` by
      simp [oEL_EQ_EL, CL_Model_canonParams_length] >>
    drule CL_Model_canonParams_getElemQ >> simp [CL_Expr_WScoped_def]) >>
  `CL_Verify_denote acval env psi n r' =
    SOME (CL_Semantics_mkPisAV (DROP n ab) B)` by metis_tac [CL_Verify_denote_erasedEq] >>
  gvs [] >> rpt strip_tac >>
  qspecl_then [`env`,`psi`,`acval`] mp_tac CL_Verify_denote_lift >>
  simp [] >> disch_then (qspecl_then [`n`,`r'`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.blockCtorReads_of  Model_Inductives_BlockCtorReads.lean:71 *)
Theorem CL_Model_blockCtorReads_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockCtorsCore L env m d lps formers p1 isRec A d.k ==>
          d.k = LENGTH d.memberNames ==>
          (!(c:num) (cvTb:CL_ConstantVal). c < d.k ==> oEL c formers = SOME cvTb ==> cvTb.levelParams = lps) ==>
          (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM c) = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type) ==>
          (!(c:num).
             c < d.k ==>
             (!(j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                (?(A1:CL_Expr).
                   CL_nestCanonCrest d.memberNames (MAP CL_Level_param lps) d.nP (FST ctor).type = SOME A1 /\
                   ~CL_Expr_nestOcc d.memberNames 0 0 A1))) ==>
          (!(c:num).
             c < d.k ==>
             (!(j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                   CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF c j psi))) rho))) ==>
          CL_Model_LfpCtorReads L m env (CL_Model_BlockData_toLfp d)))
Proof
  rpt strip_tac >>
  simp [CL_Model_LfpCtorReads_def, CL_Model_BlockData_toLfp_def] >>
  rpt strip_tac >>
  `oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))` by simp [oEL_EQ_EL] >>
  qabbrev_tac `ctor = EL j (d.ctorsM c)` >>
  fs [CL_Model_BlockNamesOk_def, CL_Model_BlockCtorsCore_def] >>
  `CL_Env_findQ env (FST ctor).name = SOME
     (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d c)) /\
   (FST ctor).levelParams = lps` by metis_tac [] >>
  `CL_Model_BlockAbsRead L env m d lps c j ctor` by metis_tac [] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [CL_Model_BlockAbsRead_def]) >>
  `?Ax. CL_nestCanonCrest d.memberNames (MAP CL_Level_param lps) d.nP (FST ctor).type = SOME Ax /\
    ~CL_Expr_nestOcc d.memberNames 0 0 Ax` by metis_tac [] >>
  `~CL_Expr_hasFvar (FST ctor).type` by metis_tac [] >>
  fs [] >>
  qpat_x_assum `Ax = A'` SUBST_ALL_TAC >>
  qexistsl_tac [`FST ctor`,`d.nP`,`SND ctor`,`CL_Model_BlockData_memberName d c`] >>
  simp [CL_List_getD_def, CL_Option_getD_def] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC)
  >- (rpt strip_tac >>
      `oEL mm formers = SOME (EL mm formers)` by simp [oEL_EQ_EL] >>
      `CL_Model_FormerInEnv L env m (EL mm formers) (CL_blockCapsAt p1 mm isRec)` by metis_tac [] >>
      pop_assum (strip_assume_tac o REWRITE_RULE [CL_Model_FormerInEnv_def]) >>
      qexistsl_tac [`cvS`,`CL_blockCapsAt p1 mm isRec`] >>
      `CL_Model_BlockData_memberName d mm = (EL mm formers).name /\
       (EL mm formers).levelParams = lps` by metis_tac [] >>
      fs [CL_Model_LfpDatum_member_def, CL_Model_BlockData_memberName_def,
          CL_Model_FormerDeclared_def])
  >- (rpt strip_tac >>
      qpat_x_assum `!c j ctor. _ ==> _ /\ _ /\ CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (qspecl_then [`c`,`j`,`ctor`] mp_tac) >>
      simp [CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def] >> strip_tac >>
      `d.nP <= LENGTH (d.dsF c j psi)` by fs [] >>
      qpat_assum `!ph. CL_Verify_denote m env ph 0 (FST ctor).type = _`
        (qspec_then `psi` mp_tac) >> simp [] >>
      disch_then (mp_tac o AP_TERM ``CL_Semantics_stripPisAV (d:'V CL_Model_BlockData).nP``) >>
      simp [CL_Model_stripPisAV_mkPisAV_take] >> strip_tac >> asm_rewrite_tac [])
  >- (gen_tac >>
      `0 < d.k` by (fs [] >> decide_tac) >>
      `oEL 0 formers = SOME (EL 0 formers)` by simp [oEL_EQ_EL] >>
      `CL_Model_FormerData L env m (EL 0 formers) (d.nP + CL_Model_BlockData_nIdxAt d 0)
        d.resSort (d.ppsM 0)` by metis_tac [] >>
      `LENGTH (d.ppsM 0 psi) = d.nP + CL_Model_BlockData_nIdxAt d 0` by
        fs [CL_Model_FormerData_def] >>
      `LENGTH (CL_Model_BlockData_params d psi) = d.nP` by
        simp [CL_Model_BlockData_params_def] >>
      qpat_x_assum `!psi. ?abD. _` (qspec_then `psi` strip_assume_tac) >>
      simp [] >> qexists_tac `abD` >>
      `LENGTH d.memberNames + SND ctor - (c + 1) = SND ctor + (d.k - (c + 1))`
        by (qpat_assum `c < LENGTH d.memberNames` mp_tac >>
            qpat_assum `d.k = LENGTH d.memberNames` (fn th => REWRITE_TAC [th]) >>
            POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
      conj_tac
      >- (qpat_assum `LENGTH d.memberNames + SND ctor - _ = _`
            (fn th => PURE_REWRITE_TAC [th]) >>
          qpat_assum `d.k = LENGTH d.memberNames` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
          first_assum ACCEPT_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `d.k = LENGTH d.memberNames` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      qpat_x_assum `CL_Semantics_FieldsEqOn L _ abD _` mp_tac >>
      simp_tac (srw_ss ()) [CL_Model_LfpDatum_holeTys_def, CL_Model_BlockData_holeCtx_def,
          CL_Model_BlockData_IdsM_def])
QED
