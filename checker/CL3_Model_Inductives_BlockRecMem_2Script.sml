Theory CL3_Model_Inductives_BlockRecMem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CL_Semantics_Tower_TowerKit_1 CLT3_Kernel_Env CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetTheory_Derive_Univ CLT_Kernel_Level
  CL_Kernel_ExprOps_1 CL_Model_OpenedCtx_1 CL_Verify_Shift_1 CL_Verify_Denote_IndFrame_1 CLT_Kernel_ExprOps
  CL_Verify_Denote_IndFrame_2 CLT_Verify_Shift CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Model_Inductives_BlockRecRead_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_BlockRecMem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality rec_stage_open_checked:
  !FF env p rs i r.
    CL_RecStageG CL_CheckMode_verified FF env p rs /\ oEL i rs = SOME r ==>
    ?fvs concl cv0.
      CL_openPisAtFvars (CL_BlockShape_majorIdxAt p i + 1) (FST r).type 0 =
        SOME (fvs, concl) /\
      CL_ConstChecked CL_CheckMode_verified FF env cv0 (FST r)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`CL_CheckMode_verified`, `FF`, `env`, `p`, `rs`]
    CL_recStageG_tyGen) >> simp [] >>
  disch_then (qspecl_then [`i`, `r`] mp_tac) >>
  simp [CL_RecTyGen_def] >> rpt strip_tac >>
  metis_tac []
QED

(* Lean: ConLeche.Model.recStage_tyPis  Model_Inductives_BlockRecMem.lean:106 *)
Theorem CL_Model_recStage_tyPis:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi:CL_Name -> num).
                ?(fvs:CL_Expr list) (concl:CL_Expr).
                  CL_openPisAtFvars (CL_BlockShape_majorIdxAt p i + 1) (FST r).type 0 = SOME (fvs, concl) /\
                  CL_Verify_denote (FST mpC) envC psi 0 (FST r).type =
                    SOME (CL_Model_blockRecTyAV (FST mpC) envC rs psi i) /\
                  CL_Model_blockRecTyAV (FST mpC) envC rs psi i =
                    CL_Semantics_mkPisAV (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i)
                      (CL_Model_blockRecConclAV (FST mpC) envC p rs psi i) /\
                  LENGTH (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i) =
                    CL_BlockShape_majorIdxAt p i + 1 /\
                  (!(j:num) (x:CL_Expr).
                     oEL j fvs = SOME x ==>
                     (?(pd:CL_Term_Term).
                        oEL j (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i) = SOME pd /\
                        CL_Verify_denote (FST mpC) envC psi j (CL_Expr_fvarTypeD x) = SOME pd)) /\
                  CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_majorIdxAt p i + 1) concl =
                    SOME (CL_Model_blockRecConclAV (FST mpC) envC p rs psi i) /\
                  (!(rho:num -> 'V).
                     CL_Semantics_WellDenoted L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi i))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  drule_all rec_stage_open_checked >> strip_tac >>
  `?ta. CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
        !rho. CL_Semantics_WellDenoted L rho ta` by
    metis_tac [CL_Model_constChecked_reads] >>
  `CL_Model_blockRecTyAV (FST mpC) envC rs psi i = ta` by
    metis_tac [CL_Model_blockRecTyAV_eq] >>
  drule_all CL_Model_denote_openPis >> simp [] >> strip_tac >>
  `CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i = pps` by
    simp [CL_Model_blockRecRdsAV_def, CL_Option_getD_def] >>
  `CL_Model_blockRecConclAV (FST mpC) envC p rs psi i = b` by
    simp [CL_Model_blockRecConclAV_def, CL_Option_getD_def] >>
  simp [] >> metis_tac [CL_Semantics_stripPisAV_eq_mkPis]
QED

(* Lean: ConLeche.Model.recStage_tyBounds  Model_Inductives_BlockRecMem.lean:152 *)
Theorem CL_Model_recStage_tyBounds:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi:CL_Name -> num).
                (!(l:num).
                   l < LENGTH (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i) ==>
                   CL_Term_Term_bvarsBelow l
                     (CL_List_getD (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i) l
                        CL_Term_instInhabitedTerm)) /\
                CL_Term_Term_bvarsBelow (LENGTH (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i))
                  (CL_Model_blockRecConclAV (FST mpC) envC p rs psi i)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  mp_tac (Q.SPECL [`CL_CheckMode_verified`, `FF`, `envC`, `p`, `rs`]
    CL_recStage_facts) >> simp [] >>
  disch_then (qspec_then `r` mp_tac) >>
  impl_tac >- (fs [oEL_EQ_EL] >> metis_tac [EL_MEM]) >> strip_tac >>
  drule_then (qspecl_then [`envC`, `mpC`] mp_tac) CL_Model_recStage_tyPis >>
  simp [] >> disch_then (qspecl_then [`p`, `rs`, `FF`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`i`, `r`] mp_tac) >>
  simp [] >> disch_then (qspec_then `psi` strip_assume_tac) >>
  `CL_Expr_WScoped 0 (FST r).type` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  drule_all CL_Verify_openPisAtFvars_bounded >> strip_tac >>
  drule_all CL_openPisAtFvars_WScoped >> simp [] >> strip_tac >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  drule_then (qspecl_then [`envC`, `psi`, `FST mpC`] mp_tac)
    CL_Model_bvarsBelow_of_reading >> simp [] >> strip_tac >>
  conj_tac
  >- (rpt strip_tac >>
      `l < LENGTH fvs` by fs [] >>
      `oEL l fvs = SOME (EL l fvs)` by simp [oEL_THM] >>
      qpat_x_assum `!j x. oEL j fvs = SOME x ==> _`
        (qspecl_then [`l`, `EL l fvs`] mp_tac) >> simp [] >> strip_tac >>
      `CL_Expr_WScoped l (CL_Expr_fvarTypeD (EL l fvs))` by
        (drule_all CL_openPisAtFvars_typeWScoped >> simp []) >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD (EL l fvs))` by
        metis_tac [EL_MEM] >>
      simp [CL_List_getD_def, CL_Option_getD_def] >> metis_tac []) >>
  simp [] >> metis_tac []
QED
