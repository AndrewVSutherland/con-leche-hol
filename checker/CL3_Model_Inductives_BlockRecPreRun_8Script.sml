Theory CL3_Model_Inductives_BlockRecPreRun_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Verify_Shift CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Kernel_Name
  CL_Verify_Denote_IndFrame_1 CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.recStage_tyClosed  Model_Inductives_BlockRecPreRun.lean:719 *)
Theorem CL_Model_recStage_tyClosed:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==> CL_Expr_WScoped 0 (FST r).type /\ CL_Expr_looseBVarsBounded 0 (FST r).type)
Proof
  rpt strip_tac >>
  drule CL_recStageG_tyGen >> disch_then drule >> strip_tac >>
  gvs [CL_RecTyGen_def, CL_ConstChecked_def] >>
  metis_tac [CL_Expr_WScoped_of_not_hasFvar]
QED

(* Lean: ConLeche.Model.blockRulePdomsAV_reads  Model_Inductives_BlockRecPreRun.lean:731 *)
Theorem CL_Model_blockRulePdomsAV_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi:CL_Name -> num) (fvs:CL_Expr list) (oo:CL_Expr).
             CL_openPisAtFvars (CL_BlockShape_rulePrefixAt p i) (FST r).type 0 = SOME (fvs, oo) ==>
             (!(l:num) (x:CL_Expr).
                oEL l fvs = SOME x ==>
                CL_Verify_denote (FST mpC) envC psi l (CL_Expr_fvarTypeD x) =
                  SOME
                    (CL_List_getD (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi i) l
                       CL_Term_instInhabitedTerm)))))
Proof
  rpt strip_tac >>
  imp_res_tac CL_Verify_openPisAtFvars_length >>
  `l < CL_BlockShape_rulePrefixAt p i` by
    (`l < LENGTH fvs` by metis_tac [oEL_EQ_EL, oEL_THM] >> gvs []) >>
  `i < LENGTH rs` by metis_tac [oEL_EQ_EL, oEL_THM] >>
  imp_res_tac CL_Model_blockRecHrPle >>
  `?fvsL conclL. CL_openPisAtFvars (CL_BlockShape_majorIdxAt p i + 1) (FST r).type 0 = SOME (fvsL, conclL) /\
     (!j x. oEL j fvsL = SOME x ==> ?pd. oEL j (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i) = SOME pd /\
        CL_Verify_denote (FST mpC) envC psi j (CL_Expr_fvarTypeD x) = SOME pd)` by
    (qspec_then `L` mp_tac CL_Model_recStage_tyPis >> simp [] >>
     disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`p`,`rs`,`FF`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`i`,`r`] mp_tac) >> simp [] >>
     disch_then (qspec_then `psi` strip_assume_tac) >> metis_tac []) >>
  `CL_BlockShape_rulePrefixAt p i <= CL_BlockShape_majorIdxAt p i + 1` by (irule LESS_EQ_TRANS >> qexists_tac `CL_BlockShape_majorIdxAt p i` >> conj_tac >- first_assum ACCEPT_TAC >> simp []) >>
  `oEL l fvsL = oEL l fvs` by
    metis_tac [Q.SPECL [`CL_BlockShape_rulePrefixAt p i`, `CL_BlockShape_majorIdxAt p i + 1`, `(FST r).type`, `0`,
        `fvsL`, `fvs`, `oo`, `conclL`] CL_Model_openPisAtFvars_prefix_getElem] >>
  qpat_x_assum `!j x. _ ==> ?pd. _` (qspecl_then [`l`,`x`] mp_tac) >> simp [] >> strip_tac >>
  gvs [CL_Model_blockRulePdomsAV_def, CL_List_getD_def, CL_Option_getD_def] >>
  gvs [oEL_THM, EL_TAKE, LENGTH_TAKE_EQ] 
QED
