Theory CL3_Model_Inductives_StructFrameKit_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CL_Semantics_Tower_TowerKit_1 CL_Verify_Shift_1 CL_Verify_Leaves_1
  CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CL_Semantics_Sat_1 CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CL_Verify_Denote_1 CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Verify_InferLeaves_1 CLT_Verify_Shift CLT_Verify_Denote CLT_Verify_InferLeaves
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Kernel_TypeChecker_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_IndTele_1 CL3_Verify_Extend_Inversions_1 CL3_Model_Reading_Levels_1 CL3_Model_CtxOkKit_1
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.formerData_of  Model_Inductives_StructFrameKit.lean:1350 *)
Theorem CL_Model_formerData_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (cvT:CL_ConstantVal) (cvTa:CL_ConstantVal) (nP:num) (resSort:CL_Level) (bs:CL_Expr list).
          cvTa = cvT /\
          CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cvT F F F = CL_Except_ok () ==>
          CL_Expr_stripPis nP cvTa.type = SOME (bs, CL_Expr_sort resSort) ==>
          (?(pps:(CL_Name -> num) -> CL_Term_Term list).
             CL_Model_FormerData L env (FST mp) cvTa nP resSort pps)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) >> disch_tac >>
  drule CL_checkConstantVal_inv >> strip_tac >>
  imp_res_tac CL_Expr_WScoped_of_not_hasFvar >>
  imp_res_tac CL_Expr_LeavesBounded_of_not_hasFvar >>
  imp_res_tac CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
  `?fvs. CL_openPisAtFvars nP cvT.type 0 = SOME (fvs, CL_Expr_sort resSort)` by
    metis_tac [CL_Model_openPisAtFvars_of_stripPis_sort] >>
  `!psi. ?ps.
     CL_Verify_denote (FST mp) env psi 0 cvT.type =
       SOME (CL_Semantics_mkPisAV ps (CL_Term_Term_sort (CL_Level_eval psi resSort))) /\
     LENGTH ps = nP /\
     (!rho. CL_Semantics_WellDenoted L rho
        (CL_Semantics_mkPisAV ps (CL_Term_Term_sort (CL_Level_eval psi resSort)))) /\
     CL_Semantics_DomsBelow 0 ps` by
    (gen_tac >>
     `CL_Model_ClaimsAt L env (FST mp) psi FF` by
       metis_tac [CL_Model_claimsAt_of] >>
     `?ta. CL_Verify_denote (FST mp) env psi 0 cvT.type = SOME ta` by
       metis_tac [CL_Model_acceptedReads_of] >>
     `CL_Model_CtxOk L env (FST mp) psi 0 [] cvT.type` by
       metis_tac [CL_Model_CtxOk_nil] >>
     `!rho. CL_Semantics_WellDenoted L rho ta` by
       metis_tac [CL_Model_ClaimsAt_inferRow, CL_Semantics_Sat_nil] >>
     `?gamma R. CL_Model_PiTeleAV nP ta gamma R /\
        CL_Model_Opened L env (FST mp) psi nP cvT.type fvs
          (CL_Expr_sort resSort) gamma R` by
       metis_tac [CL_Model_opened_of] >>
     fs [CL_Model_Opened_def, CL_Verify_denote_sort] >>
     drule CL_Model_stripPisAV_of_piTeleAV >> strip_tac >>
     `CL_Term_Term_bvarsBelow 0 ta` by
       metis_tac [CL_Model_bvarsBelow_of_reading] >>
     drule CL_Semantics_stripPisAV_eq_mkPis >> strip_tac >>
     rename1 `CL_Semantics_stripPisAV nP ta = SOME (ps, _)` >>
     qexists_tac `ps` >>
     gvs [] >> metis_tac [CL_Semantics_stripPisAV_below]) >>
  pop_assum
    (fn th =>
       let val sk = CONV_RULE SKOLEM_CONV th
           val pps = mk_var ("pps", type_of (fst (dest_exists (concl sk))))
       in Thm_cont.X_CHOOSE_THEN pps
            (fn h => ASSUME_TAC h >> EXISTS_TAC pps) sk
       end) >>
  PURE_REWRITE_TAC [CL_Model_FormerData_def] >> rpt conj_tac
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (rpt gen_tac >> disch_tac >>
      `CL_Verify_denote (FST mp) env psi1 0 cvT.type =
       CL_Verify_denote (FST mp) env psi2 0 cvT.type` by
        metis_tac [CL_Model_denote_params_ext] >>
      `CL_Semantics_mkPisAV (pps psi1) (CL_Term_Term_sort (CL_Level_eval psi1 resSort)) =
       CL_Semantics_mkPisAV (pps psi2) (CL_Term_Term_sort (CL_Level_eval psi2 resSort))` by
        metis_tac [optionTheory.SOME_11] >>
      `pps psi1 = pps psi2 /\
       CL_Term_Term_sort (CL_Level_eval psi1 resSort) =
       CL_Term_Term_sort (CL_Level_eval psi2 resSort)` by
        metis_tac [CL_Model_mkPisAV_inj] >>
      fs [])
  >- metis_tac []
QED
