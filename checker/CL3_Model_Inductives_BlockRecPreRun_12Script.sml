Theory CL3_Model_Inductives_BlockRecPreRun_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_Env
  CLT_Prelude CLT3_Prelude CLT_Kernel_Env CLT3_Kernel_Inductives_StructParts CLT_Kernel_Name CLT_Kernel_Level CL_Verify_Level_1
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2 CL3_Kernel_TypeChecker_1
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockRec_stage_runs_aux[local]:
  CL_RecStage CL_CheckMode_verified FF envC p rs R /\ c < LENGTH rs ==>
  c < LENGTH R /\
  ?fvs conclE sty.
    CL_openPisAtFvars (CL_BlockShape_majorIdxAt p c + 1)
      (FST (CL_List_getD rs c (CL_instInhabitedConstantVal, ([], (0, []))))).type
      0 = SOME (fvs, conclE) /\
    CL_inferTypeCore CL_CheckMode_verified F envC FF
      (CL_BlockShape_majorIdxAt p c + 1) conclE = CL_Except_ok sty /\
    CL_ensureSortCore CL_CheckMode_verified F envC FF
      (CL_BlockShape_majorIdxAt p c + 1) sty = CL_Except_ok (SND (SND (EL c R)))
Proof
  strip_tac >>
  `oEL c rs = SOME (EL c rs)` by simp [oEL_THM] >>
  drule CL_RecStage_tyGenAt >> disch_then drule >>
  simp [] >> strip_tac >>
  fs [CL_List_getD_def, CL_Option_getD_def, CL_RecTyGen_def] >>
  fs [oEL_EQ_EL] >>
  qexistsl_tac [`FST x`, `FST (SND x)`, `FST (SND (SND (SND x)))`] >>
  gvs [] >> metis_tac [SND]
QED

(* Lean: ConLeche.Model.blockRecElimLevel_run  Model_Inductives_BlockRecPreRun.lean:917 *)
Theorem CL_Model_blockRecElimLevel_run:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (?(uOf:num -> CL_Level).
       !(c:num).
         c < LENGTH rs ==>
         (?(fvs:CL_Expr list) (conclE:CL_Expr) (sty:CL_Expr).
            CL_openPisAtFvars (CL_BlockShape_majorIdxAt p c + 1)
              (FST (CL_List_getD rs c (CL_instInhabitedConstantVal, ([], (0, []))))).type
              0 =
              SOME (fvs, conclE) /\
            CL_inferTypeCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) conclE =
              CL_Except_ok sty /\
            CL_ensureSortCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) sty =
              CL_Except_ok (uOf c)))
Proof
  rw [CL_RecStageG_def] >>
  qexists_tac `\c. SND (SND (EL c x))` >>
  rpt strip_tac >> drule_all blockRec_stage_runs_aux >> simp []
QED

(* Lean: ConLeche.Model.blockRecUOf_run  Model_Inductives_BlockRecPreRun.lean:947 *)
Theorem CL_Model_blockRecUOf_run:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (uOf:num -> CL_Level) (R:(CL_ConstantVal # (num # CL_Level)) list).
    CL_RecStage CL_CheckMode_verified FF envC p rs R ==>
    (!(c:num).
       c < LENGTH rs ==>
       (?(fvs:CL_Expr list) (conclE:CL_Expr) (sty:CL_Expr).
          CL_openPisAtFvars (CL_BlockShape_majorIdxAt p c + 1)
            (FST (CL_List_getD rs c (CL_instInhabitedConstantVal, ([], (0, []))))).type
            0 =
            SOME (fvs, conclE) /\
          CL_inferTypeCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) conclE =
            CL_Except_ok sty /\
          CL_ensureSortCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) sty =
            CL_Except_ok (uOf c))) ==>
    (!(c:num). c < LENGTH rs ==> MEM (uOf c) (MAP (\(x:CL_ConstantVal # (num # CL_Level)). SND (SND x)) R))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `c` mp_tac) >> simp [] >> strip_tac >>
  drule_all blockRec_stage_runs_aux >> strip_tac >>
  `uOf c = SND (SND (EL c R))` by metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ,
    CL_Except_11] >>
  simp [MEM_EL] >> qexists_tac `c` >> simp [EL_MAP]
QED

(* Lean: ConLeche.Model.blockRecElimPin_run  Model_Inductives_BlockRecPreRun.lean:974 *)
Theorem CL_Model_blockRecElimPin_run:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (uOf:num -> CL_Level).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (!(c:num).
       c < LENGTH rs ==>
       (?(fvs:CL_Expr list) (conclE:CL_Expr) (sty:CL_Expr).
          CL_openPisAtFvars (CL_BlockShape_majorIdxAt p c + 1)
            (FST (CL_List_getD rs c (CL_instInhabitedConstantVal, ([], (0, []))))).type
            0 =
            SOME (fvs, conclE) /\
          CL_inferTypeCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) conclE =
            CL_Except_ok sty /\
          CL_ensureSortCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) sty =
            CL_Except_ok (uOf c))) ==>
    (!(psi:CL_Name -> num) (c:num).
       c < LENGTH rs ==> CL_Level_eval psi (uOf c) = CL_Level_eval psi (CL_structElimLevel p.elim p.large))
Proof
  rw [CL_RecStageG_def] >>
  drule CL_Model_blockRecUOf_run >> disch_then drule >>
  disch_then (qspec_then `c` mp_tac) >> simp [] >> strip_tac >>
  fs [CL_RecStage_def, CL_RecFamFacts_def] >>
  irule CL_Level_isEquiv_sound >> first_x_assum irule >> simp []
QED
