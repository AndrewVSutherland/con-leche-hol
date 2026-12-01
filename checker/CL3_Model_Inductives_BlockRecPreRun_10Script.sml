Theory CL3_Model_Inductives_BlockRecPreRun_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Prelude
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CLT_Model_Currency CLT_Verify_Denote CLT_Verify_Denote_VClosed
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRulePdomsAV_graded  Model_Inductives_BlockRecPreRun.lean:794 *)
Theorem CL_Model_blockRulePdomsAV_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi:CL_Name -> num) (l:num).
             l < CL_BlockShape_rulePrefixAt p i ==>
             (!(rho:num -> 'V) (ys:'V list).
                CL_Semantics_SpineFit L rho (TAKE l (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi i))
                  ys ==>
                CL_Model_WellDenotedTy L (CL_Semantics_consList ys rho)
                  (CL_List_getD (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi i) l
                     CL_Term_instInhabitedTerm)))))
Proof
  rpt strip_tac >>
  `i < LENGTH rs` by fs [oEL_EQ_EL] >>
  drule CL_Model_blockRecHrPle >>
  disch_then (qspec_then `i` mp_tac) >> simp [] >> strip_tac >>
  drule_all CL_Model_recStage_tyPis >>
  disch_then (qspec_then `psi` strip_assume_tac) >>
  fs [CL_Model_blockRulePdomsAV_def] >>
  qpat_x_assum `LENGTH (CL_Model_blockRecRdsAV _ _ _ _ _ _) = _` (fn len =>
  qpat_x_assum `CL_BlockShape_rulePrefixAt p i <= CL_BlockShape_majorIdxAt p i` (fn le =>
  qpat_assum `CL_Model_blockRecTyAV _ _ _ _ _ = CL_Semantics_mkPisAV _ _` (fn mk =>
  qpat_x_assum `CL_SetTheory L` (fn st =>
    let
      val (ds, cc) = (rand (rator (rand (concl mk))), rand (rand (concl mk)))
      val rp = rand (rator (concl le))
      val bounded = REWRITE_RULE [GSYM len] (MATCH_MP
        (numLib.DECIDE ``!a b:num. a <= b ==> a <= b + 1``) le)
    in
      mp_tac (MP (SPECL [ds, cc, rp]
        (MATCH_MP CL_Model_prefixDoms_graded_of_tower st)) bounded)
    end)))) >>
  impl_tac >- metis_tac [] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRulePdomsAV_bounded  Model_Inductives_BlockRecPreRun.lean:809 *)
Theorem CL_Model_blockRulePdomsAV_bounded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi:CL_Name -> num) (l:num).
             l < LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi i) ==>
             CL_Term_Term_bvarsBelow l
               (CL_List_getD (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi i) l
                  CL_Term_instInhabitedTerm))))
Proof
  rpt strip_tac >>
  drule_all CL_Model_recStage_tyBounds >>
  disch_then (qspec_then `psi` strip_assume_tac) >>
  fs [CL_Model_blockRulePdomsAV_def] >>
  qmatch_asmsub_abbrev_tac `l < LENGTH (TAKE k ds)` >>
  `oEL l (TAKE k ds) = SOME (EL l (TAKE k ds))` by simp [oEL_EQ_EL] >>
  drule oEL_TAKE_E >> strip_tac >>
  `l < LENGTH ds` by fs [oEL_EQ_EL] >>
  qpat_x_assum `!j. j < LENGTH ds ==> _` (qspec_then `l` mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.blockRecPdomsK_run  Model_Inductives_BlockRecPreRun.lean:840 *)
Theorem CL_Model_blockRecPdomsK_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi:CL_Name -> num) (KK:num).
             CL_Model_blockRecPdomsK KK (FST mpC) envC p rs psi i =
               CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi i)))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn st =>
  qpat_x_assum `CL_Model_EnvModel L _ _` (fn em =>
  qpat_x_assum `CL_Model_EnvModelM L _ _ _` (fn emm =>
  qpat_x_assum `CL_RecStageG CL_CheckMode_verified _ _ _ _` (fn stage =>
  qpat_x_assum `oEL i rs = SOME r` (fn lookup =>
    let
      val env = rand (rator (concl em))
      val model = rand (rand (concl emm))
      val models = CONJ em emm
      val bounds = MP (Q.SPECL [`^env`, `p`, `rs`, `FF`, `^model`]
          (MATCH_MP CL_Model_blockRulePdomsAV_bounded st)) models
      val at_rule = MP (Q.SPECL [`i`, `r`] (MP bounds stage)) lookup
      val eq = MP (SPECL [env, model]
          (MATCH_MP CL_Model_blockRecPdomsK_eq st)) models
    in
      ACCEPT_TAC (MP (Q.SPECL [`KK`, `p`, `rs`, `psi`, `i`] eq)
          (Q.SPEC `psi` at_rule))
    end)))))
QED
