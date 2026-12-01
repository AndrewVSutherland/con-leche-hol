Theory CL3_Model_Inductives_BlockRecData_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_Kernel_CoreDefs
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Model_Env_Laws
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_DeclNative_1 CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
  CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.recStage_rulesLen  Model_Inductives_BlockRecData.lean:1116 *)
Theorem CL_Model_recStage_rulesLen:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL c rs = SOME r ==> LENGTH (FST (SND r)) = LENGTH (SND (SND (SND r))))
Proof
  rw [CL_RecStageG_def] >> drule CL_RecStage_rulesLen >> disch_then drule >> simp []
QED

(* Lean: ConLeche.Model.spineFit_blockRulePdomsAV  Model_Inductives_BlockRecData.lean:1189 *)
Theorem CL_Model_spineFit_blockRulePdomsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL c rs = SOME r ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (ws:CL_Term_Term list) (rest:CL_Term_Term) (TVa:CL_Term_Term).
             CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME TVa ==>
             LENGTH ws = CL_BlockShape_majorIdxAt p c + 1 ==>
             CL_Model_TeleFitPA L rho TVa ws rest ==>
             CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi c)
               (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p c) ws)))))
Proof
  rpt strip_tac >>
  simp [CL_Model_blockRulePdomsAV_def, MAP_TAKE] >>
  drule CL_Model_spineFit_take >> disch_then irule >>
  conj_tac
  >- (drule CL_Model_recStage_tyPis >>
      disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> simp [] >>
      disch_then drule >> disch_then drule >>
      disch_then (qspec_then `psi` strip_assume_tac) >>
      drule CL_Model_blockRecHrPle >>
      disch_then (qspec_then `c` mp_tac) >>
      gvs [oEL_THM])
  >- (drule CL_Model_spineFit_blockRecTy >>
      disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> simp [] >>
      disch_then drule >> disch_then drule >>
      disch_then irule >> metis_tac [])
QED

(* Lean: ConLeche.Model.spineFit_blockRulePdomsAV_app  Model_Inductives_BlockRecData.lean:1210 *)
Theorem CL_Model_spineFit_blockRulePdomsAV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL c rs = SOME r ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:CL_Term_Term list) (maj:CL_Term_Term) (rest:CL_Term_Term) (TVa:CL_Term_Term).
             CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME TVa ==>
             LENGTH xs = CL_BlockShape_majorIdxAt p c ==>
             CL_Model_TeleFitPA L rho TVa (xs ++ [maj]) rest ==>
             CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi c)
               (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p c) xs)))))
Proof
  rpt strip_tac >>
  drule CL_Model_spineFit_blockRulePdomsAV >>
  disch_then (qspecl_then [`envC`, `p`, `rs`, `FF`, `mpC`] mp_tac) >> simp [] >>
  disch_then drule >>
  disch_then (qspecl_then [`psi`, `rho`, `xs ++ [maj]`, `rest`, `TVa`] mp_tac) >>
  simp [] >>
  drule CL_Model_blockRecHrPle >>
  disch_then (qspec_then `c` mp_tac) >>
  gvs [oEL_THM] >> strip_tac >>
  simp [TAKE_APPEND1]
QED
