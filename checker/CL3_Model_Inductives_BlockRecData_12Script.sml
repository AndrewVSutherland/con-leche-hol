Theory CL3_Model_Inductives_BlockRecData_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Verify_Denote_VClosed CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CLT_Kernel_Level
  CLT_Model_Currency CLT_Verify_Denote CLT3_Kernel_Error CL_Verify_Shift_1 CL_Verify_Leaves_1
  CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_Verify_Shift CLT_Verify_InferLeaves CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Inductives_BlockStageRec_1
  CL3_Model_Inductives_BlockStageRec_2 CL3_Model_Inductives_BlockStageRec_3
  CL3_Model_Inductives_BlockStageRec_4 CL3_Model_Inductives_BlockStageRec_5
  CL3_Model_Inductives_BlockStageRec_6 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Model_Inductives_BlockRecAssembly_7
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Capstone_1
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1 CL3_Model_Rules_Recompose_1
  CL3_Kernel_TypeChecker_1 CL3_Model_CtxOkKit_1 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecBareModel_run  Model_Inductives_BlockRecData.lean:1403 *)
Theorem CL_Model_blockRecBareModel_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(rc:CL_RecShape). MEM rc p.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          CL_Model_BlockRecLeafOk L envC (FST mpC) rs s eqs ==>
          (?(mpR:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L (CL_consBlockRecsBare p 0 (CL_Model_bareOf rs) envC) (FST mpR) /\
              CL_Model_EnvModelM L (CL_consBlockRecsBare p 0 (CL_Model_bareOf rs) envC) (FST mpR) (SND mpR)) /\
             FST mpR = CL_Model_blockRecAcv (FST mpC) envC rs s eqs)))
Proof
  rpt strip_tac >>
  ‘!r. MEM r rs ==>
       (!psi. CL_Term_Term_Closed (CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi)) /\
       (!psi1 psi2. (!q. MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
          CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi1 =
          CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi2) /\
       (!psi rho. CL_Semantics_WellDenoted L rho
          (CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi))’
    by (qspec_then ‘L’ mp_tac CL_Model_BlockRecLeafOk_stored >> simp[] >>
        disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> simp[] >>
        disch_then drule >> simp[]) >>
  ‘!r. MEM r rs ==> !psi. ?ta.
         CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
         (!rho. CL_Model_WellDenotedTy L rho ta) /\
         !rho. L.Mem (CL_Semantics_interp L rho
                        (CL_Model_blockRecAcv (FST mpC) envC rs s eqs (FST r).name psi))
                     (CL_Semantics_interp L rho ta)’
    by (qspec_then ‘L’ mp_tac CL_Model_hrd_of_pre >> simp[] >>
        disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> simp[] >>
        disch_then (qspecl_then [‘p’,‘rs’,‘FF’,‘CL_Model_blockRecAcv (FST mpC) envC rs s eqs’,
                                 ‘s’,‘CL_Model_blockRecTyAV (FST mpC) envC rs’,‘eqs’] mp_tac) >>
        simp[] >>
        impl_tac
        >- (rpt strip_tac >>
            qspec_then ‘L’ mp_tac CL_Model_recStage_tyPis >> simp[] >>
            disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> simp[] >>
            disch_then drule >> disch_then drule >>
            disch_then (qspec_then ‘psi’ strip_assume_tac) >> simp[]) >>
        impl_tac
        >- (rpt strip_tac >> irule CL_Model_blockRecAcv_at >> simp[]) >>
        impl_tac >- fs[CL_Model_BlockRecLeafOk_def] >>
        simp[]) >>
  qspec_then ‘L’ mp_tac CL_Model_envModelM_consBlockRecsBare >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [‘p’, ‘CL_Model_blockRecAcv (FST mpC) envC rs s eqs’, ‘0’,
                           ‘CL_Model_bareOf rs’, ‘envC’, ‘mpC’] mp_tac) >>
  impl_tac >- simp[] >>
  impl_tac >- simp[CL_Model_bareOf_map_name] >>
  impl_tac >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS] >> metis_tac[CL_recStage_cvFacts]) >>
  impl_tac >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS] >> metis_tac[CL_recStage_names]) >>
  impl_tac >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS] >> metis_tac[CL_recStage_opName]) >>
  impl_tac
  >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS] >> gen_tac >> strip_tac >>
      drule_all CL_recStage_facts >> strip_tac >> simp[] >>
      irule CL_litShapeAt_of_reservedRec >> metis_tac[CL_recStage_reserved]) >>
  impl_tac
  >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      drule_all CL_recStage_bareCons_envWF >> simp[]) >>
  impl_tac
  >- (rpt strip_tac >> irule CL_Model_blockRecAcv_of_notin >> rpt strip_tac >>
      first_x_assum (qspec_then ‘(FST r, FST (SND (SND r)))’ mp_tac) >>
      simp[CL_Model_bareOf_def, MEM_MAP] >> metis_tac[]) >>
  impl_tac >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS]) >>
  impl_tac
  >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      first_x_assum drule >> strip_tac >> first_x_assum irule >> simp[]) >>
  impl_tac >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS]) >>
  impl_tac >- (simp[CL_Model_bareOf_def, MEM_MAP, PULL_EXISTS]) >>
  simp[]
QED

(* Lean: ConLeche.Model.blockRuleRhs_reads  Model_Inductives_BlockRecData.lean:1442 *)
Theorem CL_Model_blockRuleRhs_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envR:CL_Env) (mpR:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envR (FST mpR) /\ CL_Model_EnvModelM L envR (FST mpR) (SND mpR) ==>
       (!(FF:num) (out:CL_Expr) (tyR:CL_Expr).
          ~CL_Expr_hasFvar out ==>
          CL_Expr_looseBVarsBounded 0 out ==>
          CL_inferTypeCore CL_CheckMode_verified F envR FF 0 out = CL_Except_ok tyR ==>
          (!(psi:CL_Name -> num).
             ?(Ra:CL_Term_Term).
               CL_Verify_denote (FST mpR) envR psi 0 out = SOME Ra /\
               (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho Ra))))
Proof
  rpt strip_tac >>
  ‘CL_Expr_WScoped 0 out’ by simp[CL_Expr_WScoped_of_not_hasFvar] >>
  ‘CL_Expr_fvarLeaves out = []’ by simp[CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  ‘CL_Expr_LeavesBounded out’ by simp[CL_Expr_LeavesBounded_def] >>
  ‘CL_Model_Rules_RulesInputs L envR (FST mpR) psi’
    by metis_tac[CL_Model_Rules_RulesInputs_ofSem] >>
  ‘?Ra. CL_Verify_denote (FST mpR) envR psi 0 out = SOME Ra’
    by metis_tac[CL_Model_acceptedReads_of] >>
  ‘CL_Model_CtxOk L envR (FST mpR) psi 0 [] out’ by metis_tac[CL_Model_CtxOk_nil] >>
  ‘CL_Model_InferReads L envR (FST mpR) psi FF’ by metis_tac[CL_Model_inferReads_of] >>
  ‘CL_Model_InferClaim L envR (FST mpR) psi FF’ by metis_tac[CL_Model_Rules_checkSoundAt] >>
  ‘?ta. CL_Verify_denote (FST mpR) envR psi 0 tyR = SOME ta’
    by (fs[CL_Model_InferReads_def] >> first_x_assum irule >> metis_tac[]) >>
  qexists_tac ‘Ra’ >> simp[] >>
  fs[CL_Model_InferClaim_def] >>
  first_x_assum (qspecl_then [‘0’,‘out’,‘tyR’,‘[]’] mp_tac) >> simp[] >>
  strip_tac >> gen_tac >> first_x_assum irule >>
  irule CL_Semantics_Sat_nil >> simp[]
QED
