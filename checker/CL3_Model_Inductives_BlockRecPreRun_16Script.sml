Theory CL3_Model_Inductives_BlockRecPreRun_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat CLT_Kernel_Env
  CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecConcl_univ  Model_Inductives_BlockRecPreRun.lean:1492 *)
Theorem CL_Model_blockRecConcl_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL c rs = SOME r ==>
             (!(psi:CL_Name -> num) (fvs:CL_Expr list) (conclE:CL_Expr) (sty:CL_Expr) (u:CL_Level).
                CL_openPisAtFvars (CL_BlockShape_majorIdxAt p c + 1) (FST r).type 0 = SOME (fvs, conclE) ==>
                CL_inferTypeCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) conclE =
                  CL_Except_ok sty ==>
                CL_ensureSortCore CL_CheckMode_verified F envC FF (CL_BlockShape_majorIdxAt p c + 1) sty =
                  CL_Except_ok u ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi c)) rho ==>
                   L.Mem (CL_Semantics_interp L rho (CL_Model_blockRecConclAV (FST mpC) envC p rs psi c))
                     (CL_SetTheory_univ L (CL_Level_eval psi u)))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt strip_tac >>
  ‘CL_Expr_WScoped 0 (FST r).type /\ CL_Expr_looseBVarsBounded 0 (FST r).type’
    by metis_tac[CL_Model_recStage_tyClosed] >>
  qspecl_then [‘L’] mp_tac CL_Model_recStage_tyPis >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘p’,‘rs’,‘FF’] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘c’,‘r’] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspec_then ‘psi’ strip_assume_tac) >>
  gvs[] >>
  qspecl_then [‘L’] mp_tac CL_Model_piConcl_univ >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘FF’,‘psi’,‘CL_BlockShape_majorIdxAt p c + 1’,‘(FST r).type’,
    ‘CL_Semantics_mkPisAV (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi c) (CL_Model_blockRecConclAV (FST mpC) envC p rs psi c)’,
    ‘CL_Model_blockRecRdsAV (FST mpC) envC p rs psi c’,
    ‘CL_Model_blockRecConclAV (FST mpC) envC p rs psi c’,‘fvs’,‘concl’,‘sty’,‘u’] mp_tac) >>
  simp[] >> metis_tac[]
QED
