Theory CL3_Model_Inductives_BlockRuleParams_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Tower_TowerKit_1 CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Semantics_WellDenoted CL_Model_OpenedCtx_1
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Verify_Denote CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockRuleParams_mkPis_domains[local]:
  !xs ys a b.
    LENGTH xs = LENGTH ys ==>
    CL_Semantics_mkPisAV xs a = CL_Semantics_mkPisAV ys b ==>
    xs = ys
Proof
  rpt strip_tac >>
  qspecl_then [`xs`, `a`] assume_tac CL_Model_stripPisAV_mkPisAV >>
  qspecl_then [`ys`, `b`] assume_tac CL_Model_stripPisAV_mkPisAV >>
  metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ]
QED

(* Lean: ConLeche.Model.blockRulePdomsAV_params  Model_Inductives_BlockRuleParams.lean:41 *)
Theorem CL_Model_blockRulePdomsAV_params:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
             (!(c:num).
                c < LENGTH rs ==>
                CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi1 c =
                  CL_Model_blockRulePdomsAV (FST mpC) envC p rs psi2 c))))
Proof
  rpt strip_tac >>
  `oEL c rs = SOME (EL c rs)` by simp [oEL_EQ_EL] >>
  (qspecl_then [`L`] mp_tac CL_Model_recStage_tyPis >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`p`, `rs`, `FF`] mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`c`, `EL c rs`] mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (fn th =>
     mp_tac (Q.SPEC `psi1` th) >> mp_tac (Q.SPEC `psi2` th)) >>
   rpt strip_tac) >>
  (qspecl_then [`L`] mp_tac CL_Model_blockRecTyAV_params_ext >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`p`, `rs`, `FF`] mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`i`, `r`] mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [`psi1`, `psi2`] mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >>
   disch_then (qspec_then `c` mp_tac) >>
   impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac) >>
  simp [CL_Model_blockRulePdomsAV_def] >> AP_TERM_TAC >>
  qspecl_then [`CL_Model_blockRecRdsAV (FST mpC) envC p rs psi1 c`,
               `CL_Model_blockRecRdsAV (FST mpC) envC p rs psi2 c`,
               `CL_Model_blockRecConclAV (FST mpC) envC p rs psi1 c`,
               `CL_Model_blockRecConclAV (FST mpC) envC p rs psi2 c`]
    mp_tac blockRuleParams_mkPis_domains >>
  impl_tac >- metis_tac [] >> impl_tac >- metis_tac [] >> simp []
QED
