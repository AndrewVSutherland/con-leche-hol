Theory CL3_Model_Inductives_GenRecRules_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Model_Inductives_ClassGenStep_1 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.readOpenedDoms_below'  Model_Inductives_GenRecRules.lean:463 *)
Theorem CL_Model_readOpenedDoms_below':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (d:num) (fvs:CL_Expr list).
          (!(k:num) (x:CL_Expr).
             oEL k fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty)) ==>
          0 < d ==>
          CL_Semantics_DomsBelow d (CL_Model_readOpenedDoms m env phi d fvs)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  Induct_on ‘fvs’ >>
  simp [CL_Model_readOpenedDoms_def, CL_Semantics_DomsBelow_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  first_assum (qspecl_then [‘0’, ‘h’] mp_tac) >>
  simp_tac (srw_ss()) [oEL_def] >> strip_tac >>
  conj_tac
  >- (gvs [CL_Expr_fvarTypeD_def] >>
      qspec_then ‘L’ mp_tac CL_Model_readD_below' >> simp [] >>
      disch_then (qspecl_then [‘env’, ‘m’] mp_tac) >> simp []) >>
  first_x_assum irule >> simp [] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [‘k + 1’, ‘x’] mp_tac) >>
  simp [oEL_def]
QED

(* Lean: ConLeche.Model.genRb0_below  Model_Inductives_GenRecRules.lean:476 *)
Theorem CL_Model_genRb0_below:
  !(nPre:num) (minPos:num) (nF:num) (nIh:num).
    0 < nPre ==> CL_Term_Term_bvarsBelow (nPre + nF + nIh) (CL_Model_genRb0 nPre minPos nF nIh)
Proof
  rpt strip_tac >> simp [CL_Model_genRb0_def] >>
  irule CL_Semantics_VExprAux_bvarsBelow_mkAppN >>
  simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_prefVarsAV_def, MEM_MAP, MEM_COUNT_LIST] >>
  rpt strip_tac >> gvs [CL_Term_Term_bvarsBelow_def]
QED
