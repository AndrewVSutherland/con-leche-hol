Theory CL3_Model_Inductives_BlockAssembly_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_WellDenoted CLT_Kernel_Expr CLT_Semantics_Tower_TowerKit CLT_Kernel_Level
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FormerData.congr_sort  Model_Inductives_BlockAssembly.lean:47 *)
Theorem CL_Model_FormerData_congr_sort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvT:CL_ConstantVal) (nP:num) (s:CL_Level) (s':CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerData L env m cvT nP s pps ==>
          (!(psi:CL_Name -> num). CL_Level_eval psi s = CL_Level_eval psi s') ==>
          CL_Model_FormerData L env m cvT nP s' pps))
Proof
  rpt strip_tac >> REWRITE_TAC [CL_Model_FormerData_def] >>
  qpat_x_assum `!psi. CL_Level_eval psi s = CL_Level_eval psi s'`
    (fn th => REWRITE_TAC [GSYM th]) >>
  fs [CL_Model_FormerData_def]
QED
