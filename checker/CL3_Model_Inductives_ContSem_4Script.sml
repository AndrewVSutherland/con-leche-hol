Theory CL3_Model_Inductives_ContSem_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_ExprOps CLT_Verify_Denote
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfp_namesLen  Model_Inductives_ContSem.lean:132 *)
Theorem CL_Model_lfp_namesLen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum). MEM D (SND mp) ==> LENGTH D.names = D.k))
Proof
  rpt strip_tac >>
  fs [CL_Model_EnvModelM_def] >>
  qpat_x_assum `!B. MEM B _ ==> _` (qspec_then `D` mp_tac) >>
  simp [CL_Model_LfpCtorReads_def]
QED
