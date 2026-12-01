Theory CL3_Model_BasisAtBlock_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_BasisAtBlock_1 CL3_Model_BasisAtBlock_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctorLook_congr  Model_BasisAtBlock.lean:265 *)
Theorem CL_Model_ctorLook_congr:
  !(env:CL_Env) (env':CL_Env) (CC:CL_Name).
    (!(n:CL_Name).
       ?(c:CL_ConstantInfo) (c':CL_ConstantInfo).
         CL_Env_findQ env n = NONE /\ CL_Env_findQ env' n = NONE \/
         CL_Env_findQ env n = SOME c /\
         CL_Env_findQ env' n = SOME c' /\
         CL_Model_ctorEntry CC c' = CL_Model_ctorEntry CC c) ==>
    (!(n:CL_Name). CL_Model_ctorLook (CL_Env_findQ env') CC n = CL_Model_ctorLook (CL_Env_findQ env) CC n)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  first_x_assum (qspec_then `n` strip_assume_tac) >>
  simp [CL_Model_ctorLook_def]
QED
