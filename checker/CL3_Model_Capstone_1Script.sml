Theory CL3_Model_Capstone_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Rules_Inputs CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core
  CL3_Model_NatStep_1 CL3_Model_NatStep_2 CL3_Model_NatStep_3 CL3_Model_NatStep_4 CL3_Model_Rules_Inputs_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.RulesInputs.ofSem  Model_Capstone.lean:149 *)
Theorem CL_Model_Rules_RulesInputs_ofSem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num). CL_Model_Rules_RulesInputs L env (FST mp) phi))
Proof
  rpt strip_tac >>
  metis_tac [CL_Model_Rules_RulesInputs_ofEnvModelM,
             CL_Model_natSuccRow_of, CL_Model_natOpRow_of, CL_Model_natOpHead_of]
QED
