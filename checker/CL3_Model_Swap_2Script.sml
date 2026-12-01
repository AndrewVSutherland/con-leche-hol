Theory CL3_Model_Swap_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_SetTheory_Core CLT_Verify_Denote_Pinned CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_Extend_Recs_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Swap_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_swap  Model_Swap.lean:144 *)
Theorem CL_Model_denote_swap:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env0:CL_Env) (env3:CL_Env).
    CL_SwapCongr env0 env3 ==>
    (!(phi:CL_Name -> num) (d:num) (e:CL_Expr).
       CL_Verify_denote acval env0 phi d e = CL_Verify_denote acval env3 phi d e)
Proof
  rpt strip_tac >>
  drule CL_SwapCongr_projEq >> strip_tac >>
  irule CL_Model_denote_env_ext >> fs [CL_SwapCongr_def]
QED
