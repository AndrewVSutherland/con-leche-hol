Theory CL3_Verify_Denote_EnvExt_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Name CLT_Verify_Denote
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.levelParamsAt_ext  Verify_Denote_EnvExt.lean:19 *)
Theorem CL_Verify_levelParamsAt_ext:
  !(env1:CL_Env) (env2:CL_Env) (n:CL_Name).
    OPTION_MAP (\(ci:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal ci).levelParams) (CL_Env_findQ env1 n) =
      OPTION_MAP (\(ci:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal ci).levelParams)
        (CL_Env_findQ env2 n) ==>
    CL_Verify_levelParamsAt env1 n = CL_Verify_levelParamsAt env2 n
Proof
  rpt gen_tac >>
  Cases_on ‘CL_Env_findQ env1 n’ >> Cases_on ‘CL_Env_findQ env2 n’ >>
  simp [CL_Verify_levelParamsAt_def]
QED
