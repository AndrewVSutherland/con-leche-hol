Theory CL3_Verify_Driver_Reach_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Env CL3_Kernel_Install_1 CL3_Kernel_Env_1 CL3_Kernel_Env_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Driver.mem_streamEnv_consts  Verify_Driver_Reach.lean:598 *)
Theorem CL_Driver_mem_streamEnv_consts:
  !(ci:CL_ConstantInfo) (ds:CL_Declaration list) (env:CL_Env).
    MEM ci (CL_streamEnv ds env).consts <=>
      (?(d:CL_Declaration). MEM d ds /\ MEM ci (CL_declConstants d)) \/ MEM ci env.consts
Proof
  gen_tac >> Induct_on `ds`
  >- simp [CL_streamEnv_def] >>
  PURE_REWRITE_TAC [CL_streamEnv_def, FOLDL] >>
  PURE_REWRITE_TAC [GSYM CL_streamEnv_def] >>
  simp [CL_Env_pushDelta_def, MEM_APPEND, MEM_REVERSE] >>
  metis_tac []
QED
