Theory CL3_Kernel_Env_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instInhabitedConstantInfo  Kernel_Env.lean:314 *)
Definition CL_instInhabitedConstantInfo_def:
  (CL_instInhabitedConstantInfo : CL_ConstantInfo) = CL_ConstantInfo_axiomInfo CL_instInhabitedConstantVal
End

(* Lean: ConLeche.instInhabitedDeclaration  Kernel_Env.lean:370 *)
Definition CL_instInhabitedDeclaration_def:
  (CL_instInhabitedDeclaration : CL_Declaration) = CL_Declaration_axiomDecl CL_instInhabitedConstantVal
End

(* Lean: ConLeche.instInhabitedEnv  Kernel_Env.lean:467 *)
Definition CL_instInhabitedEnv_def:
  (CL_instInhabitedEnv : CL_Env) = <| consts := [] ; tables := [] |>
End
