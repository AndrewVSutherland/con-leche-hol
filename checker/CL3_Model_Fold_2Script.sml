Theory CL3_Model_Fold_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Name
  CLT_SetTheory_Core CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Kernel_Install_1 CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4
  CL3_Model_Inductives_RunEnv_1 CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3
  CL3_Semantics_Decl_1 CL3_Semantics_DeclRun_1 CL3_Semantics_Inductives_DeclBlock_1
  CL3_Semantics_Inductives_DeclBlock_2 CL3_Verify_BasisBlock_1 CL3_Verify_BasisBlock_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PlainStep  Model_Fold.lean:144 *)
Definition CL_Model_PlainStep_def:
  (CL_Model_PlainStep : CL_Env -> CL_Env -> bool) (env:CL_Env) (env2:CL_Env) <=>
    ?(new:CL_ConstantInfo list).
      env2.consts = new ++ env.consts /\
      env2.tables = env.tables /\
      (!(c:CL_ConstantInfo).
         MEM c new ==>
         CL_ConstantInfo_name c <> CL_natName /\
         CL_ConstantInfo_name c <> CL_natZeroName /\
         CL_ConstantInfo_name c <> CL_natSuccName)
End
