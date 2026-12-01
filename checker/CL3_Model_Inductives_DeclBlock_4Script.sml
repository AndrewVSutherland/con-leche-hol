Theory CL3_Model_Inductives_DeclBlock_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_EnvWF CLT3_Kernel_Inductives_RecCheck CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageTables_1 CL3_Model_Inductives_BlockStageTables_2
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Kernel_Inductives_BlockTail_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockOverEnv  Model_Inductives_DeclBlock.lean:96 *)
Definition CL_Model_BlockOverEnv_def:
  (CL_Model_BlockOverEnv : CL_Env -> CL_Name list -> bool) (envC:CL_Env) (names:CL_Name list) <=>
    ?(env0:CL_Env).
      CL_EnvWF env0 /\
      (!(n:CL_Name). MEM n names ==> CL_Env_findQ env0 n = NONE) /\
      (!(n:CL_Name) (ci:CL_ConstantInfo).
         CL_Env_findQ envC n = SOME ci ==>
         CL_Env_findQ env0 n = SOME ci \/
         (?(cv:CL_ConstantVal) (caps:CL_IndCaps). ci = CL_ConstantInfo_indInfo cv caps) \/
         (?(cv:CL_ConstantVal) (nP:num) (nF:num) (iT:CL_Name) (bs:CL_Expr list) (body:CL_Expr) (us:CL_Level list) (m:CL_Name).
            ci = CL_ConstantInfo_ctorInfo cv nP nF iT /\
            CL_Expr_stripPis (nP + nF) cv.type = SOME (bs, body) /\
            CL_Expr_getAppFn body = CL_Expr_const m us /\
            MEM m names))
End
