Theory CL3_Model_Inductives_DeclBlock_1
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
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockRecStagedAt  Model_Inductives_DeclBlock.lean:34 *)
Definition CL_Model_BlockRecStagedAt_def:
  (CL_Model_BlockRecStagedAt : 'V CL_SetTheory_ops -> CL_Env -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (env3:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list) <=>
    ?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
      (CL_Model_EnvModel L env3 (FST mp') /\ CL_Model_EnvModelM L env3 (FST mp') (SND mp')) /\
      (!(n:CL_Name). IS_SOME (CL_Env_findQ envC n) ==> FST mp' n = FST mpC n) /\
      (!(n:CL_Name) (c:CL_ConstantInfo). CL_Env_findQ envC n = SOME c ==> CL_Env_findQ env3 n = SOME c) /\
      (!(psi:CL_Name -> num) (dd:num) (e:CL_Expr).
         CL_Verify_ConstsBound envC e ==>
         CL_Verify_denote (FST mp') env3 psi dd e = CL_Verify_denote (FST mpC) envC psi dd e)
End
