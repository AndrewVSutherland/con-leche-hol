Theory CL3_Model_Inductives_LfpCover_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Basis_Names CLT_SetTheory_Core CL_Kernel_Name_1
  CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3
  CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.contCover_of  Model_Inductives_LfpCover.lean:24 *)
Theorem CL_Model_contCover_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_LfpCover L env (SND mp) ctx.names ==>
          (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
          CL_Model_ContCover L env (SND mp) ctx))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >> gen_tac >> disch_tac >> disch_tac
  >> `!CC. CL_nestContainer ctx CC =
           CL_nestContainer (CL_Model_envCtx env) CC` by
       (irule CL_Model_nestContainer_ctx >> simp [])
  >> fs [CL_Model_ContCover_def, CL_Model_ContBlockOk_def,
         CL_Model_LfpCover_def]
  >> rpt strip_tac
  >> `CL_Model_LfpOwn env D` by metis_tac []
  >> fs [CL_Model_LfpOwn_def]
  >> metis_tac []
QED
