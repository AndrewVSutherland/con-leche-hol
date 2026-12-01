Theory CL3_Model_Fold_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Name CLT_SetTheory_Core CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_RunEnv_1
  CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3 CL3_Model_Fold_1 CL3_Model_Fold_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PlainStep.close  Model_Fold.lean:150 *)
Theorem CL_Model_PlainStep_close:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_PlainStep env env2 ==>
       CL_Model_CoverStep L env mp env2 ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_NatFacts env ==>
       CL_Model_CoveredRel L env mp env2 (\(x:CL_Name -> (CL_Name -> num) -> CL_Term_Term). T) /\
       CL_Model_NatFacts env2)
Proof
  rpt strip_tac
  >- metis_tac [CL_Model_CoverTo_covered]
  >> fs [CL_Model_PlainStep_def]
  >> metis_tac [CL_Model_NatFacts_append]
QED

(* Lean: ConLeche.Model.PlainStep.closeLeaf  Model_Fold.lean:157 *)
Theorem CL_Model_PlainStep_closeLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(n:CL_Name) (P:bool).
          CL_Model_PlainStep env env2 ==>
          CL_Model_CoverStepLeaf L env mp env2 n P ==>
          CL_Model_LfpCover L env (SND mp) [] ==>
          CL_Model_NatFacts env ==>
          CL_Model_CoveredRel L env mp env2
            (\(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
               P ==> acval n = (\(x:CL_Name -> num). CL_Term_Term_prf)) /\
          CL_Model_NatFacts env2))
Proof
  rpt strip_tac
  >- metis_tac [CL_Model_CoverStepLeaf_covered]
  >> fs [CL_Model_PlainStep_def]
  >> metis_tac [CL_Model_NatFacts_append]
QED
