Theory CL3_Model_Fold_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT3_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL3_Semantics_DeclRun_1 CL3_Semantics_Bridge_Sound_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_RunEnv_1
  CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Fold_1 CL3_Model_Fold_2 CL3_Model_Fold_3
  CL3_Model_Fold_4 CL3_Model_Fold_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.declStep_preserves  Model_Fold.lean:483 *)
Theorem CL_Model_declStep_preserves:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_NatFacts env ==>
       CL_Semantics_DeclRun FF (CL_Semantics_DeclIndRunDispatchK FF env) env d env2 ==>
       CL_Model_EnvModelOk L env2)
Proof
  rpt strip_tac >>
  drule_all CL_Model_declStep_agrees >>
  rw [CL_Model_CoveredRel_def, CL_Model_EnvModelOk_def] >>
  qexists_tac `mp'` >> simp []
QED
