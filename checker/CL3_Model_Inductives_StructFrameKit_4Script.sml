Theory CL3_Model_Inductives_StructFrameKit_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CL3_Model_Capstone_1 CL3_Model_Tiers_1
  CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1 CL3_Model_Rules_Recompose_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.claimsAt_of  Model_Inductives_StructFrameKit.lean:652 *)
Theorem CL_Model_claimsAt_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num) (FF:num). CL_Model_ClaimsAt L env (FST mp) phi FF))
Proof
  rpt strip_tac >>
  `CL_Model_Rules_RulesInputs L env (FST mp) phi` by
    metis_tac[CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Model_WhnfCoreClaim L env (FST mp) phi FF /\
   CL_Model_WhnfClaim L env (FST mp) phi FF /\
   CL_Model_DefEqClaim L env (FST mp) phi FF /\
   CL_Model_InferClaim L env (FST mp) phi FF` by
    metis_tac[CL_Model_Rules_checkSoundAt] >>
  `CL_Model_InferReads L env (FST mp) phi FF` by
    metis_tac[CL_Model_inferReads_of] >>
  simp[CL_Model_ClaimsAt_def] >>
  metis_tac[CL_Model_sortSemAt_of_claims]
QED
