Theory CL3_Verify_Cached_SimCEff_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Cached_StateC CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Kernel_Level CLT_Kernel_ExprOps CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
  CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
  CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13
  CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16
  CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ruleBodyAtM_spec  Verify_Cached_SimCEff.lean:509 *)
Theorem CL_Cached_ruleBodyAtM_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(cI:CL_Name) (jI:CL_Name) (c:CL_Name) (j:CL_Name) (us:CL_Level list).
       IS_SOME (CL_Cached_ruleBodyOf env c j us) ==>
       CL_Triple_CheckCM (CL_Cached_ruleBodyAtM (CL_mkFEnv env) cI jI c j us)
         (\(s:CL_Cached_CState). s = s0)
         (\(t:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ SOME t = CL_Cached_ruleBodyOf env c j us))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_ruleBodyOf_def,
        CL_Cached_findRule_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_Env_findQ env c` >> simp [] >>
  Cases_on `x` >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> rpt strip_tac >>
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
                      CL_Cached_ruleBodyAtM_spec_of_find]
QED
