Theory CL3_Model_Inductives_SumKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_Verify_Denote_Lemmas CLT_Verify_Denote
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.DenoteSpine.unique  Model_Inductives_SumKit.lean:39 *)
Theorem CL_Model_DenoteSpine_unique:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list) (vs':CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    CL_Verify_DenoteSpine acval env phi d ass vs' ==>
    vs = vs'
Proof
  rpt gen_tac >> qid_spec_tac ‘vs'’ >> qid_spec_tac ‘vs’ >>
  Induct_on ‘ass’ >>
  rpt gen_tac >>
  disch_then (strip_assume_tac o
    SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
  disch_then (strip_assume_tac o
    SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
  gvs [] >> metis_tac [SOME_11]
QED
