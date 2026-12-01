Theory CL3_Model_Inductives_GenRecParams_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT_Kernel_Env
  CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Model_Inductives_GenRecParams_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ClassGen_pre_param  Model_Inductives_GenRecParams.lean:107 *)
Theorem CL_Model_ClassGen_pre_param:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(i:num) (x:CL_Expr). oEL i g.params = SOME x ==> oEL i g.pre = SOME (CL_ClassGen_binder g x))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  ‘CL_ClassGen_prefixBinders g = SOME g.pre’ by
    fs [CL_ClassGenScoped_def] >>
  qpat_x_assum ‘CL_ClassGenScoped g’ kall_tac >>
  qpat_x_assum ‘CL_ClassGen_prefixBinders g = SOME g.pre’ mp_tac >>
  simp [CL_ClassGen_prefixBinders_def] >>
  BasicProvers.PURE_TOP_CASE_TAC >> simp [] >> disch_then (SUBST1_TAC o SYM) >>
  fs [oEL_EQ_EL, EL_APPEND, EL_MAP] >> decide_tac
QED
