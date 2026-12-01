Theory CL3_Model_Inductives_GenRecRules_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT_Kernel_Name
  CLT_Kernel_Env CLT_Kernel_ExprOps CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.classGenRule_open  Model_Inductives_GenRecRules.lean:387 *)
Theorem CL_Model_classGenRule_open:
  !(g:CL_ClassGen) (recOf:num -> CL_Name option) (rlvls:CL_Level list) (c:num) (x:CL_ClassCtor) (gen:CL_Expr).
    CL_classGenRule g recOf rlvls c x = SOME gen ==>
    (?(fvs:CL_Expr list) (res:CL_Expr). CL_openPisAtFvars x.nF x.tyD (LENGTH g.pre) = SOME (fvs, res))
Proof
  rpt gen_tac >>
  Cases_on `CL_openPisAtFvars x.nF x.tyD (LENGTH g.pre)`
  >- (simp [CL_classGenRule_def, pair_CASE_def] >> CASE_TAC >> simp []) >>
  disch_tac >> rename1 `?fvs res. SOME p = SOME (fvs,res)` >>
  qexistsl_tac [`FST p`, `SND p`] >> simp []
QED
