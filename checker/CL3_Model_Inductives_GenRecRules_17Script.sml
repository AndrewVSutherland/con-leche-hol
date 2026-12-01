Theory CL3_Model_Inductives_GenRecRules_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4
  CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_13
  CL3_Model_Inductives_GenRecRules_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.stripLams_length'  Model_Inductives_GenRecRules.lean:1034 *)
Theorem CL_Model_stripLams_length':
  !(n:num) (e:CL_Expr) (bs:CL_Expr list) (b:CL_Expr). CL_Expr_stripLams n e = SOME (bs, b) ==> LENGTH bs = n
Proof
  Induct >> Cases_on `e` >> rpt gen_tac >>
  simp[CL_Expr_stripLams_def] >> strip_tac >>
  gvs[OPTION_MAP_EQ_SOME, pairTheory.EXISTS_PROD] >>
  Cases_on `x` >> gvs[] >> res_tac
QED

(* Lean: ConLeche.Model.openLamsM_constsBound  Model_Inductives_GenRecRules.lean:1054 *)
Theorem CL_Model_openLamsM_constsBound:
  !(env:CL_Env) (n:num) (e:CL_Expr) (j:num) (rbs:CL_Expr list) (bs:CL_Expr list) (b:CL_Expr) (r:CL_Expr).
    CL_Expr_stripLams n e = SOME (rbs, b) ==>
    (!(q:CL_Expr). MEM q rbs ==> CL_Verify_ConstsBound env q) ==>
    CL_Model_openLamsM n e j = SOME (bs, r) ==>
    (!(q:CL_Expr). MEM q bs ==> CL_Verify_ConstsBound env q)
Proof
  gen_tac >> Induct >- simp[CL_Model_openLamsM_def] >>
  Cases_on `e` >> simp[CL_Expr_stripLams_def, CL_Model_openLamsM_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  gvs[OPTION_MAP_EQ_SOME, pairTheory.EXISTS_PROD] >>
  PairCases_on `x` >> PairCases_on `oo` >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  rename [`CL_Expr_stripLams n body = SOME (p1, b)`, `CL_Verify_ConstsBound env dom`] >>
  `IS_SOME (CL_Expr_stripLams n (CL_Expr_instantiate1 body (CL_Expr_fvar j dom) 0))`
    by (irule CL_Expr_stripLams_instantiate1_isSome >> simp[]) >>
  gvs[IS_SOME_EXISTS] >> rename [`CL_Expr_stripLams n (CL_Expr_instantiate1 _ _ _) = SOME pp`] >>
  PairCases_on `pp` >>
  drule_all CL_Expr_stripLams_instantiate1_eq >> strip_tac >>
  last_x_assum (qspecl_then [`CL_Expr_instantiate1 body (CL_Expr_fvar j dom) 0`, `j + 1`, `pp0`, `oo0`, `pp1`, `oo1`] mp_tac) >>
  simp[] >> disch_then match_mp_tac >>
  rpt strip_tac >> gvs[MEM_EL] >>
  `LENGTH p1 = n /\ LENGTH pp0 = n` by metis_tac[CL_Model_stripLams_length'] >>
  first_x_assum (qspecl_then [`n'`, `EL n' p1`, `EL n' pp0`] mp_tac) >>
  simp[listTheory.oEL_EQ_EL] >> strip_tac >> gvs[] >>
  irule CL_Verify_ConstsBound_instantiate1 >>
  simp[CL_Verify_ConstsBound_def] >> metis_tac[]
QED

Theorem FIND_APPEND_SOME_local[local]:
  !l1 l2 P (x:'a). FIND P l1 = SOME x ==> FIND P (l1 ++ l2) = SOME x
Proof
  Induct >> simp[FIND_thm] >> rw[]
QED

(* Lean: ConLeche.Model.find?_range_extend  Model_Inductives_GenRecRules.lean:1102 *)
Theorem CL_Model_findQ_range_extend:
  !(q:num -> bool) (n:num) (m:num) (r0:num).
    n <= m ==> FIND q (COUNT_LIST n) = SOME r0 ==> FIND q (COUNT_LIST m) = SOME r0
Proof
  rpt strip_tac >> `?k. m = n + k` by (qexists_tac `m - n` >> simp[]) >>
  rw[rich_listTheory.COUNT_LIST_ADD] >> irule FIND_APPEND_SOME_local >> simp[]
QED
