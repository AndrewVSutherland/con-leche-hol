Theory CL3_Model_Inductives_ContInst_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_ExprOps CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CLT_Verify_Shift
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_Inductives_HoleBack_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.replaceFVars_mkAppN  Model_Inductives_ContInst.lean:45 *)
Theorem CL_Expr_replaceFVars_mkAppN:
  !(g:num -> CL_Expr option) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_replaceFVars g (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Expr_replaceFVars g f) (MAP (\(x:CL_Expr). CL_Expr_replaceFVars g x) ass)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_replaceFVars_def]
QED

Theorem canon_fill_args:
  !n g ds args.
    LENGTH ds = n /\ LENGTH args = n /\
    (!i. i < n ==> g i = SOME (CL_List_getD ds i CL_instInhabitedExpr)) /\
    (!q x. oEL q args = SOME x ==> ?ty. x = CL_Expr_fvar q ty) ==>
    MAP (CL_Expr_replaceFVars g) args = ds
Proof
  rpt strip_tac >> simp [LIST_EQ_REWRITE, EL_MAP] >>
  rpt strip_tac >>
  `oEL x args = SOME (EL x args)` by simp [oEL_EQ_EL] >>
  `?ty. EL x args = CL_Expr_fvar x ty` by metis_tac [] >>
  `g x = SOME (CL_List_getD ds x CL_instInhabitedExpr)` by metis_tac [] >>
  `x < LENGTH ds` by metis_tac [] >>
  `oEL x ds = SOME (EL x ds)` by simp [oEL_EQ_EL] >>
  simp [CL_Expr_replaceFVars_def, CL_List_getD_def, CL_Option_getD_def]
QED

Theorem canon_fill_hit:
  !names us n g ds e h.
    LENGTH ds = n /\
    (!i. i < n ==> g i = SOME (CL_List_getD ds i CL_instInhabitedExpr)) /\
    (!m. m < LENGTH names ==>
      g (n + m) = SOME (CL_Expr_mkAppN
        (CL_Expr_const (CL_List_getD names m CL_Name_anonymous) us) ds)) /\
    CL_Expr_appHoleQ (CL_nestCanonSub names us n) 0 n e = SOME h ==>
    CL_Expr_replaceFVars g h = CL_Expr_replaceFVars g e
Proof
  rpt gen_tac >> simp [CL_Expr_appHoleQ_def] >>
  Cases_on `CL_Expr_phAppQ 0 e n` >> simp [] >>
  rename1 `CL_Expr_phAppQ 0 e n = SOME p` >>
  PairCases_on `p` >> simp [] >> strip_tac >>
  drule CL_nestCanonSub_some >> strip_tac >>
  drule CL_Expr_phAppQ_spine >> strip_tac >> gvs [] >>
  `MAP (CL_Expr_replaceFVars g) args = ds` by (irule canon_fill_args >> metis_tac []) >>
  `CL_List_getD names m CL_Name_anonymous = p0` by simp [CL_List_getD_def, CL_Option_getD_def] >>
  qpat_x_assum `!k. k < LENGTH names ==> _` (qspec_then `m` mp_tac) >>
  simp [CL_Expr_replaceFVars_mkAppN, CL_Expr_replaceFVars_def, CL_Option_getD_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []
QED

(* Lean: ConLeche.Expr.replaceApps_canon_fill  Model_Inductives_ContInst.lean:51 *)
Theorem CL_Expr_replaceApps_canon_fill:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (g:num -> CL_Expr option) (ds:CL_Expr list).
    LENGTH ds = n ==>
    (!(i:num). i < n ==> g i = SOME (CL_List_getD ds i CL_instInhabitedExpr)) ==>
    (!(m:num).
       m < LENGTH names ==>
       g (n + m) = SOME (CL_Expr_mkAppN (CL_Expr_const (CL_List_getD names m CL_Name_anonymous) us) ds)) ==>
    (!(t:CL_Expr).
       CL_Expr_fvarsBelow n t ==>
       CL_Expr_replaceFVars g (CL_Expr_replaceApps (CL_nestCanonSub names us n) 0 n t) =
         CL_Expr_replaceFVars g t)
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!e h. CL_Expr_appHoleQ (CL_nestCanonSub names us n) 0 n e = SOME h ==>
         CL_Expr_replaceFVars g h = CL_Expr_replaceFVars g e`
    by (rpt strip_tac >>
        qspecl_then [`names`, `us`, `n`, `g`, `ds`, `e`, `h`]
          match_mp_tac canon_fill_hit >> asm_rewrite_tac []) >>
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_replaceApps_def,
                 CL_Option_getD_def, CL_Expr_replaceFVars_def] >>
  rpt strip_tac >> CASE_TAC >> simp [CL_Expr_replaceFVars_def] >>
  qpat_x_assum `!e h. CL_Expr_appHoleQ _ _ _ e = SOME h ==> _` (fn th => drule th) >>
  simp [CL_Expr_replaceFVars_def]
QED

(* Lean: ConLeche.Model.instS  Model_Inductives_ContInst.lean:137 *)
Definition CL_Model_instS_def:
  (CL_Model_instS : 'V CL_Model_LfpDatum -> CL_Level list -> CL_Expr list -> num -> CL_Expr)
    (D:'V CL_Model_LfpDatum)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (q:num) =
    if q < LENGTH ds then
      CL_List_getD ds q CL_instInhabitedExpr
    else
      CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D (q - LENGTH ds)) us) ds
End
