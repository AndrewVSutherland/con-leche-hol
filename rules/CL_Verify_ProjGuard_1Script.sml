Theory CL_Verify_ProjGuard_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
  CL_Kernel_ExprOps_1 CL_Verify_Denote_TeleOpen_1 CL_Verify_InstLevels_1 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_Verify_Denote_IndFrame_1 CL_Verify_Denote_IndFrame_2 CL_Verify_LooseBVar_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.structUsedLater_succ  Verify_ProjGuard.lean:102 *)
Theorem CL_structUsedLater_succ:
  !e m j.
    CL_structUsedLater e m (j + 1) = CL_structUsedLater e (m + 1) j
Proof
  rpt gen_tac >>
  ‘m + (j + 1) + 1 = m + 1 + j + 1’ by decide_tac >>
  ASM_REWRITE_TAC [CL_structUsedLater_def]
QED

(* Lean: ConLeche.structUsedLater_open_step  Verify_ProjGuard.lean:109 *)
Theorem CL_structUsedLater_open_step:
  !dom body i m j.
    CL_structUsedLater (CL_Expr_forallE dom body) (m + 1) j =
    CL_structUsedLater (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0) m j
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC [CL_structUsedLater_def] >>
  ‘m + 1 + j + 1 = SUC (m + j + 1)’ by decide_tac >>
  pop_assum SUBST1_TAC >> PURE_REWRITE_TAC [CL_Expr_stripPis_def] >>
  qabbrev_tac ‘k = m + j + 1’ >>
  qabbrev_tac ‘v = CL_Expr_fvar i dom’ >>
  ‘IS_SOME (CL_Expr_stripPis k (CL_Expr_instantiate1 body v 0)) =
   IS_SOME (CL_Expr_stripPis k body)’ by
    (unabbrev_all_tac >> eq_tac >> strip_tac >|
       [drule_then ACCEPT_TAC CL_Verify_stripPis_instantiate1_fvar_isSome_rev,
        match_mp_tac CL_Expr_stripPis_instantiate1_isSome >> first_assum ACCEPT_TAC]) >>
  Cases_on ‘CL_Expr_stripPis k body’ >>
  Cases_on ‘CL_Expr_stripPis k (CL_Expr_instantiate1 body v 0)’ >>
  gvs [] >>
  rename1 ‘CL_Expr_stripPis k body = SOME p’ >> PairCases_on ‘p’ >>
  rename1 ‘CL_Expr_stripPis k (CL_Expr_instantiate1 body v 0) = SOME q’ >>
  PairCases_on ‘q’ >>
  ‘q1 = CL_Expr_instantiate1 p1 v k’ by
    metis_tac [CL_Expr_stripPis_instantiate1_eq, ADD_CLAUSES] >>
  ‘0 < k’ by (unabbrev_all_tac >> decide_tac) >>
  ‘CL_Expr_looseBVarsBounded 0 v’ by
    (unabbrev_all_tac >> simp [CL_Expr_looseBVarsBounded_def]) >>
  fs [CL_Expr_hasLooseBVarB_eq, CL_Expr_hasLooseBVar_instantiate1_lt]
QED

(* Lean: ConLeche.structUsedLater_openPis  Verify_ProjGuard.lean:138 *)
Theorem CL_structUsedLater_openPis:
  !m e d fvs r j.
    CL_openPisAtFvars m e d = SOME (fvs, r) ==>
    CL_structUsedLater e m j = CL_structUsedLater r 0 j
Proof
  Induct_on ‘m’ >- simp [CL_openPisAtFvars_def] >>
  rpt gen_tac >> Cases_on ‘e’ >>
  PURE_REWRITE_TAC [CL_openPisAtFvars_def] >> simp [] >>
  rename1 ‘CL_structUsedLater (CL_Expr_forallE dom body) (SUC m) j’ >>
  Cases_on ‘CL_openPisAtFvars m
    (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) (d + 1)’ >>
  simp [] >> PairCases_on ‘x’ >> simp [] >>
  strip_tac >> gvs [] >>
  PURE_REWRITE_TAC [ADD1] >>
  ONCE_REWRITE_TAC [Q.SPECL [‘dom’, ‘body’, ‘d’, ‘m’, ‘j’]
    CL_structUsedLater_open_step] >>
  qpat_x_assum ‘!e d fvs r j. _’
    (qspecl_then [‘CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0’,
                  ‘d + 1’, ‘x0’, ‘r’, ‘j’] mp_tac) >> simp []
QED

(* Lean: ConLeche.structUsedLater_instantiateLevelParams  Verify_ProjGuard.lean:165 *)
Theorem CL_structUsedLater_instantiateLevelParams:
  !ks us e m j.
    CL_structUsedLater (CL_Expr_instantiateLevelParams ks us e) m j =
    CL_structUsedLater e m j
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC [CL_structUsedLater_def, CL_Expr_stripPis_instantiateLevelParams] >>
  Cases_on ‘CL_Expr_stripPis (m + j + 1) e’ >> simp [] >>
  PairCases_on ‘x’ >>
  simp [CL_Expr_hasLooseBVarB_eq, CL_Expr_hasLooseBVar_instantiateLevelParams]
QED

(* Lean: ConLeche.openPisAtFvars_append  Verify_ProjGuard.lean:177 *)
Theorem CL_openPisAtFvars_append:
  !a b e d f1 f2 r oo.
    CL_openPisAtFvars a e d = SOME (f1, r) ==>
    CL_openPisAtFvars b r (d + a) = SOME (f2, oo) ==>
    CL_openPisAtFvars (a + b) e d = SOME (f1 ++ f2, oo)
Proof
  Induct_on ‘a’ >- simp [CL_openPisAtFvars_def] >>
  rpt gen_tac >>
  ‘SUC a + b = SUC (a + b)’ by decide_tac >> pop_assum SUBST1_TAC >>
  ‘d + SUC a = d + 1 + a’ by decide_tac >> pop_assum SUBST1_TAC >>
  Cases_on ‘e’ >> PURE_REWRITE_TAC [CL_openPisAtFvars_def] >> simp [] >>
  rename1 ‘CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0’ >>
  Cases_on ‘CL_openPisAtFvars a
    (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) (d + 1)’ >>
  simp [] >> PairCases_on ‘x’ >> simp [] >>
  rpt strip_tac >> gvs [] >>
  ‘CL_openPisAtFvars (a + b)
    (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) (d + 1) =
    SOME (x0 ++ f2, oo)’ by
    (qpat_x_assum ‘!b e d f1 f2 r oo. _’
      (qspecl_then [‘b’, ‘CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0’,
                    ‘d + 1’, ‘x0’, ‘f2’, ‘r’, ‘oo’] mp_tac) >> simp []) >>
  simp []
QED
