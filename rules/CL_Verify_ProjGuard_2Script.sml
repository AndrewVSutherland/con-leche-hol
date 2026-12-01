Theory CL_Verify_ProjGuard_2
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
  CL_Verify_Denote_IndFrame_1 CL_Verify_Denote_IndFrame_2 CL_Verify_LooseBVar_1 CL_Verify_ProjGuard_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.projGuardRowsGo_complete  Verify_ProjGuard.lean:207 *)
Theorem CL_projGuardRowsGo_complete:
  !k d r rows.
    CL_Expr_looseBVarsBounded 0 r ==>
    CL_projGuardRowsGo k d r = SOME rows ==>
    ?fvs oo.
      CL_openPisAtFvars (k + 1) r d = SOME (fvs, oo) /\
      !j. j <= k ==> (j = k \/ CL_structUsedLater r 0 j) ==>
        ?x. oEL j fvs = SOME x /\ MEM (d + j, CL_Expr_fvarTypeD x) rows
Proof
  PURE_REWRITE_TAC [GSYM ADD1] >> Induct_on `k`
  >- (rpt gen_tac >> Cases_on `r` >> simp [CL_projGuardRowsGo_def] >>
      rename1 `CL_Expr_forallE dom body` >>
      rpt strip_tac >>
      qexistsl_tac [`[CL_Expr_fvar d dom]`,
                    `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`] >>
      gvs [CL_openPisAtFvars_def, oEL_def, CL_Expr_fvarTypeD_def] >>
      PURE_REWRITE_TAC [ONE, CL_openPisAtFvars_def] >> simp []) >>
  rpt gen_tac >> Cases_on `r` >> simp [CL_projGuardRowsGo_def] >>
  rename1 `CL_Expr_forallE dom body` >>
  strip_tac >> fs [CL_Expr_looseBVarsBounded_def] >>
  qabbrev_tac `fv = CL_Expr_fvar d dom` >>
  qabbrev_tac `opened = CL_Expr_instantiate1 body fv 0` >>
  `CL_Expr_looseBVarsBounded 0 opened` by
    (unabbrev_all_tac >> irule CL_Expr_looseBVarsBounded_instantiate1_gen >>
     simp [CL_Expr_looseBVarsBounded_def]) >>
  `~CL_Expr_hasLooseBVarB 0 body ==> opened = body` by
    (simp [CL_Expr_hasLooseBVarB_eq, Abbr `opened`] >> strip_tac >>
     irule CL_Expr_instantiate1_eq_self >>
     irule CL_Expr_looseBVarsBounded_of_not_hasLooseBVar >> simp []) >>
  `!j. CL_structUsedLater (CL_Expr_forallE dom body) 0 (SUC j) =
       CL_structUsedLater opened 0 j` by
    (gen_tac >> unabbrev_all_tac >>
     PURE_REWRITE_TAC [ADD1, CL_structUsedLater_succ] >>
     irule CL_structUsedLater_open_step) >>
  `CL_structUsedLater (CL_Expr_forallE dom body) 0 0 =
   CL_Expr_hasLooseBVarB 0 body` by
    (PURE_REWRITE_TAC [CL_structUsedLater_def, ADD_CLAUSES] >>
     PURE_REWRITE_TAC [ONE, CL_Expr_stripPis_def] >> simp []) >>
  (Cases_on `CL_Expr_hasLooseBVarB 0 body` >> fs []
   >| [Cases_on `CL_projGuardRowsGo k (d + 1) opened` >> fs [] >>
       strip_tac >> gvs [],
       strip_tac]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `CL_openPisAtFvars (SUC k) _ (d + 1) = SOME (fvs, out)` >>
  qexistsl_tac [`fv :: fvs`, `out`] >>
  (conj_tac >- (unabbrev_all_tac >> fs [CL_openPisAtFvars_def])) >>
  qx_gen_tac `idx` >> Cases_on `idx` >>
  fs [oEL_def, Abbr `fv`, CL_Expr_fvarTypeD_def] >>
  rpt strip_tac >> fs [ADD1, AC ADD_ASSOC ADD_COMM] >> metis_tac []
QED
