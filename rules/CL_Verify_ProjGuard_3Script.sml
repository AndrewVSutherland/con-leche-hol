Theory CL_Verify_ProjGuard_3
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
  CL_Verify_ProjGuard_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem oEL_append_offset_local:
  !xs ys j. oEL (LENGTH xs + j) (xs ++ ys) = oEL j ys
Proof
  Induct >> simp [ADD_CLAUSES, oEL_def] >> metis_tac [ADD_COMM]
QED

(* Lean: ConLeche.projGuardRows_complete  Verify_ProjGuard.lean:289 *)
Theorem CL_projGuardRows_complete:
  !cty ps us nP idx r fvsP rows.
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams ps us cty) ==>
    CL_openPisAtFvars nP (CL_Expr_instantiateLevelParams ps us cty) 0 = SOME (fvsP, r) ==>
    CL_projGuardRowsGo idx nP r = SOME rows ==>
    ?fvs oo.
      CL_openPisAtFvars (nP + idx + 1) (CL_Expr_instantiateLevelParams ps us cty) 0 = SOME (fvs, oo) /\
      !j. j <= idx ==> (j = idx \/ CL_structUsedLater cty nP j) ==>
        ?x. oEL (nP + j) fvs = SOME x /\ MEM (nP + j, CL_Expr_fvarTypeD x) rows
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  `CL_Expr_looseBVarsBounded 0 r` by
    (drule_all CL_Verify_openPisAtFvars_bounded >> simp []) >>
  drule_all CL_projGuardRowsGo_complete >>
  disch_then (qx_choosel_then [`fvsF`, `oo`] strip_assume_tac) >>
  `LENGTH fvsP = nP` by
    (qpat_x_assum `CL_openPisAtFvars nP _ _ = _`
       (ACCEPT_TAC o MATCH_MP CL_Verify_openPisAtFvars_length)) >>
  qexistsl_tac [`fvsP ++ fvsF`, `oo`] >> conj_tac
  >- (mp_tac (Q.SPECL [`nP`, `idx + 1`,
                      `CL_Expr_instantiateLevelParams ps us cty`, `0`,
                      `fvsP`, `fvsF`, `r`, `oo`] CL_openPisAtFvars_append) >>
      asm_simp_tac std_ss [ADD_ASSOC, ADD_CLAUSES]) >>
  `!j. CL_structUsedLater cty nP j = CL_structUsedLater r 0 j` by
    (qpat_x_assum `CL_openPisAtFvars nP _ 0 = _`
       (mp_tac o MATCH_MP CL_structUsedLater_openPis) >>
     simp_tac std_ss [CL_structUsedLater_instantiateLevelParams]) >>
  `!j. oEL (nP + j) (fvsP ++ fvsF) = oEL j fvsF` by
    (qpat_x_assum `LENGTH fvsP = nP` (SUBST1_TAC o SYM) >>
     REWRITE_TAC [oEL_append_offset_local]) >>
  asm_simp_tac std_ss [] >> first_assum ACCEPT_TAC
QED
