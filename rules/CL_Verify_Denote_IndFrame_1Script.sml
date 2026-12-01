Theory CL_Verify_Denote_IndFrame_1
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
  CL_Kernel_ExprOps_1 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_Verify_Abstract_1
  CL_Verify_Leaves_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem openPisAtFvars_step[local]:
  CL_openPisAtFvars (SUC n) e i = SOME (fvs, body) ==>
  ?dom b tail. e = CL_Expr_forallE dom b /\
    fvs = CL_Expr_fvar i dom :: tail /\
    CL_openPisAtFvars n (CL_Expr_instantiate1 b (CL_Expr_fvar i dom) 0)
      (i + 1) = SOME (tail, body)
Proof
  Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Verify.openPisAtFvars_leaves  Verify_Denote_IndFrame.lean:38 *)
Theorem CL_Verify_openPisAtFvars_leaves:
  !k e d fvs body.
    CL_openPisAtFvars k e d = SOME (fvs, body) ==>
    !l. (MEM l (CL_Expr_fvarLeaves body) \/
         (?x. MEM x fvs /\ MEM l (CL_Expr_fvarLeaves x))) ==>
        MEM l (CL_Expr_fvarLeaves e) \/ MEM (CL_Expr_fvar (FST l) (SND l)) fvs
Proof
  Induct >> simp [CL_openPisAtFvars_def] >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP openPisAtFvars_step) >>
  gvs [] >>
  qpat_x_assum `!e d fvs body. _` (fn ih => drule_then assume_tac ih) >>
  rename1 `CL_openPisAtFvars n (CL_Expr_instantiate1 b (CL_Expr_fvar i dom) 0)
    (i + 1) = SOME (tail, body)` >>
  gen_tac >> qpat_x_assum `!l. _` (qspec_then `l` assume_tac) >>
  `MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 b (CL_Expr_fvar i dom) 0)) ==>
    MEM l (CL_Expr_fvarLeaves b) \/ MEM l (CL_Expr_fvarLeaves (CL_Expr_fvar i dom))` by
    MATCH_ACCEPT_TAC CL_Expr_fvarLeaves_instantiate1 >>
  `MEM l (CL_Expr_fvarLeaves (CL_Expr_fvar i dom)) ==>
    MEM l (CL_Expr_fvarLeaves dom) \/
    (FST l = i /\ SND l = dom)` by
    (simp [CL_Expr_fvarLeaves_def] >> strip_tac >> gvs []) >>
  PURE_REWRITE_TAC [CL_Expr_fvarLeaves_def, MEM_APPEND, MEM] >> metis_tac []
QED

(* Lean: ConLeche.Verify.openPisAtFvars_bounded  Verify_Denote_IndFrame.lean:99 *)
Theorem CL_Verify_openPisAtFvars_bounded:
  !k e d fvs body.
    CL_openPisAtFvars k e d = SOME (fvs, body) ==>
    CL_Expr_looseBVarsBounded 0 e ==>
    CL_Expr_looseBVarsBounded 0 body /\
    (!x. MEM x fvs ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x))
Proof
  Induct >> simp [CL_openPisAtFvars_def] >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP openPisAtFvars_step) >>
  gvs [] >>
  qpat_x_assum `!e d fvs body. _` (fn ih => drule_then assume_tac ih) >>
  simp [CL_Expr_looseBVarsBounded_def, CL_Expr_fvarTypeD_def,
    DISJ_IMP_THM, FORALL_AND_THM] >>
  metis_tac [SIMP_RULE (srw_ss()) []
    (Q.SPECL [`d`, `ty`, `e`, `0`] CL_looseBVarsBounded_instantiate1)]
QED

(* Lean: ConLeche.Verify.openPisAtFvars_length  Verify_Denote_IndFrame.lean:178 *)
Theorem CL_Verify_openPisAtFvars_length:
  !k e d fvs body.
    CL_openPisAtFvars k e d = SOME (fvs, body) ==> LENGTH fvs = k
Proof
  Induct >> simp [CL_openPisAtFvars_def] >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP openPisAtFvars_step) >>
  gvs [] >> metis_tac []
QED

(* Lean: ConLeche.openPisAtFvars_index  Verify_Denote_IndFrame.lean:211 *)
Theorem CL_openPisAtFvars_index:
  !n e i fvs body.
    CL_openPisAtFvars n e i = SOME (fvs, body) ==>
    !j x. oEL j fvs = SOME x ==> ?ty. x = CL_Expr_fvar (i + j) ty
Proof
  Induct >> simp [CL_openPisAtFvars_def, oEL_def] >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP openPisAtFvars_step) >>
  gvs [] >> Cases_on `j` >> simp [oEL_def] >> strip_tac >>
  `i + SUC n' = (i + 1) + n'` by decide_tac >> metis_tac []
QED

(* Lean: ConLeche.openPisAtFvars_WScoped  Verify_Denote_IndFrame.lean:252 *)
Theorem CL_openPisAtFvars_WScoped:
  !n e i fvs body.
    CL_openPisAtFvars n e i = SOME (fvs, body) ==>
    CL_Expr_WScoped i e ==>
    (!x. MEM x fvs ==> CL_Expr_WScoped (i + n) x) /\
    CL_Expr_WScoped (i + n) body
Proof
  Induct >> simp [CL_openPisAtFvars_def] >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP openPisAtFvars_step) >>
  gvs [] >>
  qpat_x_assum `!e i fvs body. _` (fn ih => drule_then assume_tac ih) >>
  rename1 `CL_openPisAtFvars n (CL_Expr_instantiate1 b (CL_Expr_fvar i dom) 0)
    (i + 1) = SOME (tail, body)` >>
  `i + SUC n = (i + 1) + n` by decide_tac >>
  qpat_x_assum `i + SUC n = _` SUBST1_TAC >>
  simp [CL_Expr_WScoped_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  strip_tac >>
  qpat_x_assum `CL_Expr_WScoped _ (CL_Expr_instantiate1 _ _ _) ==> _` mp_tac >>
  impl_tac >- metis_tac [CL_Expr_WScoped_instantiate1] >>
  strip_tac >> fs [] >> decide_tac
QED
