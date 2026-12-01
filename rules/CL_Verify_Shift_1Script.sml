Theory CL_Verify_Shift_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarsBelow_mono  Verify_Shift.lean:45 *)
Theorem CL_Expr_fvarsBelow_mono:
  !d d'. d <= d' ==> !e. CL_Expr_fvarsBelow d e ==> CL_Expr_fvarsBelow d' e
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_fvarsBelow_def] >> metis_tac [LESS_LESS_EQ_TRANS]
QED

(* Lean: ConLeche.Expr.shiftFrom  Verify_Shift.lean:50 *)
Definition CL_Expr_shiftFrom_def:
  CL_Expr_shiftFrom p (CL_Expr_bvar i) = CL_Expr_bvar i /\
  CL_Expr_shiftFrom p (CL_Expr_fvar idx ty) =
    (if p <= idx then CL_Expr_fvar (idx + 1) (CL_Expr_shiftFrom p ty)
     else CL_Expr_fvar idx ty) /\
  CL_Expr_shiftFrom p (CL_Expr_sort u) = CL_Expr_sort u /\
  CL_Expr_shiftFrom p (CL_Expr_const n us) = CL_Expr_const n us /\
  CL_Expr_shiftFrom p (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_shiftFrom p f) (CL_Expr_shiftFrom p a) /\
  CL_Expr_shiftFrom p (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_shiftFrom p ty) (CL_Expr_shiftFrom p body) /\
  CL_Expr_shiftFrom p (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_shiftFrom p ty) (CL_Expr_shiftFrom p body) /\
  CL_Expr_shiftFrom p (CL_Expr_letE ty vall body) =
    CL_Expr_letE (CL_Expr_shiftFrom p ty) (CL_Expr_shiftFrom p vall)
      (CL_Expr_shiftFrom p body) /\
  CL_Expr_shiftFrom p (CL_Expr_lit l) = CL_Expr_lit l /\
  CL_Expr_shiftFrom p (CL_Expr_proj s i e) = CL_Expr_proj s i (CL_Expr_shiftFrom p e)
End

(* Lean: ConLeche.Expr.shiftFrom_eq_self  Verify_Shift.lean:63 *)
Theorem CL_Expr_shiftFrom_eq_self:
  !p e. CL_Expr_fvarsBelow p e ==> CL_Expr_shiftFrom p e = e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_shiftFrom_def, NOT_LESS_EQUAL] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.WScoped.of_wscopedB  Verify_Shift.lean:93 *)
Theorem CL_Expr_WScoped_of_wscopedB:
  !e d. CL_Expr_wscopedB d e ==> CL_Expr_WScoped d e
Proof
  Induct >> simp [CL_Expr_wscopedB_def, CL_Expr_WScoped_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.WScoped.mono  Verify_Shift.lean:162 *)
Theorem CL_Expr_WScoped_mono:
  !e d d'. d <= d' ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d' e
Proof
  Induct >> simp [CL_Expr_WScoped_def] >>
  metis_tac [LESS_LESS_EQ_TRANS]
QED

(* Lean: ConLeche.Expr.WScoped.fvarsBelow  Verify_Shift.lean:191 *)
Theorem CL_Expr_WScoped_fvarsBelow:
  !e d. CL_Expr_WScoped d e ==> CL_Expr_fvarsBelow d e
Proof
  Induct >> simp [CL_Expr_WScoped_def, CL_Expr_fvarsBelow_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.WScoped.instantiate1  Verify_Shift.lean:220 *)
Theorem CL_Expr_WScoped_instantiate1:
  !d ty. CL_Expr_WScoped d ty ==> !e k. CL_Expr_WScoped d e ==>
    CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_WScoped_def] >-
    (rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Expr_WScoped_def]) >>
  metis_tac [LESS_LESS_EQ_TRANS, LESS_EQ_ADD]
QED

(* Lean: ConLeche.Expr.WScoped.of_not_hasFvar  Verify_Shift.lean:264 *)
Theorem CL_Expr_WScoped_of_not_hasFvar:
  !e d. ~CL_Expr_hasFvar e ==> CL_Expr_WScoped d e
Proof
  Induct >> simp [CL_Expr_hasFvar_def, CL_Expr_WScoped_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.WScoped.instantiate1_gen  Verify_Shift.lean:268 *)
Theorem CL_Expr_WScoped_instantiate1_gen:
  !d v. CL_Expr_WScoped d v ==> !e k. CL_Expr_WScoped d e ==>
    CL_Expr_WScoped d (CL_Expr_instantiate1 e v k)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_WScoped_def] >-
    (rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Expr_WScoped_def]) >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.shiftFrom_instantiate1  Verify_Shift.lean:310 *)
Theorem CL_Expr_shiftFrom_instantiate1:
  !p d. p <= d ==> !ty e k.
    CL_Expr_shiftFrom p (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) =
    CL_Expr_instantiate1 (CL_Expr_shiftFrom p e)
      (CL_Expr_fvar (d + 1) (CL_Expr_shiftFrom p ty)) k
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_shiftFrom_def] >>
  rpt gen_tac >> rpt IF_CASES_TAC >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Expr.fvarsBelow_instantiate1  Verify_Shift.lean:327 *)
Theorem CL_Expr_fvarsBelow_instantiate1:
  !d ty e k. CL_Expr_fvarsBelow d e ==>
    CL_Expr_fvarsBelow (d + 1) (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k)
Proof
  ntac 2 gen_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_fvarsBelow_def] >-
    (rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Expr_fvarsBelow_def]) >>
  metis_tac [LESS_LESS_EQ_TRANS, LESS_EQ_ADD]
QED

(* Lean: ConLeche.Expr.shiftFrom_eq_self_of_not_hasFvar  Verify_Shift.lean:355 *)
Theorem CL_Expr_shiftFrom_eq_self_of_not_hasFvar:
  !p e. ~CL_Expr_hasFvar e ==> CL_Expr_shiftFrom p e = e
Proof
  gen_tac >> Induct >> simp [CL_Expr_hasFvar_def, CL_Expr_shiftFrom_def] >>
  metis_tac []
QED
