Theory CL_Verify_IotaReduct_1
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
  CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.lamBody_of_stripLams  Verify_IotaReduct.lean:25 *)
Theorem CL_Expr_lamBody_of_stripLams:
  !k e bs b. CL_Expr_stripLams k e = SOME (bs, b) ==>
    CL_Expr_lamBody k e = b
Proof
  Induct_on `k` >> Cases_on `e` >>
  simp [CL_Expr_stripLams_def, CL_Expr_lamBody_def] >>
  Cases_on `CL_Expr_stripLams k C0` >> gvs [] >>
  PairCases_on `x` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.stripLams_instantiateLevelParams  Verify_IotaReduct.lean:46 *)
Theorem CL_stripLams_instantiateLevelParams:
  !ks us k e.
    CL_Expr_stripLams k (CL_Expr_instantiateLevelParams ks us e) =
    OPTION_MAP (\p. (MAP (CL_Expr_instantiateLevelParams ks us) (FST p),
                     CL_Expr_instantiateLevelParams ks us (SND p)))
      (CL_Expr_stripLams k e)
Proof
  gen_tac >> gen_tac >> Induct_on `k` >- simp [CL_Expr_stripLams_def] >>
  Cases_on `e` >> simp [CL_Expr_instantiateLevelParams_def, CL_Expr_stripLams_def] >>
  Cases_on `CL_Expr_stripLams k C0` >> gvs [] >> PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.Expr.stripLams_instantiate1  Verify_IotaReduct.lean:59 *)
Theorem CL_Expr_stripLams_instantiate1:
  !v k e bs b j. CL_Expr_stripLams k e = SOME (bs, b) ==>
    ?bs'. CL_Expr_stripLams k (CL_Expr_instantiate1 e v j) =
          SOME (bs', CL_Expr_instantiate1 b v (j + k))
Proof
  gen_tac >> Induct_on `k` >- simp [CL_Expr_stripLams_def] >>
  Cases_on `e` >> simp [CL_Expr_stripLams_def, CL_Expr_instantiate1_def] >>
  Cases_on `CL_Expr_stripLams k C0` >> gvs [] >> PairCases_on `x` >>
  gvs [] >> gen_tac >>
  first_x_assum (qspecl_then [`C0`, `x0`, `x1`, `j + 1`] mp_tac) >>
  simp [] >> strip_tac >> fs [] >> AP_TERM_TAC >> decide_tac
QED

(* Lean: ConLeche.iotaVals_length  Verify_IotaReduct.lean:122 *)
Theorem CL_iotaVals_length:
  !(args : CL_Expr list) (margs : CL_Expr list) rP cnP nf.
    rP <= LENGTH args ==> LENGTH margs = cnP + nf ==>
    LENGTH (TAKE rP args ++ DROP cnP margs) = rP + nf
Proof
  rw [LENGTH_APPEND, LENGTH_TAKE, LENGTH_DROP]
QED
