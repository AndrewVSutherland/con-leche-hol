Theory CL_Verify_PropRead_1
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

(* Lean: ConLeche.unwrapIdDefs_succ_of_not_const  Verify_PropRead.lean:34 *)
Theorem CL_unwrapIdDefs_succ_of_not_const:
  !findQ k x.
    (!c us. CL_Expr_getAppFn x <> CL_Expr_const c us) ==>
    CL_unwrapIdDefs findQ (k + 1) x = x
Proof
  rpt strip_tac >>
  simp [GSYM ADD1, Once CL_unwrapIdDefs_def] >>
  Cases_on `CL_Expr_getAppFn x` >> fs []
QED

(* Lean: ConLeche.peelPisW_succ_eq  Verify_PropRead.lean:78 *)
Theorem CL_peelPisW_succ_eq:
  !findQ n e.
    CL_peelPisW findQ (n + 1) e =
      (case CL_unwrapIdDefs findQ 4 e of
         CL_Expr_forallE _ b => CL_peelPisW findQ n b
       | _ => NONE)
Proof
  `!findQ ty b. CL_unwrapIdDefs findQ 4 (CL_Expr_forallE ty b) = CL_Expr_forallE ty b` by
    (rpt gen_tac >>
     SUBST1_TAC (DECIDE ``4:num = 3 + 1``) >>
     irule CL_unwrapIdDefs_succ_of_not_const >> simp [CL_Expr_getAppFn_def]) >>
  rpt gen_tac >> Cases_on `e` >> simp [GSYM ADD1, Once CL_peelPisW_def]
QED

(* Lean: ConLeche.Expr.numArgs_eq_length  Verify_PropRead.lean:206 *)
Theorem CL_Expr_numArgs_eq_length:
  !e. CL_Expr_numArgs e = LENGTH (CL_Expr_getAppArgs e)
Proof
  Induct >> simp [CL_Expr_numArgs_def, CL_Expr_getAppArgs_def, LENGTH_APPEND]
QED

(* Lean: ConLeche.residualPW_some_inv  Verify_PropRead.lean:210 *)
Theorem CL_residualPW_some_inv:
  !oo pw. CL_residualPW oo = SOME pw ==>
    ?u. oo = SOME (CL_Expr_sort u) /\ pw = CL_Level_zeronessOf u
Proof
  Cases_on `oo` >> simp [CL_residualPW_def] >>
  Cases_on `x` >> simp [CL_residualPW_def, Once EQ_SYM_EQ]
QED

(* Lean: ConLeche.isProofFast_inv  Verify_PropRead.lean:221 *)
Theorem CL_isProofFast_inv:
  !findQ findTableQ a. CL_isProofFast findQ findTableQ a ==>
    ?pw. CL_proofPW findQ findTableQ a = SOME pw /\ CL_PropWhen_isProp pw
Proof
  rpt gen_tac >> simp [CL_isProofFast_def] >>
  Cases_on `CL_proofPW findQ findTableQ a` >> simp []
QED

(* Lean: ConLeche.PropWhen.isProp_never  Verify_PropRead.lean:230 *)
Theorem CL_PropWhen_isProp_never:
  ~CL_PropWhen_isProp CL_PropWhen_never
Proof
  simp [CL_PropWhen_isProp_def]
QED
