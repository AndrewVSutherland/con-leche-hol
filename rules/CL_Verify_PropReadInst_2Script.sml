Theory CL_Verify_PropReadInst_2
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
  CL_Kernel_ExprOps_1 CL_Verify_InstLevels_1 CL_Verify_PropWhen_1 CL_Kernel_CoreDefs_1 CL_Verify_PropRead_1
  CL_Verify_EnvWF_1 CL_Verify_PropReadInst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.not_forallE_instantiate1_of_fvar  Verify_PropReadInst.lean:242 *)
Theorem CL_not_forallE_instantiate1_of_fvar:
  !i t j X. (!ty b. X <> CL_Expr_forallE ty b) ==> !ty b. CL_Expr_instantiate1 X (CL_Expr_fvar i t) j <> CL_Expr_forallE ty b
Proof
  rpt gen_tac >> Cases_on `X` >> simp [CL_Expr_instantiate1_def] >> rw []
QED

(* Lean: ConLeche.not_sort_instantiate1_of_fvar  Verify_PropReadInst.lean:256 *)
Theorem CL_not_sort_instantiate1_of_fvar:
  !i t j X. (!u. X <> CL_Expr_sort u) ==> !u. CL_Expr_instantiate1 X (CL_Expr_fvar i t) j <> CL_Expr_sort u
Proof
  rpt gen_tac >> Cases_on `X` >> simp [CL_Expr_instantiate1_def] >> rw []
QED

(* Lean: ConLeche.typeSortPWGo_open_head  Verify_PropReadInst.lean:269 *)
Theorem CL_typeSortPWGo_open_head:
  !findQ A B i X j pw. (!ty b. X <> CL_Expr_forallE ty b) ==> (!u. X <> CL_Expr_sort u) ==>
  CL_typeSortPWGo findQ (CL_Expr_forallE A B) X (j + 1) = SOME pw ==>
  CL_typeSortPWGo findQ (CL_Expr_instantiate1 B (CL_Expr_fvar i A) 0) (CL_Expr_instantiate1 X (CL_Expr_fvar i A) j) j = SOME pw
Proof
  rpt strip_tac >>
  ‘!ty b. CL_Expr_instantiate1 X (CL_Expr_fvar i A) j <> CL_Expr_forallE ty b’
    by metis_tac [CL_not_forallE_instantiate1_of_fvar] >>
  ‘!u. CL_Expr_instantiate1 X (CL_Expr_fvar i A) j <> CL_Expr_sort u’
    by metis_tac [CL_not_sort_instantiate1_of_fvar] >>
  qpat_x_assum ‘CL_typeSortPWGo findQ _ _ _ = SOME pw’ mp_tac >>
  simp [CL_typeSortPWGo_eq_head] >> strip_tac >>
  Cases_on ‘CL_Expr_getAppFn X = CL_Expr_bvar j’
  >- (imp_res_tac CL_numArgs_instantiate1_head >>
      fs [CL_headTypePW_def, CL_Expr_binderDom_def]) >>
  simp [CL_numArgs_instantiate1, CL_getAppFn_instantiate1_of_ne] >>
  Cases_on ‘CL_Expr_getAppFn X’ >>
  fs [CL_headTypePW_def, CL_Expr_instantiate1_def] >>
  gvs [AllCaseEqs()] >>
  ‘n < j’ by decide_tac >>
  ‘j + 1 - 1 - n = SUC (j - 1 - n)’ by decide_tac >>
  gvs [CL_Expr_binderDom_def] >>
  imp_res_tac CL_binderDom_instantiate1 >>
  fs [] >> metis_tac [CL_residualPW_peelPisW_instantiate1]
QED

(* Lean: ConLeche.typeSortPWGo_open  Verify_PropReadInst.lean:312 *)
Theorem CL_typeSortPWGo_open:
  !findQ A B i X j pw. CL_typeSortPWGo findQ (CL_Expr_forallE A B) X (j + 1) = SOME pw ==>
  CL_typeSortPWGo findQ (CL_Expr_instantiate1 B (CL_Expr_fvar i A) 0) (CL_Expr_instantiate1 X (CL_Expr_fvar i A) j) j = SOME pw
Proof
  ntac 4 gen_tac >> Induct >>
  TRY (rpt gen_tac >> disch_tac >> irule CL_typeSortPWGo_open_head >> simp [] >> NO_TAC) >>
  fs [CL_typeSortPWGo_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.typeSortPW_forallE_open  Verify_PropReadInst.lean:353 *)
Theorem CL_typeSortPW_forallE_open:
  !findQ A B i pw. CL_typeSortPW findQ (CL_Expr_forallE A B) = SOME pw ==>
  CL_typeSortPW findQ (CL_Expr_instantiate1 B (CL_Expr_fvar i A) 0) = SOME pw
Proof
  rpt strip_tac >> fs [CL_typeSortPW_def, CL_typeSortPWGo_def] >>
  qspecl_then [‘findQ’, ‘A’, ‘B’, ‘i’, ‘B’, ‘0’, ‘pw’] mp_tac CL_typeSortPWGo_open >>
  simp []
QED

(* Lean: ConLeche.Expr.proofDepth  Verify_PropReadInst.lean:364 *)
Definition CL_Expr_proofDepth_def:
  CL_Expr_proofDepth (CL_Expr_lam _ b) = CL_Expr_proofDepth b + 1 /\
  CL_Expr_proofDepth (CL_Expr_letE _ _ b) = CL_Expr_proofDepth b + 1 /\
  CL_Expr_proofDepth (CL_Expr_app f _) = CL_Expr_proofDepth f + 1 /\
  CL_Expr_proofDepth _ = 0
End

(* Lean: ConLeche.proofPW_instantiate1  Verify_PropReadInst.lean:372 *)
Theorem CL_proofPW_instantiate1:
  !findQ findTableQ v b k pw. CL_proofPW findQ findTableQ b = SOME pw ==>
  CL_proofPW findQ findTableQ (CL_Expr_instantiate1 b v k) = SOME pw /\ CL_Expr_proofDepth (CL_Expr_instantiate1 b v k) = CL_Expr_proofDepth b
Proof
  ntac 3 gen_tac >> Induct >>
  fs [CL_Expr_instantiate1_def, CL_proofPW_def, CL_headProofPW_def, CL_Expr_proofDepth_def]
QED

(* Lean: ConLeche.getD_map_instantiateLevelParams  Verify_PropReadInst.lean:406 *)
Theorem CL_getD_map_instantiateLevelParams:
  !ks us l i dflt. CL_List_getD (MAP (CL_Expr_instantiateLevelParams ks us) l) i (CL_Expr_instantiateLevelParams ks us dflt) =
  CL_Expr_instantiateLevelParams ks us (CL_List_getD l i dflt)
Proof
  ntac 2 gen_tac >> Induct >> rpt gen_tac >> Cases_on ‘i’ >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  fs [CL_List_getD_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.getAppFn_instantiateLevelParams_not_const  Verify_PropReadInst.lean:412 *)
Theorem CL_getAppFn_instantiateLevelParams_not_const:
  !ks us e. (!c vs. CL_Expr_getAppFn e <> CL_Expr_const c vs) ==>
  !c vs. CL_Expr_getAppFn (CL_Expr_instantiateLevelParams ks us e) <> CL_Expr_const c vs
Proof
  rpt gen_tac >> simp [CL_Expr_getAppFn_instantiateLevelParams] >>
  Cases_on ‘CL_Expr_getAppFn e’ >> simp [CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.unwrapIdDefs_instantiateLevelParams  Verify_PropReadInst.lean:421 *)
Theorem CL_unwrapIdDefs_instantiateLevelParams:
  !findQ ks us fuel e. CL_unwrapIdDefs findQ fuel (CL_Expr_instantiateLevelParams ks us e) = CL_Expr_instantiateLevelParams ks us (CL_unwrapIdDefs findQ fuel e)
Proof
  ntac 3 gen_tac >> Induct >> simp [CL_unwrapIdDefs_def] >>
  gen_tac >> Cases_on ‘CL_Expr_getAppFn e’ >>
  simp [CL_Expr_getAppFn_instantiateLevelParams, CL_Expr_instantiateLevelParams_def,
        CL_Expr_getAppArgs_instantiateLevelParams] >>
  BasicProvers.EVERY_CASE_TAC >>
  fs [CL_getD_map_instantiateLevelParams]
QED

(* Lean: ConLeche.peelPisW_instantiateLevelParams  Verify_PropReadInst.lean:455 *)
Theorem CL_peelPisW_instantiateLevelParams:
  !findQ ks us n e. CL_peelPisW findQ n (CL_Expr_instantiateLevelParams ks us e) = OPTION_MAP (CL_Expr_instantiateLevelParams ks us) (CL_peelPisW findQ n e)
Proof
  ntac 3 gen_tac >> Induct
  >- simp [CL_peelPisW_def, CL_unwrapIdDefs_instantiateLevelParams] >>
  simp [ADD1, CL_peelPisW_succ_eq, CL_unwrapIdDefs_instantiateLevelParams] >>
  gen_tac >> Cases_on ‘CL_unwrapIdDefs findQ 4 e’ >>
  simp [CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.residualPW_map_instantiateLevelParams  Verify_PropReadInst.lean:470 *)
Theorem CL_residualPW_map_instantiateLevelParams:
  !ks us oo. CL_residualPW (OPTION_MAP (CL_Expr_instantiateLevelParams ks us) oo) = OPTION_MAP (CL_Level_substPW ks us) (CL_residualPW oo)
Proof
  rpt gen_tac >> Cases_on ‘oo’ >> simp [CL_residualPW_def] >>
  rename1 ‘CL_residualPW (SOME (CL_Expr_instantiateLevelParams _ _ e))’ >> Cases_on ‘e’ >>
  simp [CL_residualPW_def, CL_Expr_instantiateLevelParams_def, CL_Level_zeronessOf_subst]
QED
