Theory CL_Verify_PropReadInst_1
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
  CL_Verify_EnvWF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.getApp_instantiate1_of_const  Verify_PropReadInst.lean:31 *)
Theorem CL_getApp_instantiate1_of_const:
  !v k c us e. CL_Expr_getAppFn e = CL_Expr_const c us ==>
  CL_Expr_getAppFn (CL_Expr_instantiate1 e v k) = CL_Expr_const c us /\
  CL_Expr_getAppArgs (CL_Expr_instantiate1 e v k) = MAP (\x. CL_Expr_instantiate1 x v k) (CL_Expr_getAppArgs e)
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, CL_Expr_instantiate1_def,
        MAP_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.getAppFn_instantiate1_not_const  Verify_PropReadInst.lean:48 *)
Theorem CL_getAppFn_instantiate1_not_const:
  !v k e. (!c us. CL_Expr_getAppFn e <> CL_Expr_const c us) ==> CL_Expr_getAppFn e <> CL_Expr_bvar k ==>
  !c us. CL_Expr_getAppFn (CL_Expr_instantiate1 e v k) <> CL_Expr_const c us
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_instantiate1_def] >>
  rw [CL_Expr_getAppFn_def] >> metis_tac []
QED

Theorem CL_getD_map_instantiate1_all[local]:
  !v k l i dflt.
    CL_List_getD (MAP (\x. CL_Expr_instantiate1 x v k) l) i
      (CL_Expr_instantiate1 dflt v k) =
    CL_Expr_instantiate1 (CL_List_getD l i dflt) v k
Proof
  rw [CL_List_getD_def, oEL_THM, EL_MAP, CL_Option_getD_def]
QED

(* Lean: ConLeche.getD_map_instantiate1  Verify_PropReadInst.lean:68 *)
Theorem CL_getD_map_instantiate1:
  !v k l i dflt. i < LENGTH l ==>
  CL_List_getD (MAP (\x. CL_Expr_instantiate1 x v k) l) i (CL_Expr_instantiate1 dflt v k) = CL_Expr_instantiate1 (CL_List_getD l i dflt) v k
Proof
  simp [CL_getD_map_instantiate1_all]
QED

(* Lean: ConLeche.unwrapIdDefs_instantiate1  Verify_PropReadInst.lean:74 *)
Theorem CL_unwrapIdDefs_instantiate1:
  !findQ v k fuel e.
  CL_unwrapIdDefs findQ fuel (CL_Expr_instantiate1 e v k) = CL_Expr_instantiate1 (CL_unwrapIdDefs findQ fuel e) v k \/
  CL_Expr_getAppFn (CL_unwrapIdDefs findQ fuel e) = CL_Expr_bvar k
Proof
  ntac 3 gen_tac >> Induct_on `fuel` >- simp [CL_unwrapIdDefs_def] >>
  gen_tac >>
  Cases_on `?c us. CL_Expr_getAppFn e = CL_Expr_const c us`
  >- (gvs [] >>
      qspecl_then [`v`,`k`,`c`,`us`,`e`] mp_tac CL_getApp_instantiate1_of_const >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      simp [CL_unwrapIdDefs_def] >>
      Cases_on `findQ c` >> simp [] >>
      rename1 `findQ c = SOME ci` >> Cases_on `ci` >> simp [] >>
      rename1 `findQ c = SOME (CL_ConstantInfo_defnInfo cv body hint)` >> Cases_on `CL_lamProjQ 0 body` >> simp [] >>
      rename1 `CL_lamProjQ 0 body = SOME p` >> PairCases_on `p` >>
      simp [CL_getD_map_instantiate1_all] >> rw [] >> metis_tac []) >>
  `!c us. CL_Expr_getAppFn e <> CL_Expr_const c us` by metis_tac [] >>
  `CL_unwrapIdDefs findQ (SUC fuel) e = e` by
    (Cases_on `CL_Expr_getAppFn e` >> gvs [CL_unwrapIdDefs_def] >> metis_tac []) >>
  Cases_on `CL_Expr_getAppFn e = CL_Expr_bvar k` >> simp [] >>
  `!c us. CL_Expr_getAppFn (CL_Expr_instantiate1 e v k) <> CL_Expr_const c us`
    by metis_tac [CL_getAppFn_instantiate1_not_const] >>
  Cases_on `CL_Expr_getAppFn (CL_Expr_instantiate1 e v k)` >>
  gvs [CL_unwrapIdDefs_def] >> metis_tac []
QED

(* Lean: ConLeche.unwrapIdDefs_instantiate1.lamProj?_lt  Verify_PropReadInst.lean:118 *)
Theorem CL_unwrapIdDefs_instantiate1_lamProjQ_lt:
  !k0 e kk j. CL_lamProjQ k0 e = SOME (kk,j) ==> j < kk
Proof
  rpt gen_tac >> qid_spec_tac `k0` >> Induct_on `e` >>
  rw [CL_lamProjQ_def] >> gvs [] >> metis_tac []
QED

Theorem CL_peelPisW_succ_unwrap[local]:
  !findQ n e. CL_peelPisW findQ (SUC n) e =
    (case CL_unwrapIdDefs findQ 4 e of
       CL_Expr_forallE _ b => CL_peelPisW findQ n b
     | _ => NONE)
Proof
  rpt gen_tac >> Cases_on `e` >> rewrite_tac [CL_peelPisW_def] >> TRY REFL_TAC >>
  rewrite_tac [numLib.DECIDE ``4 = SUC 3``, Once CL_unwrapIdDefs_def,
               CL_Expr_getAppFn_def] >> simp []
QED

(* Lean: ConLeche.peelPisW_sort_instantiate1  Verify_PropReadInst.lean:130 *)
Theorem CL_peelPisW_sort_instantiate1:
  !findQ v n e k u. CL_peelPisW findQ n e = SOME (CL_Expr_sort u) ==>
  CL_peelPisW findQ n (CL_Expr_instantiate1 e v k) = SOME (CL_Expr_sort u)
Proof
  ntac 2 gen_tac >> Induct_on `n`
  >- (rw [CL_peelPisW_def] >>
      qspecl_then [`findQ`,`v`,`k`,`4`,`e`] mp_tac CL_unwrapIdDefs_instantiate1 >>
      simp [CL_Expr_instantiate1_def, CL_Expr_getAppFn_def]) >>
  rpt gen_tac >> rewrite_tac [CL_peelPisW_succ_unwrap] >>
  disch_tac >>
  qspecl_then [`findQ`,`v`,`k`,`4`,`e`] mp_tac CL_unwrapIdDefs_instantiate1 >>
  Cases_on `CL_unwrapIdDefs findQ 4 e` >>
  gvs [CL_Expr_getAppFn_def, CL_Expr_instantiate1_def]
QED

Theorem CL_residualPW_sort_inv[local]:
  !oo pw. CL_residualPW oo = SOME pw ==>
    ?u. oo = SOME (CL_Expr_sort u) /\ pw = CL_Level_zeronessOf u
Proof
  rpt gen_tac >> Cases_on `oo` >> simp [CL_residualPW_def] >>
  rename1 `CL_residualPW (SOME e) = SOME pw` >>
  Cases_on `e` >> simp [CL_residualPW_def]
QED

(* Lean: ConLeche.residualPW_peelPisW_instantiate1  Verify_PropReadInst.lean:158 *)
Theorem CL_residualPW_peelPisW_instantiate1:
  !findQ v n e k pw. CL_residualPW (CL_peelPisW findQ n e) = SOME pw ==>
  CL_residualPW (CL_peelPisW findQ n (CL_Expr_instantiate1 e v k)) = SOME pw
Proof
  rpt strip_tac >> drule_then strip_assume_tac CL_residualPW_sort_inv >>
  qspecl_then [`findQ`,`v`,`n`,`e`,`k`,`u`] mp_tac CL_peelPisW_sort_instantiate1 >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  simp [CL_residualPW_def]
QED

(* Lean: ConLeche.binderDom_instantiate1  Verify_PropReadInst.lean:167 *)
Theorem CL_binderDom_instantiate1:
  !v j e k D. CL_Expr_binderDom j e = SOME D ==> CL_Expr_binderDom j (CL_Expr_instantiate1 e v k) = SOME (CL_Expr_instantiate1 D v (k + j))
Proof
  gen_tac >> Induct_on `j` >> rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_binderDom_def, CL_Expr_instantiate1_def] >>
  rpt strip_tac >> gvs [] >>
  rename1 `CL_Expr_binderDom j body = SOME D` >>
  first_x_assum (qspecl_then [`body`,`k + 1`,`D`] mp_tac) >>
  simp [ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.numArgs_instantiate1  Verify_PropReadInst.lean:185 *)
Theorem CL_numArgs_instantiate1:
  !v k e. CL_Expr_getAppFn e <> CL_Expr_bvar k ==> CL_Expr_numArgs (CL_Expr_instantiate1 e v k) = CL_Expr_numArgs e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_numArgs_def, CL_Expr_instantiate1_def] >>
  rw [CL_Expr_numArgs_def]
QED

(* Lean: ConLeche.numArgs_instantiate1_head  Verify_PropReadInst.lean:200 *)
Theorem CL_numArgs_instantiate1_head:
  !i t k e. CL_Expr_getAppFn e = CL_Expr_bvar k ==>
  CL_Expr_numArgs (CL_Expr_instantiate1 e (CL_Expr_fvar i t) k) = CL_Expr_numArgs e /\ CL_Expr_getAppFn (CL_Expr_instantiate1 e (CL_Expr_fvar i t) k) = CL_Expr_fvar i t
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_numArgs_def, CL_Expr_instantiate1_def] >>
  rw [CL_Expr_getAppFn_def, CL_Expr_numArgs_def] >> metis_tac []
QED

(* Lean: ConLeche.getAppFn_instantiate1_of_ne  Verify_PropReadInst.lean:216 *)
Theorem CL_getAppFn_instantiate1_of_ne:
  !v k e. CL_Expr_getAppFn e <> CL_Expr_bvar k ==> CL_Expr_getAppFn (CL_Expr_instantiate1 e v k) = CL_Expr_instantiate1 (CL_Expr_getAppFn e) v k
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_instantiate1_def] >>
  rw [CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.typeSortPWGo_eq_head  Verify_PropReadInst.lean:232 *)
Theorem CL_typeSortPWGo_eq_head:
  !findQ root d X. (!ty b. X <> CL_Expr_forallE ty b) ==> (!u. X <> CL_Expr_sort u) ==>
  CL_typeSortPWGo findQ root X d = CL_headTypePW findQ root d (CL_Expr_getAppFn X) (CL_Expr_numArgs X)
Proof
  rpt gen_tac >> Cases_on `X` >> simp [CL_typeSortPWGo_def] >> metis_tac []
QED
