Theory CL_Verify_PropReadInst_3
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
  CL_Verify_EnvWF_1 CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.binderDom_instantiateLevelParams  Verify_PropReadInst.lean:482 *)
Theorem CL_binderDom_instantiateLevelParams:
  !ks us k e. CL_Expr_binderDom k (CL_Expr_instantiateLevelParams ks us e) = OPTION_MAP (CL_Expr_instantiateLevelParams ks us) (CL_Expr_binderDom k e)
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  Cases_on `k` >> simp [CL_Expr_instantiateLevelParams_def, CL_Expr_binderDom_def]
QED

(* Lean: ConLeche.numArgs_instantiateLevelParams  Verify_PropReadInst.lean:490 *)
Theorem CL_numArgs_instantiateLevelParams:
  !ks us e. CL_Expr_numArgs (CL_Expr_instantiateLevelParams ks us e) = CL_Expr_numArgs e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_numArgs_def]
QED

(* Lean: ConLeche.allLevelParamsDefined_getAppArgs  Verify_PropReadInst.lean:495 *)
Theorem CL_allLevelParamsDefined_getAppArgs:
  !ps e. CL_Expr_allLevelParamsDefined ps e ==> !a. MEM a (CL_Expr_getAppArgs e) ==> CL_Expr_allLevelParamsDefined ps a
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppArgs_def, CL_Expr_allLevelParamsDefined_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.allLevelParamsDefined_getD  Verify_PropReadInst.lean:509 *)
Theorem CL_allLevelParamsDefined_getD:
  !ps e. CL_Expr_allLevelParamsDefined ps e ==> !i. CL_Expr_allLevelParamsDefined ps (CL_List_getD (CL_Expr_getAppArgs e) i e)
Proof
  rpt strip_tac >> simp [CL_List_getD_def] >>
  Cases_on `oEL i (CL_Expr_getAppArgs e)` >> simp [CL_Option_getD_def] >>
  metis_tac [CL_allLevelParamsDefined_getAppArgs, oEL_EQ_EL, MEM_EL]
QED

(* Lean: ConLeche.allLevelParamsDefined_unwrapIdDefs  Verify_PropReadInst.lean:517 *)
Theorem CL_allLevelParamsDefined_unwrapIdDefs:
  !findQ ps fuel e. CL_Expr_allLevelParamsDefined ps e ==> CL_Expr_allLevelParamsDefined ps (CL_unwrapIdDefs findQ fuel e)
Proof
  ntac 2 gen_tac >> Induct_on `fuel` >> simp [CL_unwrapIdDefs_def] >>
  rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> gvs [] >>
  metis_tac [CL_allLevelParamsDefined_getD]
QED

(* Lean: ConLeche.allLevelParamsDefined_peelPisW  Verify_PropReadInst.lean:535 *)
Theorem CL_allLevelParamsDefined_peelPisW:
  !findQ ps n e r. CL_Expr_allLevelParamsDefined ps e ==> CL_peelPisW findQ n e = SOME r ==> CL_Expr_allLevelParamsDefined ps r
Proof
  ntac 2 gen_tac >> Induct_on `n` >-
    (simp [CL_peelPisW_def] >> metis_tac [CL_allLevelParamsDefined_unwrapIdDefs]) >>
  rpt strip_tac >>
  `CL_Expr_allLevelParamsDefined ps (CL_unwrapIdDefs findQ 4 e)` by
    metis_tac [CL_allLevelParamsDefined_unwrapIdDefs] >>
  qpat_x_assum `CL_peelPisW _ _ _ = _`
    (mp_tac o REWRITE_RULE [ADD1, CL_peelPisW_succ_eq]) >>
  Cases_on `CL_unwrapIdDefs findQ 4 e` >>
  gvs [CL_Expr_allLevelParamsDefined_def] >> metis_tac []
QED

(* Lean: ConLeche.headTypePW_instantiateLevelParams  Verify_PropReadInst.lean:558 *)
Theorem CL_headTypePW_instantiateLevelParams:
  !env. CL_EnvWF env ==> !ks us root d h n pw.
  CL_headTypePW (CL_Env_findQ env) root d h n = SOME pw ==>
  CL_headTypePW (CL_Env_findQ env) (CL_Expr_instantiateLevelParams ks us root) d (CL_Expr_instantiateLevelParams ks us h) n = SOME (CL_Level_substPW ks us pw)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> Cases_on `h` >>
  simp [CL_headTypePW_def, CL_Expr_instantiateLevelParams_def] >| [
    rw [CL_binderDom_instantiateLevelParams] >>
    BasicProvers.EVERY_CASE_TAC >> gvs [CL_peelPisW_instantiateLevelParams,
                          CL_residualPW_map_instantiateLevelParams],
    simp [CL_peelPisW_instantiateLevelParams, CL_residualPW_map_instantiateLevelParams],
    rename1 `CL_Env_findQ env name` >>
    Cases_on `CL_Env_findQ env name` >> simp [] >>
    rename1 `CL_Env_findQ env name = SOME ci` >>
    qabbrev_tac `cv = CL_ConstantInfo_toConstantVal ci` >>
    Cases_on `LENGTH l = LENGTH cv.levelParams` >> simp [] >>
    Cases_on `CL_residualPW (CL_peelPisW (CL_Env_findQ env) n cv.type)` >> simp [] >>
    rpt strip_tac >>
    `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
    `CL_ConstWF env ci` by fs [CL_EnvWF_def] >>
    `CL_Expr_allLevelParamsDefined cv.levelParams cv.type` by
       (qunabbrev_tac `cv` >> fs [CL_ConstWF_def]) >>
    drule CL_residualPW_some_inv >> strip_tac >>
    `CL_Level_allParamsDefined cv.levelParams u` by
      (drule_all CL_allLevelParamsDefined_peelPisW >>
       simp [CL_Expr_allLevelParamsDefined_def]) >>
    metis_tac [CL_Level_substPW_comp, CL_Level_zeronessOf_paramsDefined]
  ]
QED

(* Lean: ConLeche.typeSortPWGo_instantiateLevelParams_head  Verify_PropReadInst.lean:610 *)
Theorem CL_typeSortPWGo_instantiateLevelParams_head:
  !env. CL_EnvWF env ==> !ks us root X d pw.
  (!ty b. X <> CL_Expr_forallE ty b) ==> (!u. X <> CL_Expr_sort u) ==>
  CL_typeSortPWGo (CL_Env_findQ env) root X d = SOME pw ==>
  CL_typeSortPWGo (CL_Env_findQ env) (CL_Expr_instantiateLevelParams ks us root) (CL_Expr_instantiateLevelParams ks us X) d = SOME (CL_Level_substPW ks us pw)
Proof
  rpt strip_tac >>
  `!ty b. CL_Expr_instantiateLevelParams ks us X <> CL_Expr_forallE ty b` by
    (Cases_on `X` >> fs [CL_Expr_instantiateLevelParams_def]) >>
  `!u. CL_Expr_instantiateLevelParams ks us X <> CL_Expr_sort u` by
    (Cases_on `X` >> fs [CL_Expr_instantiateLevelParams_def]) >>
  simp [CL_typeSortPWGo_eq_head, CL_Expr_getAppFn_instantiateLevelParams,
        CL_numArgs_instantiateLevelParams] >>
  irule CL_headTypePW_instantiateLevelParams >> simp [] >>
  qpat_x_assum `CL_typeSortPWGo _ _ _ _ = SOME pw` mp_tac >>
  simp [CL_typeSortPWGo_eq_head]
QED

(* Lean: ConLeche.typeSortPWGo_instantiateLevelParams  Verify_PropReadInst.lean:629 *)
Theorem CL_typeSortPWGo_instantiateLevelParams:
  !env. CL_EnvWF env ==> !ks us root X d pw.
  CL_typeSortPWGo (CL_Env_findQ env) root X d = SOME pw ==>
  CL_typeSortPWGo (CL_Env_findQ env) (CL_Expr_instantiateLevelParams ks us root) (CL_Expr_instantiateLevelParams ks us X) d = SOME (CL_Level_substPW ks us pw)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `X` >>
  TRY (rpt strip_tac >>
    irule CL_typeSortPWGo_instantiateLevelParams_head >> simp [] >> NO_TAC) >>
  simp [CL_typeSortPWGo_def, CL_Expr_instantiateLevelParams_def] >>
  TRY (simp [CL_Level_substPW_def, CL_PropWhen_bindZ_def] >> NO_TAC) >>
  metis_tac []
QED

(* Lean: ConLeche.typeSortPW_instantiateLevelParams  Verify_PropReadInst.lean:654 *)
Theorem CL_typeSortPW_instantiateLevelParams:
  !env. CL_EnvWF env ==> !ks us TT pw. CL_typeSortPW (CL_Env_findQ env) TT = SOME pw ==>
  CL_typeSortPW (CL_Env_findQ env) (CL_Expr_instantiateLevelParams ks us TT) = SOME (CL_Level_substPW ks us pw)
Proof
  simp [CL_typeSortPW_def] >> metis_tac [CL_typeSortPWGo_instantiateLevelParams]
QED
