Theory CL_Verify_EnvGuards_2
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
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1 CL_Verify_EnvWF_1 CL_Verify_EnvGuards_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem string_guard_shape[local]:
  CL_stringTyOk opt ==>
  ?ciS. opt = SOME ciS /\
    ((CL_ConstantInfo_toConstantVal ciS):CL_ConstantVal).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciS).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)
Proof
  Cases_on `opt` >> simp [CL_stringTyOk_def, NULL_EQ]
QED

Theorem stringOfList_guard_shape[local]:
  CL_stringOfListTyOk opt ==>
  ?ciO. opt = SOME ciO /\
    ((CL_ConstantInfo_toConstantVal ciO):CL_ConstantVal).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciO).type =
      CL_Expr_forallE (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_zero])
                                  (CL_Expr_const CL_charName []))
                      (CL_Expr_const CL_stringName [])
Proof
  Cases_on `opt` >> simp [CL_stringOfListTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs [])
QED

Theorem list_guard_shape[local]:
  CL_listTyOk opt ==>
  ?ciL pL. opt = SOME ciL /\
    ((CL_ConstantInfo_toConstantVal ciL):CL_ConstantVal).levelParams = [pL] /\
    (CL_ConstantInfo_toConstantVal ciL).type =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_succ (CL_Level_param pL)))
                      (CL_Expr_sort (CL_Level_succ (CL_Level_param pL)))
Proof
  Cases_on `opt` >> simp [CL_listTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs [])
QED

Theorem listNil_guard_shape[local]:
  CL_listNilTyOk opt ==>
  ?ciN pN. opt = SOME ciN /\
    ((CL_ConstantInfo_toConstantVal ciN):CL_ConstantVal).levelParams = [pN] /\
    (CL_ConstantInfo_toConstantVal ciN).type =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_succ (CL_Level_param pN)))
                      (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param pN]) (CL_Expr_bvar 0))
Proof
  Cases_on `opt` >> simp [CL_listNilTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs [])
QED

Theorem listCons_guard_shape[local]:
  CL_listConsTyOk opt ==>
  ?ciC pC. opt = SOME ciC /\
    ((CL_ConstantInfo_toConstantVal ciC):CL_ConstantVal).levelParams = [pC] /\
    (CL_ConstantInfo_toConstantVal ciC).type =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_succ (CL_Level_param pC)))
        (CL_Expr_forallE (CL_Expr_bvar 0)
          (CL_Expr_forallE (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param pC]) (CL_Expr_bvar 1))
                           (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param pC]) (CL_Expr_bvar 2))))
Proof
  Cases_on `opt` >> simp [CL_listConsTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs [])
QED

Theorem char_guard_shape[local]:
  CL_charTyOk opt ==>
  ?ciH. opt = SOME ciH /\
    ((CL_ConstantInfo_toConstantVal ciH):CL_ConstantVal).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciH).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)
Proof
  Cases_on `opt` >> simp [CL_charTyOk_def, NULL_EQ]
QED

Theorem charOfNat_guard_shape[local]:
  CL_charOfNatTyOk opt ==>
  ?ciF. opt = SOME ciF /\
    ((CL_ConstantInfo_toConstantVal ciF):CL_ConstantVal).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciF).type =
      CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_charName [])
Proof
  Cases_on `opt` >> simp [CL_charOfNatTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs [])
QED

(* Lean: ConLeche.strLitSupported_inv  Verify_EnvGuards.lean:118 *)
Theorem CL_strLitSupported_inv:
  CL_strLitSupported env ==>
  CL_natLitSupported env /\
  ?ciS ciO ciL ciN ciC ciH ciF pL pN pC.
    CL_Env_findQ env CL_stringName = SOME ciS /\
    CL_Env_findQ env CL_stringOfListName = SOME ciO /\
    CL_Env_findQ env CL_listName = SOME ciL /\
    CL_Env_findQ env CL_listNilName = SOME ciN /\
    CL_Env_findQ env CL_listConsName = SOME ciC /\
    CL_Env_findQ env CL_charName = SOME ciH /\
    CL_Env_findQ env CL_charOfNatName = SOME ciF /\
    ((CL_ConstantInfo_toConstantVal ciS):CL_ConstantVal).levelParams = [] /\
    ((CL_ConstantInfo_toConstantVal ciO):CL_ConstantVal).levelParams = [] /\
    ((CL_ConstantInfo_toConstantVal ciL):CL_ConstantVal).levelParams = [pL] /\
    ((CL_ConstantInfo_toConstantVal ciN):CL_ConstantVal).levelParams = [pN] /\
    ((CL_ConstantInfo_toConstantVal ciC):CL_ConstantVal).levelParams = [pC] /\
    ((CL_ConstantInfo_toConstantVal ciH):CL_ConstantVal).levelParams = [] /\
    ((CL_ConstantInfo_toConstantVal ciF):CL_ConstantVal).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciS).type = CL_Expr_sort (CL_Level_succ CL_Level_zero) /\
    (CL_ConstantInfo_toConstantVal ciH).type = CL_Expr_sort (CL_Level_succ CL_Level_zero) /\
    (CL_ConstantInfo_toConstantVal ciO).type =
      CL_Expr_forallE (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_zero])
                                  (CL_Expr_const CL_charName []))
                      (CL_Expr_const CL_stringName []) /\
    (CL_ConstantInfo_toConstantVal ciL).type =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_succ (CL_Level_param pL)))
                      (CL_Expr_sort (CL_Level_succ (CL_Level_param pL))) /\
    (CL_ConstantInfo_toConstantVal ciN).type =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_succ (CL_Level_param pN)))
                      (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param pN]) (CL_Expr_bvar 0)) /\
    (CL_ConstantInfo_toConstantVal ciC).type =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_succ (CL_Level_param pC)))
        (CL_Expr_forallE (CL_Expr_bvar 0)
          (CL_Expr_forallE (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param pC]) (CL_Expr_bvar 1))
                           (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param pC]) (CL_Expr_bvar 2)))) /\
    (CL_ConstantInfo_toConstantVal ciF).type =
      CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_charName [])
Proof
  rw [CL_strLitSupported_def] >>
  imp_res_tac string_guard_shape >>
  imp_res_tac stringOfList_guard_shape >>
  imp_res_tac list_guard_shape >>
  imp_res_tac listNil_guard_shape >>
  imp_res_tac listCons_guard_shape >>
  imp_res_tac char_guard_shape >>
  imp_res_tac charOfNat_guard_shape >>
  metis_tac []
QED
