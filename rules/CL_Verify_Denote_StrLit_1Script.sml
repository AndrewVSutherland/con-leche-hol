Theory CL_Verify_Denote_StrLit_1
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
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.char_shape  Verify_Denote_StrLit.lean:28 *)
Theorem CL_Verify_char_shape:
  !env. CL_strLitSupported env ==>
    ?ci. CL_Env_findQ env CL_charName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
         (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)
Proof
  rw [CL_strLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_charName` >> fs [CL_charTyOk_def, NULL_EQ]
QED

(* Lean: ConLeche.Verify.charOfNat_shape  Verify_Denote_StrLit.lean:42 *)
Theorem CL_Verify_charOfNat_shape:
  !env. CL_strLitSupported env ==>
    ?ci. CL_Env_findQ env CL_charOfNatName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
         (CL_ConstantInfo_toConstantVal ci).type =
           CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_charName [])
Proof
  rw [CL_strLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_charOfNatName` >>
  qpat_x_assum `CL_charOfNatTyOk _` mp_tac >>
  simp [CL_charOfNatTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.PURE_CASE_TAC >> fs [])
QED

(* Lean: ConLeche.Verify.stringOfList_shape  Verify_Denote_StrLit.lean:63 *)
Theorem CL_Verify_stringOfList_shape:
  !env. CL_strLitSupported env ==>
    ?ci. CL_Env_findQ env CL_stringOfListName = SOME ci /\
         (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
         (CL_ConstantInfo_toConstantVal ci).type =
           CL_Expr_forallE
             (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_zero]) (CL_Expr_const CL_charName []))
             (CL_Expr_const CL_stringName [])
Proof
  rw [CL_strLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_stringOfListName` >>
  qpat_x_assum `CL_stringOfListTyOk _` mp_tac >>
  simp [CL_stringOfListTyOk_def, NULL_EQ] >>
  rpt (BasicProvers.PURE_CASE_TAC >> fs [])
QED

(* Lean: ConLeche.Verify.listNil_shape  Verify_Denote_StrLit.lean:95 *)
Theorem CL_Verify_listNil_shape:
  !env. CL_strLitSupported env ==>
    ?ci p. CL_Env_findQ env CL_listNilName = SOME ci /\
           (CL_ConstantInfo_toConstantVal ci).levelParams = [p] /\
           (CL_ConstantInfo_toConstantVal ci).type =
             CL_Expr_forallE
               (CL_Expr_sort (CL_Level_succ (CL_Level_param p)))
               (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param p]) (CL_Expr_bvar 0))
Proof
  rw [CL_strLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_listNilName` >>
  qpat_x_assum `CL_listNilTyOk _` mp_tac >>
  simp [CL_listNilTyOk_def] >>
  rpt (BasicProvers.PURE_CASE_TAC >> fs [])
QED

(* Lean: ConLeche.Verify.listCons_shape  Verify_Denote_StrLit.lean:119 *)
Theorem CL_Verify_listCons_shape:
  !env. CL_strLitSupported env ==>
    ?ci p. CL_Env_findQ env CL_listConsName = SOME ci /\
           (CL_ConstantInfo_toConstantVal ci).levelParams = [p] /\
           (CL_ConstantInfo_toConstantVal ci).type =
             CL_Expr_forallE
               (CL_Expr_sort (CL_Level_succ (CL_Level_param p)))
               (CL_Expr_forallE (CL_Expr_bvar 0)
                 (CL_Expr_forallE
                   (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param p]) (CL_Expr_bvar 1))
                   (CL_Expr_app (CL_Expr_const CL_listName [CL_Level_param p]) (CL_Expr_bvar 2))))
Proof
  rw [CL_strLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_listConsName` >>
  qpat_x_assum `CL_listConsTyOk _` mp_tac >>
  PURE_REWRITE_TAC [CL_listConsTyOk_def] >> simp [] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> fs [])
QED
