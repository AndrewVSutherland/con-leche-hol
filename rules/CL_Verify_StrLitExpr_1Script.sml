Theory CL_Verify_StrLitExpr_1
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
  CL_Kernel_ExprOps_1 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.strLitList  Verify_StrLitExpr.lean:23 *)
Definition CL_strLitList_def:
  (CL_strLitList [] =
    CL_Expr_app (CL_Expr_const CL_listNilName [CL_Level_zero])
                (CL_Expr_const CL_charName [])) /\
  (CL_strLitList (c::cs) =
    CL_Expr_app
      (CL_Expr_app
        (CL_Expr_app (CL_Expr_const CL_listConsName [CL_Level_zero])
                     (CL_Expr_const CL_charName []))
        (CL_Expr_app (CL_Expr_const CL_charOfNatName [])
                     (CL_Expr_lit (CL_Literal_natVal (CL_Char_toNat c)))))
      (CL_strLitList cs))
End

(* Lean: ConLeche.strLitList_foldr  Verify_StrLitExpr.lean:32 *)
Theorem CL_strLitList_foldr:
  !cs. FOLDR
    (\c e. CL_Expr_app
      (CL_Expr_app
        (CL_Expr_app (CL_Expr_const CL_listConsName [CL_Level_zero])
                     (CL_Expr_const CL_charName []))
        (CL_Expr_app (CL_Expr_const CL_charOfNatName [])
                     (CL_Expr_lit (CL_Literal_natVal (CL_Char_toNat c))))) e)
    (CL_Expr_app (CL_Expr_const CL_listNilName [CL_Level_zero])
                 (CL_Expr_const CL_charName [])) cs = CL_strLitList cs
Proof
  Induct >> simp [CL_strLitList_def]
QED

(* Lean: ConLeche.strLitToConstructor_eq  Verify_StrLitExpr.lean:42 *)
Theorem CL_strLitToConstructor_eq:
  !s. CL_strLitToConstructor s =
    CL_Expr_app (CL_Expr_const CL_stringOfListName []) (CL_strLitList s)
Proof
  simp [CL_strLitToConstructor_def, CL_strLitList_foldr]
QED

(* Lean: ConLeche.strLitList_hasFvar  Verify_StrLitExpr.lean:48 *)
Theorem CL_strLitList_hasFvar:
  !cs. ~CL_Expr_hasFvar (CL_strLitList cs)
Proof
  Induct >> simp [CL_strLitList_def, CL_Expr_hasFvar_def]
QED

(* Lean: ConLeche.strLitToConstructor_hasFvar  Verify_StrLitExpr.lean:54 *)
Theorem CL_strLitToConstructor_hasFvar:
  !s. ~CL_Expr_hasFvar (CL_strLitToConstructor s)
Proof
  simp [CL_strLitToConstructor_eq, CL_Expr_hasFvar_def, CL_strLitList_hasFvar]
QED

(* Lean: ConLeche.strLitList_looseBVarsBounded  Verify_StrLitExpr.lean:60 *)
Theorem CL_strLitList_looseBVarsBounded:
  !cs k. CL_Expr_looseBVarsBounded k (CL_strLitList cs)
Proof
  Induct >> simp [CL_strLitList_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.strLitToConstructor_looseBVars  Verify_StrLitExpr.lean:67 *)
Theorem CL_strLitToConstructor_looseBVars:
  !s k. CL_Expr_looseBVarsBounded k (CL_strLitToConstructor s)
Proof
  simp [CL_strLitToConstructor_eq, CL_Expr_looseBVarsBounded_def,
        CL_strLitList_looseBVarsBounded]
QED

(* Lean: ConLeche.strLitToConstructor_WScoped  Verify_StrLitExpr.lean:75 *)
Theorem CL_strLitToConstructor_WScoped:
  !s d. CL_Expr_WScoped d (CL_strLitToConstructor s)
Proof
  simp [CL_strLitToConstructor_eq, CL_Expr_WScoped_def] >>
  Induct >> simp [CL_strLitList_def, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.strLitList_fvarLeaves  Verify_StrLitExpr.lean:81 *)
Theorem CL_strLitList_fvarLeaves:
  !cs. CL_Expr_fvarLeaves (CL_strLitList cs) = []
Proof
  Induct >> simp [CL_strLitList_def, CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.strLitToConstructor_fvarLeaves  Verify_StrLitExpr.lean:88 *)
Theorem CL_strLitToConstructor_fvarLeaves:
  !s. CL_Expr_fvarLeaves (CL_strLitToConstructor s) = []
Proof
  simp [CL_strLitToConstructor_eq, CL_Expr_fvarLeaves_def, CL_strLitList_fvarLeaves]
QED
