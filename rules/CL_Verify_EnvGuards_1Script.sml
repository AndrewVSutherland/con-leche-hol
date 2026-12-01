Theory CL_Verify_EnvGuards_1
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
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1 CL_Verify_EnvWF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_literal_find_entry[local]:
  !cs n c. FIND (\x. CL_ConstantInfo_name x = n) cs = SOME c ==>
    CL_ConstantInfo_name c = n /\ MEM c cs
Proof
  Induct >> simp [FIND_thm] >> rw [] >> gvs [] >> metis_tac []
QED

Theorem CL_literal_env_entry[local]:
  !env n c. CL_Env_findQ env n = SOME c ==>
    CL_ConstantInfo_name c = n /\ MEM c env.consts
Proof
  metis_tac [CL_Env_findQ_def, CL_literal_find_entry]
QED

val lit_name_simps = [CL_Str_11,
  CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
  CL_stringName_def, CL_stringOfListName_def, CL_listName_def,
  CL_listNilName_def, CL_listConsName_def, CL_charName_def,
  CL_charOfNatName_def];

Theorem CL_natLit_shape_guards[local]:
  (CL_ConstantInfo_name (CL_ConstantInfo_indInfo cv caps) = CL_natName /\
   CL_litShapeOk (CL_ConstantInfo_indInfo cv caps) ==> CL_natIndOk (SOME (CL_ConstantInfo_indInfo cv caps))) /\
  (CL_ConstantInfo_name (CL_ConstantInfo_ctorInfo cv i j TT) = CL_natZeroName /\
   CL_litShapeOk (CL_ConstantInfo_ctorInfo cv i j TT) ==> CL_natZeroOk (SOME (CL_ConstantInfo_ctorInfo cv i j TT))) /\
  (CL_ConstantInfo_name (CL_ConstantInfo_ctorInfo cv i j TT) = CL_natSuccName /\
   CL_litShapeOk (CL_ConstantInfo_ctorInfo cv i j TT) ==> CL_natSuccOk (SOME (CL_ConstantInfo_ctorInfo cv i j TT)))
Proof
  rpt conj_tac >> strip_tac >>
  qpat_x_assum ‘CL_litShapeOk _’ mp_tac >>
  ASM_REWRITE_TAC [CL_litShapeOk_def] >>
  simp ([CL_ConstantInfo_toConstantVal_def,
         CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def] @ lit_name_simps)
QED

(* Lean: ConLeche.natLitSupported_of_shapes  Verify_EnvGuards.lean:26 *)
Theorem CL_natLitSupported_of_shapes:
  (!n c. CL_Env_findQ env n = SOME c ==> CL_litShapeOk c) ==>
  CL_NatKinds env ==> CL_natLitStored env ==> CL_natLitSupported env
Proof
  rw [CL_natLitSupported_def, CL_natLitStored_def, CL_NatKinds_def, IS_SOME_EXISTS] >>
  metis_tac [CL_literal_env_entry, CL_natLit_shape_guards]
QED

Theorem CL_strLit_shape_guards[local]:
  (CL_ConstantInfo_name c = CL_stringName /\
   CL_litShapeOk c ==> CL_stringTyOk (SOME c)) /\
  (CL_ConstantInfo_name c = CL_stringOfListName /\
   CL_litShapeOk c ==> CL_stringOfListTyOk (SOME c)) /\
  (CL_ConstantInfo_name c = CL_listName /\
   CL_litShapeOk c ==> CL_listTyOk (SOME c)) /\
  (CL_ConstantInfo_name c = CL_listNilName /\
   CL_litShapeOk c ==> CL_listNilTyOk (SOME c)) /\
  (CL_ConstantInfo_name c = CL_listConsName /\
   CL_litShapeOk c ==> CL_listConsTyOk (SOME c)) /\
  (CL_ConstantInfo_name c = CL_charName /\
   CL_litShapeOk c ==> CL_charTyOk (SOME c)) /\
  (CL_ConstantInfo_name c = CL_charOfNatName /\
   CL_litShapeOk c ==> CL_charOfNatTyOk (SOME c))
Proof
  rpt conj_tac >> strip_tac >>
  qpat_x_assum ‘CL_litShapeOk _’ mp_tac >>
  ASM_REWRITE_TAC [CL_litShapeOk_def] >>
  simp lit_name_simps
QED

(* Lean: ConLeche.strLitSupported_of_shapes  Verify_EnvGuards.lean:46 *)
Theorem CL_strLitSupported_of_shapes:
  (!n c. CL_Env_findQ env n = SOME c ==> CL_litShapeOk c) ==>
  CL_NatKinds env ==> CL_strLitStored env ==> CL_strLitSupported env
Proof
  rw [CL_strLitSupported_def, CL_strLitStored_def, IS_SOME_EXISTS] >>
  metis_tac [CL_natLitSupported_of_shapes, CL_literal_env_entry, CL_strLit_shape_guards]
QED

(* Lean: ConLeche.natLitSupported_of_stored  Verify_EnvGuards.lean:74 *)
Theorem CL_natLitSupported_of_stored:
  CL_EnvWF env ==> CL_NatKinds env ==> CL_natLitStored env ==> CL_natLitSupported env
Proof
  rw [CL_EnvWF_def] >>
  irule CL_natLitSupported_of_shapes >>
  metis_tac [CL_literal_env_entry]
QED

(* Lean: ConLeche.strLitSupported_of_stored  Verify_EnvGuards.lean:78 *)
Theorem CL_strLitSupported_of_stored:
  CL_EnvWF env ==> CL_NatKinds env ==> CL_strLitStored env ==> CL_strLitSupported env
Proof
  rw [CL_EnvWF_def] >>
  irule CL_strLitSupported_of_shapes >>
  metis_tac [CL_literal_env_entry]
QED

Theorem CL_natLit_guard_inv[local]:
  (CL_natIndOk opt <=> ?(cv:CL_ConstantVal) caps.
     opt = SOME (CL_ConstantInfo_indInfo cv caps) /\
     cv.levelParams = [] /\ cv.type = CL_Expr_sort (CL_Level_succ CL_Level_zero)) /\
  (CL_natZeroOk opt <=> ?(cv:CL_ConstantVal) i j TT.
     opt = SOME (CL_ConstantInfo_ctorInfo cv i j TT) /\
     cv.levelParams = [] /\ cv.type = CL_Expr_const CL_natName []) /\
  (CL_natSuccOk opt <=> ?(cv:CL_ConstantVal) i j TT.
     opt = SOME (CL_ConstantInfo_ctorInfo cv i j TT) /\
     cv.levelParams = [] /\
     cv.type = CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName []))
Proof
  Cases_on ‘opt’ >> simp [CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def] >>
  Cases_on ‘x’ >> simp [CL_natIndOk_def, CL_natZeroOk_def, CL_natSuccOk_def, NULL_EQ] >>
  BasicProvers.EVERY_CASE_TAC >> gvs []
QED

(* Lean: ConLeche.natLitSupported_inv  Verify_EnvGuards.lean:82 *)
Theorem CL_natLitSupported_inv:
  CL_natLitSupported env ==>
  ?(cv:CL_ConstantVal) caps (cv0:CL_ConstantVal) i0 j0 T0 (cv1:CL_ConstantVal) i1 j1 T1.
    CL_Env_findQ env CL_natName = SOME (CL_ConstantInfo_indInfo cv caps) /\
    CL_Env_findQ env CL_natZeroName = SOME (CL_ConstantInfo_ctorInfo cv0 i0 j0 T0) /\
    CL_Env_findQ env CL_natSuccName = SOME (CL_ConstantInfo_ctorInfo cv1 i1 j1 T1) /\
    cv.levelParams = [] /\ cv0.levelParams = [] /\ cv1.levelParams = [] /\
    cv.type = CL_Expr_sort (CL_Level_succ CL_Level_zero) /\
    cv0.type = CL_Expr_const CL_natName [] /\
    cv1.type = CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName [])
Proof
  rw [CL_natLitSupported_def, CL_natLit_guard_inv] >> metis_tac []
QED
