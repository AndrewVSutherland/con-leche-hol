Theory CL_Verify_InferLemmas_2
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
  CL_Kernel_ExprOps_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_InferLemmas_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natLitToConstructor_WScoped  Verify_InferLemmas.lean:2312 *)
Theorem CL_natLitToConstructor_WScoped:
  !n d. CL_Expr_WScoped d (CL_natLitToConstructor n)
Proof
  Cases >> simp [CL_natLitToConstructor_def, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.natOpResult_shape  Verify_InferLemmas.lean:2405 *)
Theorem CL_natOpResult_shape:
  !c a b e2. CL_natOpResult c a b = SOME e2 ==>
    (?n. e2 = CL_Expr_lit (CL_Literal_natVal n)) \/
    (?bn. e2 = CL_Expr_const bn [])
Proof
  rpt gen_tac >> simp [CL_natOpResult_def] >>
  rpt (IF_CASES_TAC >> fs []) >> rw [] >> simp []
QED

Theorem unfoldDefinition_value_noFvar[local]:
  !env n cv value hint. CL_EnvWF env ==>
    CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv value hint) ==>
    ~CL_Expr_hasFvar value
Proof
  rpt gen_tac >> strip_tac >> disch_then (mp_tac o MATCH_MP CL_Env_findQ_mem) >>
  fs [CL_EnvWF_def] >>
  qpat_x_assum `!c. MEM c _ ==> CL_ConstWF _ c` (fn th =>
    disch_then (mp_tac o MATCH_MP th)) >>
  simp [CL_ConstWF_def]
QED

(* Lean: ConLeche.unfoldDefinition_WScoped  Verify_InferLemmas.lean:2558 *)
Theorem CL_unfoldDefinition_WScoped:
  !env. CL_EnvWF env ==>
    !d e e2. CL_unfoldDefinition env e = SOME e2 ==>
      CL_Expr_WScoped d e ==> CL_Expr_WScoped d e2
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_unfoldDefinition_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >>
  rpt (IF_CASES_TAC >> fs []) >>
  rw [] >> irule CL_Expr_WScoped_mkAppN >> conj_tac >>
  TRY (irule CL_Expr_WScoped_of_not_hasFvar >>
       simp [CL_Expr_hasFvar_instantiateLevelParams] >>
       metis_tac [unfoldDefinition_value_noFvar]) >>
  metis_tac [CL_Expr_WScoped_getAppArgs]
QED
