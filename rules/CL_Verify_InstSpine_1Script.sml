Theory CL_Verify_InstSpine_1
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
  CL_Kernel_ExprOps_1 CL_Verify_InstList_1 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instSpine_eq_instSeq  Verify_InstSpine.lean:25 *)
Theorem CL_Expr_instSpine_eq_instSeq:
  !args t e. CL_Expr_instSpine args t e = CL_Expr_instSeq args t e
Proof
  Induct >> simp [CL_Expr_instSpine_def, CL_Expr_instSeq_def]
QED

(* Lean: ConLeche.instSpine_WScoped  Verify_InstSpine.lean:44 *)
Theorem CL_instSpine_WScoped:
  !d args t e. CL_Expr_WScoped d e ==>
    (!a. MEM a args ==> CL_Expr_WScoped d a) ==>
    CL_Expr_WScoped d (CL_Expr_instSpine args t e)
Proof
  gen_tac >> Induct_on `args` >> simp [CL_Expr_instSpine_def] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.instSpine_closed  Verify_InstSpine.lean:56 *)
Theorem CL_instSpine_closed:
  !args e. (!a. MEM a args ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Expr_looseBVarsBounded (LENGTH args) e ==>
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instSpine args (LENGTH args - 1) e)
Proof
  Induct_on `args` >> simp [CL_Expr_instSpine_def, ADD1] >>
  metis_tac [CL_Expr_looseBVarsBounded_instantiate1_gen]
QED

(* Lean: ConLeche.fvarLeaves_instSpine  Verify_InstSpine.lean:81 *)
Theorem CL_fvarLeaves_instSpine:
  !args t e l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instSpine args t e)) ==>
    MEM l (CL_Expr_fvarLeaves e) \/
    (?a. MEM a args /\ MEM l (CL_Expr_fvarLeaves a))
Proof
  Induct_on `args` >> simp [CL_Expr_instSpine_def] >>
  metis_tac [CL_Expr_fvarLeaves_instantiate1]
QED

(* Lean: ConLeche.instantiateList_reverse_eq_instSpine  Verify_InstSpine.lean:231 *)
Theorem CL_instantiateList_reverse_eq_instSpine:
  !args e. CL_Expr_instantiateList e (REVERSE args) 0 =
    CL_Expr_instSpine args (LENGTH args - 1) e
Proof
  Cases >- simp [CL_Expr_instSpine_def, CL_Expr_instantiateList_nil] >>
  rpt gen_tac >> ONCE_REWRITE_TAC [EQ_SYM_EQ] >>
  irule CL_Expr_instSpine_eq_instantiateList >> simp [ADD1]
QED

(* Lean: ConLeche.unitFieldTele_eq  Verify_InstSpine.lean:239 *)
Theorem CL_unitFieldTele_eq:
  !cty n args. CL_unitFieldTele cty n args =
    OPTION_MAP (CL_Expr_instSpine args (LENGTH args - 1)) (CL_Expr_peelPis n cty)
Proof
  rpt gen_tac >> Cases_on `CL_Expr_peelPis n cty` >>
  simp [CL_unitFieldTele_def, CL_instantiateList_reverse_eq_instSpine]
QED

(* Lean: ConLeche.hasFvar_peelPis  Verify_InstSpine.lean:248 *)
Theorem CL_hasFvar_peelPis:
  !n e r. ~CL_Expr_hasFvar e ==> CL_Expr_peelPis n e = SOME r ==> ~CL_Expr_hasFvar r
Proof
  Induct_on `n` >- simp [CL_Expr_peelPis_def] >>
  gen_tac >> Cases_on `e` >> fs [CL_Expr_peelPis_def, CL_Expr_hasFvar_def] >>
  metis_tac []
QED

(* Lean: ConLeche.unitFieldTele_WScoped  Verify_InstSpine.lean:274 *)
Theorem CL_unitFieldTele_WScoped:
  !d cty tele n args. ~CL_Expr_hasFvar cty ==>
    (!a. MEM a args ==> CL_Expr_WScoped d a) ==>
    CL_unitFieldTele cty n args = SOME tele ==> CL_Expr_WScoped d tele
Proof
  rpt gen_tac >> rewrite_tac [CL_unitFieldTele_eq] >>
  Cases_on `CL_Expr_peelPis n cty` >> simp [] >>
  metis_tac [CL_hasFvar_peelPis, CL_Expr_WScoped_of_not_hasFvar, CL_instSpine_WScoped]
QED

(* Lean: ConLeche.unitLikeShape_some  Verify_InstSpine.lean:287 *)
Theorem CL_unitLikeShape_some:
  !env w tele n. CL_unitLikeShape env w = SOME (tele,n) ==>
    ?SS us (cvS:CL_ConstantVal) caps (tbl:CL_ProjTable) (cvC:CL_ConstantVal) nPc nFc Tc.
      CL_Expr_getAppFn w = CL_Expr_const SS us /\
      CL_Env_findQ env SS = SOME (CL_ConstantInfo_indInfo cvS caps) /\
      caps.eta /\
      LENGTH us = LENGTH cvS.levelParams /\
      CL_Env_findTableQ env SS = SOME tbl /\
      LENGTH (CL_Expr_getAppArgs w) = tbl.numParams /\
      CL_Env_findQ env tbl.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc Tc) /\
      n = tbl.numFields /\
      CL_unitFieldTele (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type)
        tbl.numParams (CL_Expr_getAppArgs w) = SOME tele
Proof
  rpt gen_tac >> rewrite_tac [CL_unitLikeShape_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs []) >> rpt strip_tac >> fs [] >> metis_tac []
QED
