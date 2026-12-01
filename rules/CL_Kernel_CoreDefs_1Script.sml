Theory CL_Kernel_CoreDefs_1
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

(* Lean: ConLeche.Expr.hasLooseBVar  Kernel_CoreDefs.lean:858 *)
Definition CL_Expr_hasLooseBVar_def:
  (CL_Expr_hasLooseBVar (i:num) (CL_Expr_bvar j) <=> i = j) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_fvar _ _) <=> F) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_sort _) <=> F) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_const _ _) <=> F) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_lit _) <=> F) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_app f a) <=>
    CL_Expr_hasLooseBVar i f \/ CL_Expr_hasLooseBVar i a) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_lam ty b) <=>
    CL_Expr_hasLooseBVar i ty \/ CL_Expr_hasLooseBVar (i + 1) b) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_forallE ty b) <=>
    CL_Expr_hasLooseBVar i ty \/ CL_Expr_hasLooseBVar (i + 1) b) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_letE t v b) <=>
    (CL_Expr_hasLooseBVar i t \/ CL_Expr_hasLooseBVar i v) \/
    CL_Expr_hasLooseBVar (i + 1) b) /\
  (CL_Expr_hasLooseBVar i (CL_Expr_proj _ _ e) <=> CL_Expr_hasLooseBVar i e)
End

(* Lean: ConLeche.etaRescueTable?_inv  Kernel_CoreDefs.lean:977 *)
Theorem CL_etaRescueTableQ_inv:
  CL_etaRescueTableQ tblQ ctor (cvj:CL_ConstantVal) (cvT:CL_ConstantVal) caps =
    SOME (tbl:CL_ProjTable) ==>
  tblQ = SOME tbl /\ caps.eta /\ tbl.ctor = ctor /\
  cvj.levelParams = cvT.levelParams
Proof
  Cases_on `tblQ` >> rewrite_tac [CL_etaRescueTableQ_def] >>
  TRY IF_CASES_TAC >> gvs []
QED
