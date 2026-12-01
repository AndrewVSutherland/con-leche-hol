Theory CL_Model_CtxOkKit_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1
  CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1 CL_Verify_Denote_VClosed_1
  CL_SetTheory_Derive_Universe_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_EnvWF_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_EnvPreds_1 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Pinned_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_WellDenotedTransport_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wScoped_of_leaves  Model_CtxOkKit.lean:90 *)
Theorem CL_Model_wScoped_of_leaves:
  CL_Expr_fvarsBelow d e ==>
  (!l. MEM l (CL_Expr_fvarLeaves e) ==> CL_Expr_fvarsBelow (FST l) (SND l)) ==>
  CL_Expr_WScoped d e
Proof
  qid_spec_tac `d` >> Induct_on `e` >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_WScoped_def,
        CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >>
  metis_tac [pairTheory.FST, pairTheory.SND]
QED

(* Lean: ConLeche.Model.CtxOk.toS  Model_CtxOkKit.lean:249 *)
Theorem CL_Model_CtxOk_toS:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOk L env m phi d Deltaa e ==>
  CL_Model_CtxOkS L env m phi d Deltaa e
Proof
  rw [CL_Model_CtxOk_def, CL_Model_CtxOkS_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOk.leavesGr  Model_CtxOkKit.lean:256 *)
Theorem CL_Model_CtxOk_leavesGr:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOk L env m phi d Deltaa e ==>
  (!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d e rho)
Proof
  rw [CL_Model_CtxOk_def, CL_Model_LeavesGr_def] >> metis_tac [optionTheory.SOME_11]
QED

(* Lean: ConLeche.Model.CtxOkS.length  Model_CtxOkKit.lean:268 *)
Theorem CL_Model_CtxOkS_length:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa e ==>
  LENGTH Deltaa = d
Proof
  simp [CL_Model_CtxOkS_def]
QED

Theorem fvarsBelow_from_leaf_bounds[local]:
  (!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l < d) ==>
  CL_Expr_fvarsBelow d e
Proof
  Induct_on `e` >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >>
  metis_tac [pairTheory.FST]
QED

(* Lean: ConLeche.Model.CtxOkS.wScoped  Model_CtxOkKit.lean:271 *)
Theorem CL_Model_CtxOkS_wScoped:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa e ==>
  CL_Expr_WScoped d e
Proof
  rw [CL_Model_CtxOkS_def] >> irule CL_Model_wScoped_of_leaves >>
  metis_tac [fvarsBelow_from_leaf_bounds]
QED

(* Lean: ConLeche.Model.CtxOkS.of_fvarLeaves_nil  Model_CtxOkKit.lean:278 *)
Theorem CL_Model_CtxOkS_of_fvarLeaves_nil:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  LENGTH Deltaa = d ==>
  CL_Expr_fvarLeaves e = [] ==>
  CL_Model_CtxOkS L env m phi d Deltaa e
Proof
  simp [CL_Model_CtxOkS_def] >> rw []
QED

(* Lean: ConLeche.Model.CtxOkS.of_subset  Model_CtxOkKit.lean:285 *)
Theorem CL_Model_CtxOkS_of_subset:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa e ==>
  (!l. MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)) ==>
  CL_Model_CtxOkS L env m phi d Deltaa e'
Proof
  rw [CL_Model_CtxOkS_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.app  Model_CtxOkKit.lean:291 *)
Theorem CL_Model_CtxOkS_app:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa f ==>
  CL_Model_CtxOkS L env m phi d Deltaa x ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_app f x)
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.app_fn  Model_CtxOkKit.lean:300 *)
Theorem CL_Model_CtxOkS_app_fn:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_app f x) ==>
  CL_Model_CtxOkS L env m phi d Deltaa f
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.app_arg  Model_CtxOkKit.lean:305 *)
Theorem CL_Model_CtxOkS_app_arg:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_app f x) ==>
  CL_Model_CtxOkS L env m phi d Deltaa x
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.forallE_ty  Model_CtxOkKit.lean:310 *)
Theorem CL_Model_CtxOkS_forallE_ty:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_forallE ty body) ==>
  CL_Model_CtxOkS L env m phi d Deltaa ty
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.forallE_body  Model_CtxOkKit.lean:317 *)
Theorem CL_Model_CtxOkS_forallE_body:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_forallE ty body) ==>
  CL_Model_CtxOkS L env m phi d Deltaa body
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.lam_ty  Model_CtxOkKit.lean:324 *)
Theorem CL_Model_CtxOkS_lam_ty:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_lam ty body) ==>
  CL_Model_CtxOkS L env m phi d Deltaa ty
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtxOkS.lam_body  Model_CtxOkKit.lean:331 *)
Theorem CL_Model_CtxOkS_lam_body:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_lam ty body) ==>
  CL_Model_CtxOkS L env m phi d Deltaa body
Proof
  rw [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND] >> metis_tac []
QED
