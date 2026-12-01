Theory CL_Semantics_WellDenoted_2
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_WellDenoted_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.interp_zeta  Semantics_WellDenoted.lean:248 *)
Theorem CL_Semantics_interp_zeta:
  !L v b rho. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_letE v b) =
    CL_Semantics_interp L rho (CL_Term_Term_inst b v 0)
Proof
  rw [CL_Semantics_interp_letE, CL_Semantics_interp_inst0]
QED

(* Lean: ConLeche.Semantics.WellDenoted_zeta  Semantics_WellDenoted.lean:255 *)
Theorem CL_Semantics_WellDenoted_zeta:
  !L v b rho. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho v ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_letE v b) <=>
     CL_Semantics_WellDenoted L rho (CL_Term_Term_inst b v 0))
Proof
  rw [CL_Semantics_WellDenoted_letE, CL_Semantics_WellDenoted_inst0]
QED

(* Lean: ConLeche.Semantics.WellDenoted_beta  Semantics_WellDenoted.lean:270 *)
Theorem CL_Semantics_WellDenoted_beta:
  !L A b a rho. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app (CL_Term_Term_lam A b) a) ==>
    CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_lam A b) a) <> CL_SetTheory_pt L ==>
    L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
    CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_lam A b) a) =
      CL_Semantics_interp L rho (CL_Term_Term_inst b a 0) /\
    CL_Semantics_WellDenoted L rho (CL_Term_Term_inst b a 0)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_lam] >>
  strip_tac >> strip_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_lam A b) <> CL_SetTheory_pt L` by
    (strip_tac >>
     qpat_x_assum `CL_Semantics_interp L rho (CL_Term_Term_app _ _) <> _` mp_tac >>
     simp [CL_Semantics_interp_app, CL_SetTheory_app_pt]) >>
  `CL_Semantics_interp L rho (CL_Term_Term_lam A b) =
   CL_SetTheory_graph L (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) b)
     (CL_Semantics_interp L rho A)` by
    (qpat_x_assum `CL_Semantics_interp L rho (CL_Term_Term_lam _ _) <> _` mp_tac >>
     simp [CL_Semantics_interp_lam] >> strip_tac >>
     irule CL_SetModel_lamV_eq_graph >> simp []) >>
  `L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A)` by
    (qpat_x_assum `CL_SetModel_AppliesTo L _ _` mp_tac >>
     simp [CL_SetModel_appliesTo_graph]) >>
  qpat_x_assum `_ = CL_SetTheory_graph L _ _` (K ALL_TAC) >>
  asm_simp_tac bool_ss [CL_Semantics_interp_app, CL_Semantics_interp_lam,
    CL_SetModel_app_lamV, CL_Semantics_interp_inst0, CL_Semantics_WellDenoted_inst0]
QED

(* Lean: ConLeche.Semantics.appSlot_of_pi  Semantics_WellDenoted.lean:291 *)
Theorem CL_Semantics_appSlot_of_pi:
  !L rho f a Aa Ba. CL_SetTheory L ==>
    L.Mem (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho (CL_Term_Term_pi Aa Ba)) ==>
    L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho Aa) ==>
    CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
    CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho a)
Proof
  rpt gen_tac >> strip_tac >> simp [CL_Semantics_interp_pi] >> rpt strip_tac >>
  qspecl_then [`L`, `CL_Semantics_interp L rho Aa`, `CL_Semantics_interp L rho f`,
    `CL_Semantics_interp L rho a`, `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) Ba`]
    irule CL_SetModel_appliesTo_of_mem_piV >> simp [] >>
  qexistsl_tac [`Aa`, `Ba`] >> simp []
QED

(* Lean: ConLeche.Semantics.WellDenoted_app_of  Semantics_WellDenoted.lean:301 *)
Theorem CL_Semantics_WellDenoted_app_of:
  !L rho f a Aa Ba. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho f ==>
    CL_Semantics_WellDenoted L rho a ==>
    L.Mem (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho (CL_Term_Term_pi Aa Ba)) ==>
    L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho Aa) ==>
    CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a)
Proof
  rw [CL_Semantics_WellDenoted_app] >> metis_tac [CL_Semantics_appSlot_of_pi]
QED
