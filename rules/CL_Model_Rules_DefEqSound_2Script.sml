Theory CL_Model_Rules_DefEqSound_2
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
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_Semantics_Tower_TowerKit_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1
  CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1 CL_Verify_Shift_1
  CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_PropRead_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1
  CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2
  CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2 CL_Verify_PropReadInst_3 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_DefEqStep_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1
  CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
  CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2 CL_Model_Rules_RedSound_3 CL_Model_Rules_EtaSoundKit_1
  CL_Model_Rules_ProofFastSound_1 CL_Model_Rules_ProofFastSound_2 CL_Model_Rules_ProofFastSound_3
  CL_Model_Rules_DefEqSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.DefEq.app_sound  Model_Rules_DefEqSound.lean:206 *)
Theorem CL_Model_Rules_DefEq_app_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d f1 a1 f2 a2.
    CL_Model_Rules_DefEqSem L env m phi d f1 f2 ==>
    CL_Model_Rules_DefEqSem L env m phi d a1 a2 ==>
    CL_Model_Rules_DefEqSem L env m phi d (CL_Expr_app f1 a1) (CL_Expr_app f2 a2)
Proof
  rw [CL_Model_Rules_DefEqSem_def] >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_app f1 a1) = SOME _`
    (mp_tac o MATCH_MP CL_Verify_denote_app_inv) >>
  disch_then (qx_choose_then `fa1` (qx_choose_then `xa1` strip_assume_tac)) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_app f2 a2) = SOME _`
    (mp_tac o MATCH_MP CL_Verify_denote_app_inv) >>
  disch_then (qx_choose_then `fa2` (qx_choose_then `xa2` strip_assume_tac)) >>
  gvs [CL_Semantics_interp_app] >>
  `CL_Semantics_interp L rho fa1 <> CL_SetTheory_pt L /\
   CL_Semantics_interp L rho fa2 <> CL_SetTheory_pt L` by
    metis_tac [CL_SetTheory_app_pt] >>
  `CL_Semantics_interp L rho fa1 = CL_Semantics_interp L rho fa2` by
    metis_tac [CL_Model_Rules_Frame_app_fn, CL_Model_CtxOkS_app_fn,
      CL_Model_LeavesGr_app_fn, CL_Semantics_WellDenoted_app_fn] >>
  `?F1 A1. CL_Semantics_interp L rho fa1 = CL_SetTheory_graph L F1 A1 /\
    CL_SetTheory_IsTy L A1 /\
    L.Mem (CL_Semantics_interp L rho xa1) A1` by
    metis_tac [CL_Semantics_WellDenoted_app_clause, CL_SetModel_AppliesTo_def] >>
  `?F2 A2. CL_Semantics_interp L rho fa2 = CL_SetTheory_graph L F2 A2 /\
    CL_SetTheory_IsTy L A2 /\
    L.Mem (CL_Semantics_interp L rho xa2) A2` by
    metis_tac [CL_Semantics_WellDenoted_app_clause, CL_SetModel_AppliesTo_def] >>
  `A1 = A2` by metis_tac [CL_SetTheory_graph_dom_unique] >>
  `CL_Semantics_interp L rho xa1 = CL_Semantics_interp L rho xa2` suffices_by metis_tac [] >>
  `(CL_Semantics_interp L rho xa1 <> CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho xa2 <> CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho xa1 = CL_Semantics_interp L rho xa2)` suffices_by
    metis_tac [CL_SetTheory_IsTy_eq_of_ne_pt] >>
  metis_tac [CL_Model_Rules_Frame_app_arg, CL_Model_CtxOkS_app_arg,
    CL_Model_LeavesGr_app_arg, CL_Semantics_WellDenoted_app_arg]
QED

(* Lean: ConLeche.Model.Rules.DefEq.proj_sound  Model_Rules_DefEqSound.lean:232 *)
Theorem CL_Model_Rules_DefEq_proj_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d s i e1 e2.
    CL_Model_Rules_DefEqSem L env m phi d e1 e2 ==>
    CL_Model_Rules_DefEqSem L env m phi d (CL_Expr_proj s i e1) (CL_Expr_proj s i e2)
Proof
  rw [CL_Model_Rules_DefEqSem_def] >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_proj _ _ e1) = SOME _`
    (mp_tac o MATCH_MP CL_Verify_denote_proj_inv) >>
  disch_then (qx_choose_then `ia1` (qx_choose_then `entry1` strip_assume_tac)) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_proj _ _ e2) = SOME _`
    (mp_tac o MATCH_MP CL_Verify_denote_proj_inv) >>
  disch_then (qx_choose_then `ia2` (qx_choose_then `entry2` strip_assume_tac)) >>
  gvs [] >>
  `CL_Semantics_interp L rho ia1 <> CL_SetTheory_pt L /\
   CL_Semantics_interp L rho ia2 <> CL_SetTheory_pt L` by
    (metis_tac [CL_Semantics_projNV_interp, CL_SetTheory_Tower_projS_pt]) >>
  irule CL_Model_Rules_ProjAV_interp_congr >> simp [] >>
  metis_tac [CL_Model_Rules_Frame_proj_arg, CL_Model_CtxOkS_proj_arg,
    CL_Model_LeavesGr_proj_arg, CL_Model_Rules_ProjAV_hoistV]
QED

(* Lean: ConLeche.Model.Rules.DefEq.proofFast_sound  Model_Rules_DefEqSound.lean:251 *)
Theorem CL_Model_Rules_DefEq_proofFast_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d a b.
    CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a ==>
    CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b ==>
    CL_Model_Rules_DefEqSem L env m phi d a b
Proof
  rw [CL_Model_Rules_DefEqSem_def] >>
  metis_tac [CL_Model_Rules_prf_of_isProofFast]
QED

(* Lean: ConLeche.Model.Rules.DefEq.proofIrrel_sound  Model_Rules_DefEqSound.lean:260 *)
Theorem CL_Model_Rules_DefEq_proofIrrel_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d a ta b.
    CL_Model_Rules_InferSemIO L env m phi d a ta ==>
    CL_Model_Rules_PropPt L env m phi d ta ==>
    CL_Model_Rules_DefEqSem L env m phi d a b
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_DefEqSem_def] >> rpt strip_tac >>
  qpat_x_assum `CL_Model_Rules_InferSemIO _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_InferSemIO_def]) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`aa`] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- simp [] >> strip_tac >>
  `CL_Model_CtxOkS L env m phi d Deltaa ta` by
    metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_LeavesGr L env m phi d ta rho` by
    metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_Rules_IORel L env m phi d ta rho (CL_Semantics_interp L rho aa)` by
    (qpat_x_assum `!rho. CL_Semantics_Sat _ _ rho ==> _`
       (qspec_then `rho` mp_tac) >>
     simp [CL_Model_Rules_IORelN_def]) >>
  fs [CL_Model_Rules_PropPt_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.DefEqLams.refl_sound  Model_Rules_DefEqSound.lean:286 *)
Theorem CL_Model_Rules_DefEqLams_refl_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d a.
    CL_Model_Rules_DefEqLamsSem L env m phi d a a
Proof
  simp [CL_Model_Rules_DefEqLamsSem_def]
QED

Theorem local_lam_congr:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty1 body1 ty2 body2.
    CL_Model_Rules_DefEqSem L env m phi d ty1 ty2 ==>
    CL_Model_Rules_DefEqLamsSem L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) ==>
    CL_Model_Rules_DefEqLamsSem L env m phi d (CL_Expr_lam ty1 body1) (CL_Expr_lam ty2 body2)
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_DefEqLamsSem_def] >> rpt strip_tac >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_lam ty1 body1) = SOME _`
    (mp_tac o MATCH_MP CL_Verify_denote_lam_inv) >>
  disch_then (qx_choose_then `ta1` (qx_choose_then `ba1` strip_assume_tac)) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_lam ty2 body2) = SOME _`
    (mp_tac o MATCH_MP CL_Verify_denote_lam_inv) >>
  disch_then (qx_choose_then `ta2` (qx_choose_then `ba2` strip_assume_tac)) >>
  gvs [] >>
  `CL_Model_WellDenotedTy L rho ta1 /\ CL_Model_WellDenotedTy L rho ta2` by
    metis_tac [CL_Semantics_WellDenoted_lam_dom] >>
  `CL_Model_Rules_Frame d ty1 /\ CL_Model_Rules_Frame d ty2` by
    metis_tac [CL_Model_Rules_Frame_lam_ty] >>
  `CL_Model_CtxOkS L env m phi d Deltaa ty1 /\ CL_Model_CtxOkS L env m phi d Deltaa ty2` by
    metis_tac [CL_Model_CtxOkS_lam_ty] >>
  `CL_Model_CtxOkS L env m phi d Deltaa body1 /\ CL_Model_CtxOkS L env m phi d Deltaa body2` by
    metis_tac [CL_Model_CtxOkS_lam_body] >>
  `CL_Model_LeavesGr L env m phi d ty1 rho /\ CL_Model_LeavesGr L env m phi d ty2 rho` by
    metis_tac [CL_Model_LeavesGr_lam_ty] >>
  `CL_Model_LeavesGr L env m phi d body1 rho /\ CL_Model_LeavesGr L env m phi d body2 rho` by
    metis_tac [CL_Model_LeavesGr_lam_body] >>
  `CL_Semantics_interp L rho ta1 = CL_Semantics_interp L rho ta2` by
    (qpat_x_assum `CL_Model_Rules_DefEqSem _ _ _ _ _ _ _` mp_tac >>
     fs [CL_Model_Rules_DefEqSem_def] >>
     metis_tac [CL_Model_WellDenotedTy_def, CL_Model_WellDenotedTy_ne_pt]) >>
  `CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) /\
   CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0)` by
    metis_tac [CL_Model_Rules_Frame_lam_open] >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta2::Deltaa) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) /\
   CL_Model_CtxOkS L env m phi (d + 1) (ta2::Deltaa) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0)` by
    metis_tac [CL_Model_CtxOkS_openS] >>
  `CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) = SOME ba1` by
    metis_tac [CL_Model_Rules_denote_open_rename] >>
  simp [CL_Semantics_interp_lam] >> irule CL_SetModel_lamV_congr >> simp [] >>
  rpt strip_tac >>
  `CL_Semantics_Sat L (ta2::Deltaa) (CL_Semantics_cons x rho)` by metis_tac [CL_Semantics_Sat_cons] >>
  `CL_Model_LeavesGr L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) (CL_Semantics_cons x rho) /\
   CL_Model_LeavesGr L env m phi (d + 1) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) (CL_Semantics_cons x rho)` by
    metis_tac [CL_Model_LeavesGr_open] >>
  `CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) ba1 /\
   CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) ba2` by
    metis_tac [CL_Semantics_WellDenoted_lam_body] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.Rules.DefEqLams.inner_sound  Model_Rules_DefEqSound.lean:290 *)
Theorem CL_Model_Rules_DefEqLams_inner_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty1 body1 ty2 body2 t1 t2.
    CL_Model_Rules_DefEqSem L env m phi d ty1 ty2 ==>
    CL_Model_Rules_DefEqSem L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) ==>
    CL_Model_Rules_InferSemFull L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) t1 ==>
    CL_Model_Rules_InferSemFull L env m phi (d + 1) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) t2 ==>
    CL_Model_Rules_DefEqSem L env m phi (d + 1) t1 t2 ==>
    CL_Model_Rules_DefEqLamsSem L env m phi d (CL_Expr_lam ty1 body1) (CL_Expr_lam ty2 body2)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  irule local_lam_congr >> simp [] >>
  rw [CL_Model_Rules_DefEqLamsSem_def] >>
  qpat_x_assum `CL_Model_Rules_InferSemFull _ _ _ _ _ (CL_Expr_instantiate1 body1 _ _) _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_InferSemFull_def]) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`aa`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `ta1` strip_assume_tac))) >>
  qpat_x_assum `CL_Model_Rules_InferSemFull _ _ _ _ _ (CL_Expr_instantiate1 body2 _ _) _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_InferSemFull_def]) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`ba`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `ta2` strip_assume_tac))) >>
  qpat_x_assum `!rho. _ ==> _ ==> CL_Semantics_WellDenoted _ _ aa /\ _`
    (qspec_then `rho` mp_tac) >> impl_tac >- simp [] >> impl_tac >- simp [] >> strip_tac >>
  qpat_x_assum `!rho. _ ==> _ ==> CL_Semantics_WellDenoted _ _ ba /\ _`
    (qspec_then `rho` mp_tac) >> impl_tac >- simp [] >> impl_tac >- simp [] >> strip_tac >>
  `CL_Model_CtxOkS L env m phi (d + 1) Deltaa t1 /\ CL_Model_CtxOkS L env m phi (d + 1) Deltaa t2` by
    metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_LeavesGr L env m phi (d + 1) t1 rho /\ CL_Model_LeavesGr L env m phi (d + 1) t2 rho` by
    metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Semantics_interp L rho ta1 = CL_Semantics_interp L rho ta2` by
    (qpat_x_assum `CL_Model_Rules_DefEqSem _ _ _ _ _ t1 t2` mp_tac >>
     rw [CL_Model_Rules_DefEqSem_def] >>
     metis_tac [CL_Model_WellDenotedTy_def, CL_Model_WellDenotedTy_ne_pt]) >>
  `(CL_Semantics_interp L rho aa <> CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho ba <> CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba)` suffices_by
    (fs [CL_Model_WellDenotedTy_def] >> metis_tac [CL_SetTheory_IsTy_eq_of_ne_pt]) >>
  fs [CL_Model_Rules_DefEqSem_def, CL_Model_WellDenotedTy_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.DefEqLams.outer_sound  Model_Rules_DefEqSound.lean:338 *)
Theorem CL_Model_Rules_DefEqLams_outer_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty1 body1 ty2 body2.
    CL_Model_Rules_DefEqSem L env m phi d ty1 ty2 ==>
    CL_Model_Rules_DefEqLamsSem L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) ==>
    CL_Model_Rules_DefEqLamsSem L env m phi d (CL_Expr_lam ty1 body1) (CL_Expr_lam ty2 body2)
Proof
  ACCEPT_TAC local_lam_congr
QED

(* Lean: ConLeche.Model.Rules.DefEq.lams_sound  Model_Rules_DefEqSound.lean:367 *)
Theorem CL_Model_Rules_DefEq_lams_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d a b.
    CL_Model_Rules_DefEqLamsSem L env m phi d a b ==>
    CL_Model_Rules_DefEqSem L env m phi d a b
Proof
  rw [CL_Model_Rules_DefEqLamsSem_def, CL_Model_Rules_DefEqSem_def] >> metis_tac []
QED
