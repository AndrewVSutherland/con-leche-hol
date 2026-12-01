Theory CL_Model_Rules_DefEqSoundKit_2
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
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_DefEqSoundKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.mem_fvarLeaves_of_getAppFn  Model_Rules_DefEqSoundKit.lean:195 *)
Theorem CL_Model_Rules_mem_fvarLeaves_of_getAppFn:
  !a ty idx. CL_Expr_getAppFn a = CL_Expr_fvar idx ty ==> MEM (idx, ty) (CL_Expr_fvarLeaves a)
Proof
  Induct >> simp [CL_Expr_getAppFn_def, CL_Expr_fvarLeaves_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.mem_fvarLeaves_of_ty  Model_Rules_DefEqSoundKit.lean:200 *)
Theorem CL_Model_Rules_mem_fvarLeaves_of_ty:
  !ty idx l. MEM l (CL_Expr_fvarLeaves ty) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_fvar idx ty))
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Model.Rules.etaProjs_eq  Model_Rules_DefEqSoundKit.lean:214 *)
Theorem CL_Model_Rules_etaProjs_eq:
  !TT b nF. CL_etaProjs TT b nF = MAP (\j. CL_Expr_proj TT j b) (COUNT_LIST nF)
Proof
  simp [CL_etaProjs_def]
QED

(* Lean: ConLeche.Model.Rules.propPt_of_mem  Model_Rules_DefEqSoundKit.lean:230 *)
Theorem CL_Model_Rules_propPt_of_mem:
  !L env phi m d TT tt w.
    CL_SetTheory L ==>
    CL_Model_EnvModel L env m ==>
    CL_Model_Rules_InferSemIO L env m phi d TT tt ==>
    CL_Model_Rules_RedSem L env m phi d tt (CL_Expr_sort w) ==>
    CL_Rules_Red env d tt (CL_Expr_sort w) ==>
    CL_Level_eval phi w = 0 ==>
    CL_Model_Rules_Frame d TT ==>
    !Deltaa ta.
      CL_Model_CtxOkS L env m phi d Deltaa TT ==>
      CL_Verify_denote m env phi d TT = SOME ta ==>
      !rho v.
        CL_Semantics_Sat L Deltaa rho ==>
        CL_Model_LeavesGr L env m phi d TT rho ==>
        CL_Model_Rules_IOMem L env m phi d TT rho v ==>
        v = CL_SetTheory_pt L
Proof
  rpt strip_tac >>
  `CL_Model_WellDenotedTy L rho ta /\ L.Mem v (CL_Semantics_interp L rho ta)` by
    metis_tac [CL_Model_Rules_IOMem_of_reading] >>
  `CL_Semantics_interp L rho ta <> CL_SetTheory_pt L` by
    metis_tac [CL_Model_WellDenotedTy_ne_pt] >>
  qpat_x_assum `CL_Model_Rules_InferSemIO _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_InferSemIO_def]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Deltaa`,`ta`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `!rho. _ ==> _ ==> _ ==> CL_Model_Rules_IORelN _ _ _ _ _ _ _ _ _`
    (qspec_then `rho` mp_tac) >>
  rpt (impl_tac >- fs [CL_Model_WellDenotedTy_def]) >>
  disch_then (mp_tac o REWRITE_RULE [CL_Model_Rules_IORel_def] o
    CONJUNCT1 o REWRITE_RULE [CL_Model_Rules_IORelN_def]) >>
  disch_then (DISJ_CASES_THEN2 (fn th => mp_tac th >> simp [])
    (DISJ_CASES_THEN assume_tac))
  >- (
    `CL_Model_WellDenotedTy L rho ta' /\
       L.Mem (CL_Semantics_interp L rho ta) (CL_Semantics_interp L rho ta')` by
      metis_tac [CL_Model_Rules_IOMem_of_reading] >>
    `CL_Model_CtxOkS L env m phi d Deltaa tt` by
      metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
    `CL_Model_LeavesGr L env m phi d tt rho` by
      metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
    `CL_Semantics_interp L rho ta' <> CL_SetTheory_pt L` by
      metis_tac [CL_Model_WellDenotedTy_ne_pt] >>
    qpat_x_assum `CL_Model_Rules_RedSem _ _ _ _ _ _ _`
      (mp_tac o REWRITE_RULE [CL_Model_Rules_RedSem_def]) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`Deltaa`,`ta'`] mp_tac) >>
    rpt (impl_tac >- first_assum ACCEPT_TAC) >>
    simp [CL_Verify_denote_sort] >> strip_tac >>
    qpat_x_assum `!rho. _ ==> _ ==> _ ==> _ ==> _` (qspec_then `rho` mp_tac) >>
    rpt (impl_tac >- fs [CL_Model_WellDenotedTy_def]) >>
    simp [CL_Semantics_interp_sort] >> metis_tac [CL_SetTheory_mem_univ_zero])
  >- (
    `?ty body. tt = CL_Expr_forallE ty body` by
      metis_tac [CL_Model_Rules_IOHered__forallE] >>
    gvs [] >> drule CL_Rules_Red_rigid >> simp [CL_Rules_IsRigid_def])
QED

(* Lean: ConLeche.Model.Rules.propPt_of_not_forallE  Model_Rules_DefEqSoundKit.lean:256 *)
Theorem CL_Model_Rules_propPt_of_not_forallE:
  !L env phi m d TT tt w.
    CL_SetTheory L ==>
    CL_Model_EnvModel L env m ==>
    CL_Model_Rules_InferSemIO L env m phi d TT tt ==>
    CL_Model_Rules_RedSem L env m phi d tt (CL_Expr_sort w) ==>
    CL_Rules_Red env d tt (CL_Expr_sort w) ==>
    CL_Level_eval phi w = 0 ==>
    (!ty body. TT <> CL_Expr_forallE ty body) ==>
    CL_Model_Rules_PropPt L env m phi d TT
Proof
  rw [CL_Model_Rules_PropPt_def] >>
  `v = CL_SetTheory_pt L \/ CL_Model_Rules_IOMem L env m phi d TT rho v` by
    metis_tac [CL_Model_Rules_IORel_of_not_forallE] >>
  metis_tac [CL_Model_Rules_propPt_of_mem]
QED

(* Lean: ConLeche.Model.Rules.propPt_forallE  Model_Rules_DefEqSoundKit.lean:266 *)
Theorem CL_Model_Rules_propPt_forallE:
  !L env phi m d ty body tt w.
    CL_SetTheory L ==>
    CL_Model_EnvModel L env m ==>
    CL_Model_Rules_InferSemIO L env m phi d (CL_Expr_forallE ty body) tt ==>
    CL_Model_Rules_RedSem L env m phi d tt (CL_Expr_sort w) ==>
    CL_Rules_Red env d tt (CL_Expr_sort w) ==>
    CL_Level_eval phi w = 0 ==>
    CL_Model_Rules_PropPt L env m phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) ==>
    CL_Model_Rules_PropPt L env m phi d (CL_Expr_forallE ty body)
Proof
  rpt gen_tac >> rpt disch_tac >>
  fs [CL_Model_Rules_PropPt_def] >> rpt strip_tac >>
  qpat_x_assum `CL_Model_Rules_IORel _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac [CL_Model_Rules_IORel_def] >>
  disch_then (DISJ_CASES_THEN2 ACCEPT_TAC (DISJ_CASES_THEN assume_tac))
  >- metis_tac [CL_Model_Rules_propPt_of_mem] >>
  qpat_x_assum `CL_Model_Rules_IOHered _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_Rules_IOHered_forallE] >> strip_tac >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >>
  qpat_x_assum `CL_Model_Rules_Frame (d + 1) _ ==> _` mp_tac >>
  impl_tac >- metis_tac [CL_Model_Rules_Frame_forallE_open,CL_Model_Rules_Frame_forallE_ty] >>
  disch_then (qspecl_then [`tya::Deltaa`,`ba`] mp_tac) >>
  impl_tac >- metis_tac [CL_Model_CtxOkS_openS,CL_Model_CtxOkS_forallE_ty,CL_Model_CtxOkS_forallE_body] >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`CL_Semantics_cons x rho`,`CL_SetTheory_app L v x`] mp_tac) >>
  impl_tac >- metis_tac [CL_Semantics_Sat_cons] >>
  impl_tac >- metis_tac [CL_Model_LeavesGr_open,CL_Model_LeavesGr_forallE_ty,CL_Model_LeavesGr_forallE_body,
                         CL_Model_CtxOkS_forallE_ty,CL_Model_CtxOkS_forallE_body] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.Rules.eval_zero_of_red_imax  Model_Rules_DefEqSoundKit.lean:291 *)
Theorem CL_Model_Rules_eval_zero_of_red_imax:
  !env phi d u v w.
    CL_Rules_Red env d (CL_Expr_sort (CL_Level_imax u v)) (CL_Expr_sort w) ==>
    CL_Level_eval phi w = 0 ==>
    CL_Level_eval phi v = 0
Proof
  rpt strip_tac >> drule CL_Rules_Red_rigid >>
  simp [CL_Rules_IsRigid_def] >> disch_then SUBST_ALL_TAC >>
  fs [CL_Level_eval_def, MAX_DEF] >> rw [] >>
  fs [] >> decide_tac
QED
