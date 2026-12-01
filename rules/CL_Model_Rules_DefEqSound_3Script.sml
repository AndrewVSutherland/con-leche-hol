Theory CL_Model_Rules_DefEqSound_3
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
  CL_Model_Rules_DefEqSound_1 CL_Model_Rules_DefEqSound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.DefEq.eta_core  Model_Rules_DefEqSound.lean:372 *)
Theorem CL_Model_Rules_DefEq_eta_core:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty1 body1 b tb ty2 BB t1.
    (CL_Model_Rules_Frame d b ==>
     !Deltaa ea.
       CL_Model_CtxOkS L env m phi d Deltaa b ==>
       CL_Verify_denote m env phi d b = SOME ea ==>
       CL_Model_Rules_Frame d tb /\
       CL_Model_Rules_LeavesSub tb b /\
       (?ta. CL_Verify_denote m env phi d tb = SOME ta /\
             !rho. CL_Semantics_Sat L Deltaa rho ==>
                   CL_Model_LeavesGr L env m phi d b rho ==>
                   CL_Semantics_WellDenoted L rho ea ==>
                   CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
                   CL_Model_WellDenotedTy L rho ta /\
                   L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))) ==>
    CL_Model_Rules_RedSem L env m phi d tb (CL_Expr_forallE ty2 BB) ==>
    CL_Model_Rules_DefEqSem L env m phi d ty2 ty1 ==>
    CL_Model_Rules_DefEqSem L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0) (CL_Expr_app b (CL_Expr_fvar d ty1)) ==>
    CL_Model_Rules_InferSemFull L env m phi (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0) t1 ==>
    CL_Model_Rules_DefEqSem L env m phi (d + 1) t1 (CL_Expr_instantiate1 BB (CL_Expr_fvar d ty1) 0) ==>
    CL_Model_Rules_DefEqSem L env m phi d (CL_Expr_lam ty1 body1) b
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_DefEqSem_def, CL_Model_Rules_RedSem_def,
                    CL_Model_Rules_InferSemFull_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_lam _ _) = _`
    (strip_assume_tac o MATCH_MP CL_Verify_denote_lam_inv) >>
  qpat_x_assum `aa = CL_Term_Term_lam _ _` SUBST_ALL_TAC >>
  rename1 `CL_Verify_denote m env phi d ty1 = SOME ta` >>
  rename1 `CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 body1 _ 0) = SOME bda` >>
  `CL_Model_Rules_Frame d ty1` by metis_tac [CL_Model_Rules_Frame_lam_ty] >>
  `CL_Model_CtxOkS L env m phi d Deltaa ty1 /\
   CL_Model_CtxOkS L env m phi d Deltaa body1` by
    metis_tac [CL_Model_CtxOkS_lam_ty, CL_Model_CtxOkS_lam_body] >>
  `CL_Model_LeavesGr L env m phi d ty1 rho /\
   CL_Model_LeavesGr L env m phi d body1 rho` by
    metis_tac [CL_Model_LeavesGr_lam_ty, CL_Model_LeavesGr_lam_body] >>
  `CL_Model_WellDenotedTy L rho ta` by metis_tac [CL_Semantics_WellDenoted_lam_dom] >>
  qpat_assum `CL_Model_Rules_Frame d b ==> !Dl ea. _` (mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Deltaa`, `ba`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  rename1 `CL_Verify_denote m env phi d tb = SOME tba` >>
  `CL_Model_WellDenotedTy L rho tba /\
   L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho tba)` by
    (qpat_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d b rho ==> _`
       (qspec_then `rho` mp_tac) >> simp[]) >>
  `CL_Model_CtxOkS L env m phi d Deltaa tb /\
   CL_Model_LeavesGr L env m phi d tb rho` by
    (fs [CL_Model_Rules_LeavesSub_def] >>
     metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_LeavesGr_of_subset]) >>
  qpat_assum `CL_Model_Rules_Frame d tb ==> !Dl ea. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Deltaa`, `tba`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_forallE ty2 BB) = SOME wtba` >>
  `CL_Semantics_WellDenoted L rho wtba /\
   CL_Semantics_interp L rho tba = CL_Semantics_interp L rho wtba` by
    (qpat_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d tb rho ==> _`
       (qspec_then `rho` mp_tac) >>
     fs [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_ne_pt]) >>
  `CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_forallE ty2 BB) /\
   CL_Model_LeavesGr L env m phi d (CL_Expr_forallE ty2 BB) rho` by
    (fs [CL_Model_Rules_LeavesSub_def] >>
     metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_LeavesGr_of_subset]) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_forallE _ _) = SOME wtba`
    (strip_assume_tac o MATCH_MP CL_Verify_denote_forallE_inv) >>
  qpat_x_assum `wtba = CL_Term_Term_pi _ _` SUBST_ALL_TAC >>
  rename1 `CL_Verify_denote m env phi d ty2 = SOME ta2` >>
  rename1 `CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 BB (CL_Expr_fvar d ty2) 0) = SOME ba2` >>
  `CL_Model_WellDenotedTy L rho ta2` by metis_tac [CL_Semantics_WellDenoted_pi_dom] >>
  `CL_Model_Rules_Frame d ty2 /\
   CL_Model_CtxOkS L env m phi d Deltaa ty2 /\
   CL_Model_CtxOkS L env m phi d Deltaa BB /\
   CL_Model_LeavesGr L env m phi d ty2 rho /\
   CL_Model_LeavesGr L env m phi d BB rho` by
    metis_tac [CL_Model_Rules_Frame_forallE_ty, CL_Model_CtxOkS_forallE_ty,
               CL_Model_CtxOkS_forallE_body, CL_Model_LeavesGr_forallE_ty, CL_Model_LeavesGr_forallE_body] >>
  `CL_Semantics_interp L rho ta2 = CL_Semantics_interp L rho ta` by
    (qpat_assum `CL_Model_Rules_Frame d ty2 ==> CL_Model_Rules_Frame d ty1 ==> _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`Deltaa`, `ta2`, `ta`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `rho` mp_tac) >>
     fs [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_ne_pt]) >>
  `L.Mem (CL_Semantics_interp L rho ba)
     (CL_SetModel_piV L (CL_Semantics_interp L rho ta2)
        (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) ba2))` by
    (qpat_assum `CL_SetTheory L` (fn h =>
       qpat_assum `CL_Semantics_interp L rho tba = CL_Semantics_interp L rho (CL_Term_Term_pi _ _)` (fn eq =>
         qpat_assum `L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho tba)`
           (ACCEPT_TAC o REWRITE_RULE [eq, MATCH_MP (SPEC_ALL CL_Semantics_interp_pi) h])))) >>
  `!x. CL_Semantics_cons x rho 0 = x /\ (\j. CL_Semantics_cons x rho (j + 1)) = rho` by
    simp [FUN_EQ_THM, GSYM ADD1, CL_Semantics_cons_def] >>
  `CL_Verify_denote m env phi (d + 1) b = SOME (CL_Term_Term_lift ba)` by
    (`!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
       metis_tac [CL_Model_EnvModel_acval_closed] >>
     `CL_Expr_WScoped d b` by fs [CL_Model_Rules_Frame_def] >>
     simp [CL_Term_Term_lift_def, CL_Verify_denote_weaken_top]) >>
  `CL_Verify_denote m env phi (d + 1) (CL_Expr_app b (CL_Expr_fvar d ty1)) =
      SOME (CL_Term_Term_app (CL_Term_Term_lift ba) (CL_Term_Term_bvar 0))` by
    simp [CL_Verify_denote_app, CL_Verify_denote_fvar] >>
  `CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_bvar 0)` by
    (irule CL_Model_CtxOkS_of_fvarLeaves_nil >> simp [CL_Expr_fvarLeaves_def] >>
     metis_tac [CL_Model_CtxOkS_length]) >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa) (CL_Expr_fvar d ty1)` by
    (`CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa)
      (CL_Expr_instantiate1 (CL_Expr_bvar 0) (CL_Expr_fvar d ty1) 0)` by
       metis_tac [CL_Model_CtxOkS_openS] >>
     fs [CL_Expr_instantiate1_def]) >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa) (CL_Expr_app b (CL_Expr_fvar d ty1))` by
    (irule CL_Model_CtxOkS_app >> simp[] >> metis_tac [CL_Model_CtxOkS_weakenTop]) >>
  `!x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Term_Term_lift ba) =
       CL_Semantics_interp L rho ba` by simp [CL_Semantics_interp_lift_cons] >>
  `!x. CL_Semantics_interp L (CL_Semantics_cons x rho)
        (CL_Term_Term_app (CL_Term_Term_lift ba) (CL_Term_Term_bvar 0)) =
       CL_SetTheory_app L (CL_Semantics_interp L rho ba) x` by
     simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def] >>
  `!x. L.Mem x (CL_Semantics_interp L rho ta) ==>
        CL_Semantics_WellDenoted L (CL_Semantics_cons x rho)
          (CL_Term_Term_app (CL_Term_Term_lift ba) (CL_Term_Term_bvar 0))` by
    (gen_tac >> strip_tac >> simp [CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_bvar,
                                  CL_Semantics_interp_bvar, CL_Semantics_cons_def] >>
     conj_tac >-
       (simp [CL_Term_Term_lift_def, CL_Semantics_WellDenoted_liftN, CL_Semantics_shiftE_zero]) >>
     qspecl_then [`L`, `CL_Semantics_interp L rho ta2`, `CL_Semantics_interp L rho ba`, `x`,
                  `\y. CL_Semantics_interp L (CL_Semantics_cons y rho) ba2`]
       mp_tac CL_SetModel_appliesTo_of_mem_piV >>
     fs [CL_Model_WellDenotedTy_def]) >>
  `CL_Expr_WScoped d body1 /\ CL_Expr_looseBVarsBounded 1 body1 /\ CL_Expr_LeavesBounded body1` by
    (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
         CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []) >>
  `CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0)` by
    metis_tac [CL_Model_Rules_Frame_open_body] >>
  `CL_Model_Rules_Frame (d + 1) (CL_Expr_app b (CL_Expr_fvar d ty1))` by
    (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
         CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
     conj_tac >- metis_tac [CL_Expr_WScoped_mono, DECIDE ``(d:num) <= d + 1``] >>
     rpt strip_tac >> gvs [] >> metis_tac []) >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa)
     (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0)` by
    metis_tac [CL_Model_CtxOkS_openS] >>
  `!x. CL_Model_LeavesGr L env m phi (d + 1)
     (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0) (CL_Semantics_cons x rho)` by
    metis_tac [CL_Model_LeavesGr_open] >>
  `CL_Model_LeavesGr L env m phi d (CL_Expr_bvar 0) rho` by
    simp [CL_Model_LeavesGr_of_fvarLeaves_nil, CL_Expr_fvarLeaves_def] >>
  `!x. CL_Model_LeavesGr L env m phi (d + 1) (CL_Expr_fvar d ty1) (CL_Semantics_cons x rho)` by
    (gen_tac >>
     `CL_Model_LeavesGr L env m phi (d + 1)
       (CL_Expr_instantiate1 (CL_Expr_bvar 0) (CL_Expr_fvar d ty1) 0) (CL_Semantics_cons x rho)` by
       metis_tac [CL_Model_LeavesGr_open] >> fs [CL_Expr_instantiate1_def]) >>
  `!x. CL_Model_LeavesGr L env m phi (d + 1)
      (CL_Expr_app b (CL_Expr_fvar d ty1)) (CL_Semantics_cons x rho)` by
    (gen_tac >> irule CL_Model_LeavesGr_app >> simp[] >>
     irule CL_Model_LeavesGr_weakenTop >> simp[] >> metis_tac[]) >>
  `CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 BB (CL_Expr_fvar d ty1) 0)` by
    metis_tac [CL_Model_Rules_Frame_forallE_open] >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa)
     (CL_Expr_instantiate1 BB (CL_Expr_fvar d ty1) 0)` by
    metis_tac [CL_Model_CtxOkS_openS] >>
  `CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 BB (CL_Expr_fvar d ty1) 0) = SOME ba2` by
    metis_tac [CL_Model_Rules_denote_open_rename] >>
  `!x. CL_Model_LeavesGr L env m phi (d + 1)
     (CL_Expr_instantiate1 BB (CL_Expr_fvar d ty1) 0) (CL_Semantics_cons x rho)` by
    metis_tac [CL_Model_LeavesGr_open] >>
  qpat_assum `CL_Model_Rules_Frame _ (CL_Expr_instantiate1 body1 _ _) ==> !Dl ea. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`ta::Deltaa`, `bda`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  rename1 `CL_Verify_denote m env phi (d + 1) t1 = SOME t1a` >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa) t1 /\
   !x. CL_Model_LeavesGr L env m phi (d + 1) t1 (CL_Semantics_cons x rho)` by
    (fs [CL_Model_Rules_LeavesSub_def] >>
     metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_LeavesGr_of_subset]) >>
  `!x. L.Mem x (CL_Semantics_interp L rho ta) ==>
      CL_Semantics_interp L (CL_Semantics_cons x rho) bda =
      CL_SetTheory_app L (CL_Semantics_interp L rho ba) x` by
    (gen_tac >> strip_tac >>
     `L.Mem x (CL_Semantics_interp L rho ta2)` by simp[] >>
     `CL_Semantics_Sat L (ta::Deltaa) (CL_Semantics_cons x rho)` by
       metis_tac [CL_Semantics_Sat_cons] >>
     `CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) bda /\
      CL_Model_WellDenotedTy L (CL_Semantics_cons x rho) t1a /\
      L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) bda)
            (CL_Semantics_interp L (CL_Semantics_cons x rho) t1a)` by
       (qpat_assum `!r. CL_Semantics_Sat L (ta::Deltaa) r ==>
                    CL_Model_LeavesGr L env m phi _ (CL_Expr_instantiate1 body1 _ _) r ==> _`
         (qspec_then `CL_Semantics_cons x rho` mp_tac) >> simp[]) >>
     `CL_Model_WellDenotedTy L (CL_Semantics_cons x rho) ba2` by
       (simp [CL_Model_WellDenotedTy_def] >>
        metis_tac [CL_Semantics_WellDenoted_pi_body, CL_Semantics_WellDenoted_pi_fib]) >>
     `CL_Semantics_interp L (CL_Semantics_cons x rho) t1a =
      CL_Semantics_interp L (CL_Semantics_cons x rho) ba2` by
       (qpat_assum `CL_Model_Rules_Frame _ t1 ==> CL_Model_Rules_Frame _ (CL_Expr_instantiate1 BB _ _) ==> _` mp_tac >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspecl_then [`ta::Deltaa`, `t1a`, `ba2`] mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspec_then `CL_Semantics_cons x rho` mp_tac) >>
        fs [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_ne_pt]) >>
     `L.Mem (CL_SetTheory_app L (CL_Semantics_interp L rho ba) x)
         (CL_Semantics_interp L (CL_Semantics_cons x rho) ba2)` by
       (qspecl_then [`L`, `CL_Semantics_interp L rho ta2`, `CL_Semantics_interp L rho ba`, `x`,
                    `\y. CL_Semantics_interp L (CL_Semantics_cons y rho) ba2`]
          mp_tac CL_SetModel_app_mem_piV >> simp[]) >>
     `CL_Semantics_interp L (CL_Semantics_cons x rho) bda <> CL_SetTheory_pt L ==>
      CL_SetTheory_app L (CL_Semantics_interp L rho ba) x <> CL_SetTheory_pt L ==>
      CL_Semantics_interp L (CL_Semantics_cons x rho) bda =
      CL_SetTheory_app L (CL_Semantics_interp L rho ba) x` by
       (qpat_assum `CL_Model_Rules_Frame _ (CL_Expr_instantiate1 body1 _ _) ==>
                  CL_Model_Rules_Frame _ (CL_Expr_app b _) ==> _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`ta::Deltaa`, `bda`,
                  `CL_Term_Term_app (CL_Term_Term_lift ba) (CL_Term_Term_bvar 0)`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `CL_Semantics_cons x rho` mp_tac) >> simp[]) >>
     match_mp_tac (Q.SPECL [`L`, `CL_Semantics_interp L (CL_Semantics_cons x rho) ba2`,
                    `CL_Semantics_interp L (CL_Semantics_cons x rho) bda`,
                    `CL_SetTheory_app L (CL_Semantics_interp L rho ba) x`]
                      CL_SetTheory_IsTy_eq_of_ne_pt |> SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
     fs [CL_Model_WellDenotedTy_def]) >>
  simp [CL_Semantics_interp_lam] >>
  `CL_SetModel_lamV L (CL_Semantics_interp L rho ta)
        (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) bda) =
   CL_SetModel_lamV L (CL_Semantics_interp L rho ta)
        (\x. CL_SetTheory_app L (CL_Semantics_interp L rho ba) x)` by
    (irule CL_SetModel_lamV_congr >> simp[]) >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  qspecl_then [`L`, `CL_Semantics_interp L rho ta2`, `CL_Semantics_interp L rho ba`,
               `\y. CL_Semantics_interp L (CL_Semantics_cons y rho) ba2`]
    mp_tac CL_SetModel_lamV_eta >>
  `!x. L.Mem x (CL_Semantics_interp L rho ta2) ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) ba2)` by
    metis_tac [CL_Semantics_WellDenoted_pi_fib] >> simp[]
QED
