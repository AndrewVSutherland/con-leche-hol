Theory CL_Model_Rules_ProofFastSound_3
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
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1 CL_Model_Reading_Levels_1
  CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1
  CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
  CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2 CL_Model_Rules_RedSound_3 CL_Model_Rules_ProofFastSound_1
  CL_Model_Rules_ProofFastSound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pf_pi_univZero:
  CL_SetTheory L ==>
  (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
       L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) B) (CL_SetTheory_univ L 0)) ==>
  L.Mem (CL_Semantics_interp L rho (CL_Term_Term_pi A B)) (CL_SetTheory_univ L 0)
Proof
  strip_tac >>
  simp [CL_Semantics_interp_pi, CL_SetTheory_univ_zero, CL_SetModel_piV_def] >>
  strip_tac >>
  ‘CL_SetModel_propN L (CL_Semantics_interp L rho A)
     (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B) = 0’ by
    (simp [CL_SetModel_propN_eq_zero] >> simp []) >>
  simp [CL_SetModel_piR_zero_mem_univZero]
QED

(* Lean: ConLeche.Model.Rules.typeSort_mem_univZero  Model_Rules_ProofFastSound.lean:461 *)
Theorem CL_Model_Rules_typeSort_mem_univZero:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !n TT. CL_Expr_sizeB TT < n ==>
  !d Deltaa TA rho pw.
    CL_Model_Rules_Frame d TT ==>
    CL_Model_CtxOkS L env m phi d Deltaa TT ==>
    CL_Verify_denote m env phi d TT = SOME TA ==>
    CL_Semantics_Sat L Deltaa rho ==>
    CL_Model_LeavesGr L env m phi d TT rho ==>
    CL_Model_WellDenotedTy L rho TA ==>
    CL_typeSortPW (CL_Env_findQ env) TT = SOME pw ==>
    CL_PropWhen_holds phi pw ==>
    L.Mem (CL_Semantics_interp L rho TA) (CL_SetTheory_univ L 0)
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  gen_tac >> strip_tac >>
  Induct_on `n` >- simp [] >>
  Cases_on `TT` >> rpt strip_tac >>
  TRY (gvs [CL_typeSortPW_def, CL_typeSortPWGo_def, CL_PropWhen_holds_never] >> NO_TAC) >>
  TRY (qpat_x_assum `CL_Model_Rules_Frame d _` (fn h =>
    let val e = rand (concl h) in
      if #1 (dest_const (#1 (strip_comb e))) = "CL_Expr_forallE" then NO_TAC
      else assume_tac h >> drule CL_Model_Rules_typeSort_head >>
        disch_then drule >> disch_then drule >> disch_then (mp_tac o SPEC e) >>
        simp [] >> metis_tac []
    end) >> NO_TAC) >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_forallE A B) = SOME TA` >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs [] >>
  rename1 `CL_Verify_denote m env phi (d + 1) _ = SOME Ba` >>
  irule pf_pi_univZero >> simp [] >> rpt strip_tac >>
  rename1 `L.Mem x (CL_Semantics_interp L rho Aa)` >>
  ‘CL_Expr_sizeB (CL_Expr_instantiate1 B (CL_Expr_fvar d A) 0) < n’ by
    (simp [CL_Expr_sizeB_instantiate1, CL_Expr_sizeB_def] >>
     fs [CL_Expr_sizeB_def] >> decide_tac) >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa A’ by metis_tac [CL_Model_CtxOkS_forallE_ty] >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa B’ by metis_tac [CL_Model_CtxOkS_forallE_body] >>
  ‘CL_Model_LeavesGr L env m phi d A rho’ by metis_tac [CL_Model_LeavesGr_forallE_ty] >>
  ‘CL_Model_LeavesGr L env m phi d B rho’ by metis_tac [CL_Model_LeavesGr_forallE_body] >>
  ‘CL_Model_WellDenotedTy L rho Aa’ by
    metis_tac [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_pi_dom] >>
  qpat_x_assum `!TT. CL_Expr_sizeB TT < n ==> _`
    (qspec_then `CL_Expr_instantiate1 B (CL_Expr_fvar d A) 0` mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qspecl_then [`d+1`, `Aa::Deltaa`, `Ba`, `CL_Semantics_cons x rho`, `pw`] mp_tac) >>
  impl_tac >- metis_tac [CL_Model_Rules_Frame_forallE_open, CL_Model_Rules_Frame_forallE_ty] >>
  impl_tac >- metis_tac [CL_Model_CtxOkS_openS] >>
  impl_tac >- asm_rewrite_tac [] >>
  impl_tac >- metis_tac [CL_Semantics_Sat_cons] >>
  impl_tac >- metis_tac [CL_Model_LeavesGr_open] >>
  impl_tac >-
    metis_tac [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_pi_body, CL_Semantics_WellDenoted_pi_fib] >>
  impl_tac >- metis_tac [CL_typeSortPW_forallE_open] >> simp []
QED

Theorem pf_typeSort:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !TT.
  !d Deltaa TA rho pw.
    CL_Model_Rules_Frame d TT ==>
    CL_Model_CtxOkS L env m phi d Deltaa TT ==>
    CL_Verify_denote m env phi d TT = SOME TA ==>
    CL_Semantics_Sat L Deltaa rho ==>
    CL_Model_LeavesGr L env m phi d TT rho ==>
    CL_Model_WellDenotedTy L rho TA ==>
    CL_typeSortPW (CL_Env_findQ env) TT = SOME pw ==>
    CL_PropWhen_holds phi pw ==>
    L.Mem (CL_Semantics_interp L rho TA) (CL_SetTheory_univ L 0)
Proof
  rpt strip_tac >>
  drule CL_Model_Rules_typeSort_mem_univZero >> disch_then drule >> disch_then drule >>
  disch_then (qspecl_then [`SUC (CL_Expr_sizeB TT)`,`TT`,`d`,`Deltaa`,`TA`,`rho`,`pw`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.Rules.prf_head  Model_Rules_ProofFastSound.lean:526 *)
Theorem CL_Model_Rules_prf_head:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d Deltaa a aa rho pw.
    CL_Model_Rules_Frame d a ==>
    CL_Model_CtxOkS L env m phi d Deltaa a ==>
    CL_Verify_denote m env phi d a = SOME aa ==>
    CL_Semantics_Sat L Deltaa rho ==>
    CL_Model_LeavesGr L env m phi d a rho ==>
    CL_headProofPW (CL_Env_findQ env) (CL_Env_findTableQ env) a = SOME pw ==>
    CL_PropWhen_isProp pw ==>
    CL_Semantics_interp L rho aa = CL_SetTheory_pt L
Proof
  rpt strip_tac >>
  ‘CL_PropWhen_holds phi pw’ by metis_tac [CL_Model_Rules_holds_of_isProp] >>
  Cases_on `a` >>
  gvs [CL_headProofPW_def, CL_PropWhen_isProp_never] >-
  (rename1 `CL_Verify_denote m env phi d (CL_Expr_fvar k ty) = SOME aa` >>
   drule CL_Model_Rules_fvarHead_facts >> disch_then drule >>
   disch_then (qspecl_then [`phi`,`d`,`Deltaa`,`CL_Expr_fvar k ty`,`ty`,`k`,`rho`] mp_tac) >>
   simp [CL_Expr_getAppFn_def] >> strip_tac >>
   ‘L.Mem (CL_Semantics_interp L rho tya) (CL_SetTheory_univ L 0)’ by
     (irule pf_typeSort >> metis_tac []) >>
   gvs [CL_Verify_denote_fvar] >> metis_tac [CL_SetTheory_mem_univ_zero]) >-
  (rename1 `CL_Verify_denote m env phi d (CL_Expr_const c us) = SOME aa` >>
   Cases_on `CL_Env_findQ env c` >> fs [] >>
   rename1 `CL_Env_findQ env c = SOME ci` >>
   Cases_on `LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams` >> fs [] >>
   Cases_on `CL_typeSortPW (CL_Env_findQ env) (CL_ConstantInfo_toConstantVal ci).type` >> fs [] >>
   ‘CL_Model_ConstType L env m phi’ by fs [CL_Model_Rules_RulesInputs_def] >>
   ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def] >>
   drule CL_Model_Rules_constTy_pkg >> disch_then drule >> disch_then drule >>
   disch_then (qspecl_then [`c`,`ci`,`us`] mp_tac) >> simp [] >> strip_tac >>
   qpat_x_assum `CL_Model_ConstType L env m phi` (mp_tac o REWRITE_RULE [CL_Model_ConstType_def]) >>
   disch_then (qspecl_then [`d`, `c`, `ci`, `us`] mp_tac) >> simp [] >> strip_tac >>
   gvs [] >>
   ‘LENGTH Deltaa = d’ by fs [CL_Model_CtxOkS_def] >>
   qabbrev_tac `ty = CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
                     (CL_ConstantInfo_toConstantVal ci).type` >>
   ‘CL_Expr_fvarLeaves ty = []’ by metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
   ‘CL_Model_Rules_Frame d ty’ by metis_tac [CL_Model_Rules_Frame_of_not_hasFvar] >>
   ‘CL_Model_CtxOkS L env m phi d Deltaa ty’ by metis_tac [CL_Model_CtxOkS_of_fvarLeaves_nil] >>
   ‘CL_Model_LeavesGr L env m phi d ty rho’ by metis_tac [CL_Model_LeavesGr_of_fvarLeaves_nil] >>
   ‘L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univ L 0)’ by
     (irule pf_typeSort >>
      ‘?q. CL_typeSortPW (CL_Env_findQ env) ty = SOME q /\ CL_PropWhen_holds phi q’ by
        (unabbrev_all_tac >> metis_tac [CL_typeSortPW_instantiateLevelParams]) >>
      metis_tac []) >>
   ‘aa = m c (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)’ by
     metis_tac [CL_Verify_denote_const, SOME_11] >>
   metis_tac [CL_SetTheory_mem_univ_zero]) >>
  BasicProvers.EVERY_CASE_TAC >> gvs [CL_PropWhen_isNever_iff, CL_PropWhen_isProp_never]
QED

(* Lean: ConLeche.Model.Rules.prf_core  Model_Rules_ProofFastSound.lean:600 *)
Theorem CL_Model_Rules_prf_core:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !n a. CL_Expr_proofDepth a < n ==>
  !d Deltaa aa rho pw.
    CL_Model_Rules_Frame d a ==>
    CL_Model_CtxOkS L env m phi d Deltaa a ==>
    CL_Verify_denote m env phi d a = SOME aa ==>
    CL_Semantics_Sat L Deltaa rho ==>
    CL_Model_LeavesGr L env m phi d a rho ==>
    CL_Semantics_WellDenoted L rho aa ==>
    CL_proofPW (CL_Env_findQ env) (CL_Env_findTableQ env) a = SOME pw ==>
    CL_PropWhen_isProp pw ==>
    CL_Semantics_interp L rho aa = CL_SetTheory_pt L
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  gen_tac >> strip_tac >>
  Induct_on `n` >- simp [] >>
  Cases_on `a` >>
  rpt strip_tac >> fs [CL_proofPW_def, CL_Expr_proofDepth_def] >>
  TRY (qpat_x_assum `CL_headProofPW _ _ _ = SOME _` (fn h =>
    assume_tac h >> irule CL_Model_Rules_prf_head >> metis_tac []) >> NO_TAC) >-
  (rename1 `CL_Verify_denote m env phi d (CL_Expr_app f arg) = SOME aa` >>
   drule CL_Verify_denote_app_inv >> strip_tac >> gvs [] >>
   simp [CL_Semantics_interp_app] >>
   ‘CL_Semantics_interp L rho fa = CL_SetTheory_pt L’ by
     (first_x_assum (qspec_then `f` mp_tac) >>
      impl_tac >- decide_tac >>
      disch_then (qspecl_then [`d`,`Deltaa`,`fa`,`rho`,`pw`] mp_tac) >>
      impl_tac >- metis_tac [CL_Model_Rules_Frame_app_fn] >>
      impl_tac >- metis_tac [CL_Model_CtxOkS_app_fn] >>
      simp [] >>
      impl_tac >- metis_tac [CL_Model_LeavesGr_app_fn] >>
      impl_tac >- metis_tac [CL_Semantics_WellDenoted_app_fn] >> simp []) >>
   simp [CL_SetTheory_app_pt]) >-
  (rename1 `CL_Verify_denote m env phi d (CL_Expr_lam A B) = SOME aa` >>
   drule CL_Verify_denote_lam_inv >> strip_tac >> gvs [] >>
   simp [CL_Semantics_interp_lam] >>
   irule CL_SetModel_lamV_eq_pt >> simp [] >> rpt strip_tac >>
   rename1 `L.Mem x (CL_Semantics_interp L rho ta)` >>
   qspecl_then [`CL_Env_findQ env`,`CL_Env_findTableQ env`,`CL_Expr_fvar d A`,`B`,`0`,`pw`]
     mp_tac CL_proofPW_instantiate1 >> simp [] >> strip_tac >>
   ‘CL_Model_CtxOkS L env m phi d Deltaa A’ by metis_tac [CL_Model_CtxOkS_lam_ty] >>
   ‘CL_Model_CtxOkS L env m phi d Deltaa B’ by metis_tac [CL_Model_CtxOkS_lam_body] >>
   ‘CL_Model_LeavesGr L env m phi d A rho’ by metis_tac [CL_Model_LeavesGr_lam_ty] >>
   ‘CL_Model_LeavesGr L env m phi d B rho’ by metis_tac [CL_Model_LeavesGr_lam_body] >>
   ‘CL_Model_WellDenotedTy L rho ta’ by metis_tac [CL_Semantics_WellDenoted_lam_dom] >>
   qpat_x_assum `!a. CL_Expr_proofDepth a < n ==> _`
     (qspec_then `CL_Expr_instantiate1 B (CL_Expr_fvar d A) 0` mp_tac) >>
   impl_tac >- (fs [] >> decide_tac) >>
   disch_then (qspecl_then [`d+1`,`ta::Deltaa`,`ba`,`CL_Semantics_cons x rho`,`pw`] mp_tac) >>
   impl_tac >- metis_tac [CL_Model_Rules_Frame_lam_open, CL_Model_Rules_Frame_lam_ty] >>
   impl_tac >- metis_tac [CL_Model_CtxOkS_openS] >>
   simp [] >> impl_tac >- metis_tac [CL_Semantics_Sat_cons] >>
   impl_tac >- metis_tac [CL_Model_LeavesGr_open] >>
   impl_tac >- metis_tac [CL_Semantics_WellDenoted_lam_body] >> simp []) >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_letE A v B) = SOME aa` >>
  drule CL_Verify_denote_letE_inv >> strip_tac >> gvs [] >>
  simp [CL_Semantics_interp_zeta] >>
  qspecl_then [`L`,`env`,`phi`,`m`,`d`,`A`,`v`,`B`,`va`,`ba`] mp_tac CL_Model_Rules_zeta_syntax >>
  simp [CL_Model_Rules_LeavesSub_def] >> strip_tac >>
  qspecl_then [`CL_Env_findQ env`,`CL_Env_findTableQ env`,`v`,`B`,`0`,`pw`]
    mp_tac CL_proofPW_instantiate1 >> simp [] >> strip_tac >>
  qpat_x_assum `!a. CL_Expr_proofDepth a < n ==> _`
    (qspec_then `CL_Expr_instantiate1 B v 0` mp_tac) >>
  impl_tac >- (fs [] >> decide_tac) >>
  disch_then (qspecl_then [`d`,`Deltaa`,`CL_Term_Term_inst ba va 0`,`rho`,`pw`] mp_tac) >>
  simp [] >> impl_tac >- metis_tac [CL_Model_CtxOkS_of_subset] >>
  impl_tac >- metis_tac [CL_Model_LeavesGr_of_subset] >>
  impl_tac >- metis_tac [CL_Semantics_WellDenoted_letE_val, CL_Semantics_WellDenoted_zeta] >> simp []
QED

(* Lean: ConLeche.Model.Rules.prf_of_isProofFast  Model_Rules_ProofFastSound.lean:659 *)
Theorem CL_Model_Rules_prf_of_isProofFast:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d a Deltaa aa.
    CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a ==>
    CL_Model_Rules_Frame d a ==>
    CL_Model_CtxOkS L env m phi d Deltaa a ==>
    CL_Verify_denote m env phi d a = SOME aa ==>
    !rho. CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d a rho ==>
          CL_Semantics_WellDenoted L rho aa ==>
          CL_Semantics_interp L rho aa = CL_SetTheory_pt L
Proof
  rpt strip_tac >> drule CL_isProofFast_inv >> strip_tac >>
  drule CL_Model_Rules_prf_core >> disch_then drule >> disch_then drule >>
  disch_then (qspecl_then [`SUC (CL_Expr_proofDepth a)`,`a`,`d`,`Deltaa`,`aa`,`rho`,`pw`] mp_tac) >>
  simp []
QED
