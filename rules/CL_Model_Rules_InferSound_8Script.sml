Theory CL_Model_Rules_InferSound_8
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
  CL_Verify_Subst_2 CL_Semantics_LitParams_1 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2
  CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1
  CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvGuards_1
  CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1 CL_Semantics_Frame_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2
  CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1
  CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1
  CL_Semantics_LitStep_1 CL_Semantics_Skeleton_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_InferSoundKit_1 CL_Model_Rules_InferSoundKit_2 CL_Model_Rules_InferSoundKit_3
  CL_Model_Rules_InferSoundKit_4 CL_Model_Rules_InferSound_1 CL_Model_Rules_InferSound_2
  CL_Model_Rules_InferSound_3 CL_Model_Rules_InferSound_4 CL_Model_Rules_InferSound_5
  CL_Model_Rules_InferSound_6 CL_Model_Rules_InferSound_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Infer.app_soundIO  Model_Rules_InferSound.lean:704 *)
Theorem CL_Model_Rules_Infer_app_soundIO:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSemIO L env m phi d f tf ==>
  CL_Model_Rules_RedSem L env m phi d tf (CL_Expr_forallE ty body) ==>
  CL_Rules_Red env d tf (CL_Expr_forallE ty body) ==>
  CL_Model_Rules_InferSemIO L env m phi d (CL_Expr_app f a) (CL_Expr_instantiate1 body a 0)
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_InferSemIO_def, CL_Model_Rules_RedSem_def] >>
  disch_tac >> disch_tac >> disch_tac >> disch_tac >> disch_tac >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [CL_Verify_denote_app] >>
  Cases_on `CL_Verify_denote m env phi d f` >> simp [] >>
  rename1 `CL_Verify_denote m env phi d f = SOME fa` >>
  Cases_on `CL_Verify_denote m env phi d a` >> simp [] >>
  rename1 `CL_Verify_denote m env phi d a = SOME aa` >>
  disch_then (SUBST_ALL_TAC o SYM) >>
  `CL_Model_Rules_Frame d f` by fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  `CL_Model_Rules_Frame d a` by fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  `CL_Model_CtxOkS L env m phi d Deltaa f` by
    metis_tac [CL_Model_CtxOkS_app_fn] >>
  qpat_x_assum `CL_Model_Rules_Frame d f ==>
      !ctx term. _ ==> _ ==> _ /\ _ /\ ?ta. _ /\ !rho. _ ==> _ ==> _ ==> CL_Model_Rules_IORelN _ _ _ _ _ _ _ _ _`
    (fn th => mp_tac (Q.SPECL [`Deltaa`,`fa`] (UNDISCH th))) >> simp [] >>
  strip_tac >> rename1 `CL_Verify_denote m env phi d tf = SOME tfa` >>
  `CL_Model_CtxOkS L env m phi d Deltaa tf` by
    metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  qpat_x_assum `CL_Model_Rules_Frame d tf ==> _`
    (fn th => mp_tac (Q.SPECL [`Deltaa`,`tfa`] (UNDISCH th))) >> simp [] >>
  strip_tac >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_forallE _ _) = SOME _`
    (fn th => strip_assume_tac th >>
      strip_assume_tac (MATCH_MP CL_Verify_denote_forallE_inv th)) >>
  rename1 `CL_Verify_denote m env phi d ty = SOME Aa` >>
  rename1 `CL_Verify_denote m env phi (d + 1) _ = SOME Ba` >>
  fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
      CL_Expr_looseBVarsBounded_def] >>
  `CL_Expr_fvarsBelow d body` by metis_tac [CL_Expr_WScoped_fvarsBelow] >>
  `CL_Verify_denote m env phi d (CL_Expr_instantiate1 body a 0) =
     SOME (CL_Term_Term_inst Ba aa 0)` by
    (mp_tac (Q.SPECL [`env`,`phi`,`m`] CL_Verify_denote_beta) >>
     impl_tac >- metis_tac [CL_Model_EnvModel_acval_closed] >>
     disch_then (fn th => mp_tac th) >>
     impl_tac >- metis_tac [CL_Model_acval_inst_self] >>
     disch_then (qspecl_then [`d`,`ty`,`body`,`a`,`aa`] mp_tac) >> simp []) >>
  conj_tac >-
    (simp [CL_Model_Rules_Frame_def] >> rpt conj_tac
     >- metis_tac [CL_Expr_WScoped_instantiate1_gen]
     >- (mp_tac (Q.SPECL [`body`,`0`] (UNDISCH (Q.SPEC `a` CL_Expr_looseBVarsBounded_instantiate1_gen))) >> simp [])
     >> fs [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
     metis_tac [CL_Expr_fvarLeaves_instantiate1]) >>
  conj_tac >-
    (fs [CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
     metis_tac [CL_Expr_fvarLeaves_instantiate1]) >>
  qexists_tac `CL_Term_Term_inst Ba aa 0` >> simp [] >>
  rpt strip_tac >>
  `CL_Semantics_WellDenoted L rho fa /\ CL_Semantics_WellDenoted L rho aa` by
    metis_tac [CL_Semantics_WellDenoted_app_fn, CL_Semantics_WellDenoted_app_arg] >>
  `CL_SetModel_AppliesTo L (CL_Semantics_interp L rho fa)
     (CL_Semantics_interp L rho aa)` by metis_tac [CL_Semantics_WellDenoted_app_clause] >>
  asm_simp_tac std_ss [CL_Semantics_interp_app] >>
  Cases_on `CL_Semantics_interp L rho fa = CL_SetTheory_pt L` >-
    simp [CL_SetTheory_app_pt, CL_Model_Rules_IORelN_pt] >>
  `CL_Model_LeavesGr L env m phi d f rho` by metis_tac [CL_Model_LeavesGr_app_fn] >>
  qpat_x_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> _ ==> _ ==> CL_Model_Rules_IORelN _ _ _ _ _ _ _ _ _`
    (qspec_then `rho` mp_tac) >> simp [] >>
  disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_Rules_IORelN_def]) >>
  Cases_on `CL_Model_Rules_IOMem L env m phi d tf rho (CL_Semantics_interp L rho fa)` >-
    (`CL_Model_WellDenotedTy L rho tfa /\
       L.Mem (CL_Semantics_interp L rho fa) (CL_Semantics_interp L rho tfa)` by
       metis_tac [CL_Model_Rules_IOMem_of_reading] >>
     `CL_Model_LeavesGr L env m phi d tf rho` by
       metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
     `CL_Semantics_interp L rho tfa <> CL_SetTheory_pt L` by
       metis_tac [CL_Model_WellDenotedTy_ne_pt] >>
     fs [CL_Model_WellDenotedTy_def] >>
     qpat_x_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> _ ==> _ ==> _ ==> _`
       (qspec_then `rho` mp_tac) >> simp [] >> strip_tac >>
     `L.Mem (CL_Semantics_interp L rho fa)
        (CL_SetModel_piV L (CL_Semantics_interp L rho Aa)
          (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) Ba))` by
       metis_tac [CL_Semantics_interp_pi] >>
     `L.Mem (CL_Semantics_interp L rho fa)
        (CL_SetTheory_piSet L (CL_Semantics_interp L rho Aa)
          (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) Ba))` by
       (irule CL_SetModel_mem_piSet_of_mem_piV >> simp []) >>
     `L.Mem (CL_Semantics_interp L rho aa) (CL_Semantics_interp L rho Aa)` by
       (irule CL_SetModel_AppliesTo_mem >> simp [] >>
        qexistsl_tac [`\x. CL_Semantics_interp L (CL_Semantics_cons x rho) Ba`,
                      `CL_Semantics_interp L rho fa`] >> simp []) >>
     irule CL_Model_Rules_IORelN_of_mem >> simp [] >>
     simp [CL_Model_WellDenotedTy_inst0, CL_Semantics_interp_inst0] >>
     conj_tac
     >- (simp [CL_Model_WellDenotedTy_def] >>
         metis_tac [CL_Semantics_WellDenoted_pi_body, CL_Semantics_WellDenoted_pi_fib])
     >> qspecl_then [`L`,`CL_Semantics_interp L rho Aa`,
          `CL_Semantics_interp L rho fa`,`CL_Semantics_interp L rho aa`,
          `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) Ba`]
          mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  `CL_Expr_ioNeutral (CL_Expr_app f a) = CL_Expr_ioNeutral f` by
    simp [CL_Expr_ioNeutral_def, CL_Expr_getAppFn_def] >>
  `~CL_Expr_ioNeutral f` by metis_tac [] >>
  simp [CL_Model_Rules_IORelN_def] >>
  `CL_Model_Rules_IOHered L env m phi d tf rho (CL_Semantics_interp L rho fa)` by
    metis_tac [CL_Model_Rules_IORel_def] >>
  `?ty' body'. tf = CL_Expr_forallE ty' body'` by
    metis_tac [CL_Model_Rules_IOHered__forallE] >>
  `CL_Expr_forallE ty body = tf` by
    (irule CL_Rules_Red_rigid >> simp [CL_Rules_IsRigid_def] >> metis_tac [CL_Rules_IsRigid_def]) >>
  gvs [] >>
  qpat_x_assum `CL_Model_Rules_IOHered _ _ _ _ _ _ _ _`
    mp_tac >> simp [CL_Model_Rules_IOHered_forallE] >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d ty = SOME tya` >>
  `L.Mem (CL_Semantics_interp L rho aa) (CL_Semantics_interp L rho tya)` by
    (qpat_assum `CL_SetModel_AppliesTo _ _ _` (fn ap =>
       qpat_assum `CL_Semantics_interp L rho fa = CL_SetTheory_graph _ _ _`
         (fn gr => mp_tac (REWRITE_RULE [gr] ap))) >>
     simp [CL_SetModel_appliesTo_graph]) >>
  qspecl_then [`L`,`env`,`m`,`phi`,`d`,`a`,`aa`] mp_tac CL_Model_Rules_IORel_substFvarAt >>
  simp [] >>
  disch_then (qspecl_then [`CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0`,
      `d`,`rho`,`CL_SetTheory_app L (CL_Semantics_interp L rho fa) (CL_Semantics_interp L rho aa)`] mp_tac) >>
  simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero,
        CL_Expr_substFvarAt_instantiate1_self, CL_Expr_fvarsBelow_instantiate1] >>
  metis_tac []
QED
