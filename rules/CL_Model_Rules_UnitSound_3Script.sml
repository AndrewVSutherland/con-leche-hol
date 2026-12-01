Theory CL_Model_Rules_UnitSound_3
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
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_IotaSoundKit_1
  CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2 CL_Model_Rules_UnitSound_1
  CL_Model_Rules_UnitSound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem unit_table_info_local[local]:
  CL_Model_Rules_RulesInputs L env m phi ==>
  CL_Env_findTableQ env SS = SOME (tbl:CL_ProjTable) ==>
  CL_Env_findQ env SS = SOME (CL_ConstantInfo_indInfo cvS caps) ==>
  cvS.levelParams = tbl.levelParams /\ CL_Model_TowerEtaLaw L env m phi SS tbl
Proof
  rw[CL_Model_Rules_RulesInputs_def, CL_Model_TowerOk_def] >>
  res_tac >> fs[CL_Model_TowerTableLaw_def] >> gvs[]
QED

Theorem unit_ctor_levels_local[local]:
  CL_Model_EnvModel L env m ==>
  CL_Env_findTableQ env SS = SOME (tbl:CL_ProjTable) ==>
  CL_Env_findQ env tbl.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc Tc) ==>
  cvC.levelParams = tbl.levelParams
Proof
  rw[CL_Model_EnvModel_def, CL_ProjOkT_def] >>
  res_tac >> fs[CL_TableHead_def] >> gvs[]
QED

Theorem unit_fold_interp_local[local]:
  !tsa z. FOLDL (\r a. CL_SetTheory_app L r (CL_Semantics_interp L rho a)) z tsa =
       FOLDL (CL_SetTheory_app L) z (MAP (CL_Semantics_interp L rho) tsa)
Proof
  Induct >> simp[]
QED

(* Lean: ConLeche.Model.Rules.UnitLike.struct_sound  Model_Rules_UnitSound.lean:399 *)
Theorem CL_Model_Rules_UnitLike_struct_sound:
  CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RulesInputs L env m phi ==>
  !d n TT w tele. CL_Model_Rules_RedSem L env m phi d TT w ==>
    CL_unitLikeShape env w = SOME (tele, n) ==>
    CL_Model_Rules_UnitFieldsSem L env m phi d tele n ==>
    CL_Model_Rules_UnitLikeSem L env m phi d TT
Proof
  rw[CL_Model_Rules_UnitLikeSem_def] >>
  drule_all CL_Model_Rules_red_ty_at >> strip_tac >>
  drule CL_unitLikeShape_some >> strip_tac >>
  drule_all unit_table_info_local >> strip_tac >>
  drule_all unit_ctor_levels_local >> strip_tac >>
  `LENGTH us = LENGTH (tbl:CL_ProjTable).levelParams` by metis_tac[] >>
  qpat_x_assum `CL_Model_TowerEtaLaw _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_TowerEtaLaw_def]) >>
  disch_then (qspecl_then [`cvS`,`caps`] mp_tac) >> simp[] >>
  disch_then (qspec_then `us` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `CL_Model_EtaCoherent _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_EtaCoherent_def]) >>
  disch_then (qspecl_then [`cvC`,`nPc`,`nFc`,`Tc`] mp_tac) >> simp[] >> strip_tac >>
  `CL_Model_ConstType L env m phi` by fs[CL_Model_Rules_RulesInputs_def] >>
  mp_tac (Q.SPECL [`L`] CL_Model_Rules_constTy_pkg) >> simp[] >>
  disch_then (qspecl_then [`env`,`phi`,`m`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`tbl.ctor`,`CL_ConstantInfo_ctorInfo cvC nPc nFc Tc`] mp_tac) >>
  simp[CL_ConstantInfo_toConstantVal_def] >>
  disch_then (qspec_then `us` mp_tac) >> simp[] >> strip_tac >>
  `TCa = ta` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `TCa = ta` SUBST_ALL_TAC >>
  `CL_Verify_denote m env phi d
     (CL_Expr_mkAppN (CL_Expr_const SS us) (CL_Expr_getAppArgs w)) = SOME wa` by
    metis_tac[CL_Expr_mkAppN_getApp] >>
  drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
  `CL_Verify_denote m env phi d (CL_Expr_const SS us) =
     SOME (m SS (CL_Level_substFn phi (tbl:CL_ProjTable).levelParams us))` by
    (ONCE_REWRITE_TAC [GSYM (ASSUME ``(cvS:CL_ConstantVal).levelParams = (tbl:CL_ProjTable).levelParams``)] >>
     qspecl_then [`env`,`phi`,`m`,`d`,`SS`,`us`,`CL_ConstantInfo_indInfo cvS caps`]
       mp_tac CL_Verify_denote_const >> simp[CL_ConstantInfo_toConstantVal_def]) >>
  `fa = m SS (CL_Level_substFn phi (tbl:CL_ProjTable).levelParams us)` by
    metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fa = _` SUBST_ALL_TAC >>
  qpat_x_assum `wa = _` SUBST_ALL_TAC >>
  `CL_SetTheory_IsTy L (CL_Semantics_interp L rho Ta)` by fs[CL_Model_WellDenotedTy_def] >>
  qspecl_then [`L`,`CL_Semantics_interp L rho Ta`,`x`,`y`] irule CL_SetTheory_IsTy_eq_of_ne_pt >>
  qexistsl_tac [`L`,`Ta`,`rho`] >>
  simp[] >> strip_tac >> strip_tac >>
  qabbrev_tac `head = m SS (CL_Level_substFn phi (tbl:CL_ProjTable).levelParams us)` >>
  qabbrev_tac `ts = MAP (CL_Semantics_interp L rho) vs` >>
  `CL_Model_FamFit L rho head ts` by
    (rw[CL_Model_FamFit_def] >> qexists_tac `vs` >> simp[Abbr`ts`] >>
     metis_tac[CL_SetTheory_IsTy_ne_pt]) >>
  `LENGTH ts = (tbl:CL_ProjTable).numParams` by
    (simp[Abbr`ts`] >> metis_tac[CL_Verify_DenoteSpine_length]) >>
  `CL_Semantics_interp L rho Ta = FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho head) ts` by
    fs[CL_Semantics_interp_mkAppN, unit_fold_interp_local, Abbr`ts`] >>
  `L.Mem x (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho head) ts) /\
   L.Mem y (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho head) ts)` by metis_tac[] >>
  qpat_x_assum `!rho ts x. _ ==> _ ==> _ ==> _ ==> ?restC. _`
     (fn th => qspecl_then [`rho`,`ts`,`x`] mp_tac th >>
               qspecl_then [`rho`,`ts`,`y`] mp_tac th) >> simp[] >>
  disch_then (qx_choose_then `ry` assume_tac) >>
  disch_then (qx_choose_then `rx` assume_tac) >>
  qabbrev_tac `cty = CL_Expr_instantiateLevelParams (tbl:CL_ProjTable).levelParams us (cvC:CL_ConstantVal).type` >>
  `CL_unitFieldTele cty (LENGTH (CL_Expr_getAppArgs w)) (CL_Expr_getAppArgs w) = SOME tele` by metis_tac[] >>
  `(!a. MEM a (CL_Expr_getAppArgs w) ==> CL_Expr_WScoped d a /\ CL_Expr_looseBVarsBounded 0 a)` by
    (fs[CL_Model_Rules_Frame_def] >> metis_tac[CL_Expr_WScoped_getAppArgs, CL_looseBVarsBounded_getAppArgs]) >>
  `CL_Expr_fvarsBelow d cty` by metis_tac[CL_Expr_WScoped_of_not_hasFvar, CL_Expr_WScoped_fvarsBelow] >>
  qpat_x_assum `!k. CL_Verify_denote _ _ _ k cty = SOME ta` (qspec_then `d` assume_tac) >>
  drule_all CL_Model_Rules_unitTele_fit >> strip_tac >>
  `!v. MEM v vs ==> CL_Semantics_WellDenoted L rho v` by metis_tac[CL_Model_Rules_hoist_spineV] >>
  qpat_x_assum `!rho vs r. CL_Semantics_WellDenoted _ _ _ ==> _ ==> _ ==> _`
     (fn th => qspecl_then [`rho`,`MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST (tbl:CL_ProjTable).numFields)`,`rx`] mp_tac th >>
               qspecl_then [`rho`,`MAP (\j. CL_SetTheory_Tower_projS L (j + 1) y) (COUNT_LIST (tbl:CL_ProjTable).numFields)`,`ry`] mp_tac th) >>
  qpat_x_assum `Abbrev (ts = _)`
    (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >> strip_tac >>
  `!a. MEM a (CL_Expr_getAppArgs w) ==> CL_Expr_looseBVarsBounded 0 a` by metis_tac[] >>
  drule_all CL_Model_Rules_unitFieldTele_frame >> strip_tac >>
  `!l. MEM l (CL_Expr_fvarLeaves tele) ==> MEM l (CL_Expr_fvarLeaves w)` by
    metis_tac[CL_fvarLeaves_getAppArgs] >>
  `CL_Model_Rules_Frame d tele` by
    (fs[CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def] >> metis_tac[CL_unitFieldTele_WScoped]) >>
  `CL_Model_CtxOkS L env m phi d Deltaa tele` by metis_tac[CL_Model_CtxOkS_of_subset] >>
  `CL_Model_LeavesGr L env m phi d tele rho` by metis_tac[CL_Model_LeavesGr_of_subset] >>
  qpat_x_assum `CL_Model_Rules_UnitFieldsSem _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_UnitFieldsSem_def]) >>
  disch_then (fn th => first_assum (mp_tac o MP th)) >>
  disch_then (qspecl_then [`Deltaa`,`telea`] mp_tac) >>
  rpt (disch_then (fn th => first_assum (mp_tac o MP th))) >>
  disch_then (qspec_then `rho` mp_tac) >>
  rpt (disch_then (fn th => first_assum (mp_tac o MP th))) >>
  disch_then (qspecl_then [`MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST (tbl:CL_ProjTable).numFields)`,
                          `MAP (\j. CL_SetTheory_Tower_projS L (j + 1) y) (COUNT_LIST (tbl:CL_ProjTable).numFields)`, `rx`,`ry`] mp_tac) >>
  simp[rich_listTheory.LENGTH_COUNT_LIST] >> strip_tac >>
  qpat_x_assum `!rho ts x. _ ==> _ ==> _ ==> x = _`
    (fn th =>
       qspecl_then [`rho`,`ts`,`x`] mp_tac th >>
       rpt (disch_then (fn h => first_assum (mp_tac o MP h))) >> disch_tac >>
       qspecl_then [`rho`,`ts`,`y`] mp_tac th >>
       rpt (disch_then (fn h => first_assum (mp_tac o MP h))) >> disch_tac) >>
  qpat_x_assum `x = FOLDL _ _ _` (fn hx =>
  qpat_x_assum `y = FOLDL _ _ _` (fn hy =>
  qpat_x_assum `MAP _ _ = MAP _ _` (fn hp =>
    ACCEPT_TAC (TRANS (REWRITE_RULE [hp] hx) (SYM hy)))))
QED
