Theory CL_Model_Rules_InferSound_10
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
  CL_Model_Rules_InferSound_6 CL_Model_Rules_InferSound_7 CL_Model_Rules_InferSound_8
  CL_Model_Rules_InferSound_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Infer.proj_soundFull  Model_Rules_InferSound.lean:827 *)
Theorem CL_Model_Rules_Infer_proj_soundFull:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RulesInputs L env m phi ==>
  (!d sn i pe tpe te us (entry:CL_ProjEntry).
     CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d pe tpe ==>
     CL_Model_Rules_RedSem L env m phi d tpe te ==>
     CL_Expr_getAppFn te = CL_Expr_const sn us ==>
     CL_Env_findProjQ env sn i = SOME entry ==>
     LENGTH (CL_Expr_getAppArgs te) = entry.numParams ==>
     LENGTH us = LENGTH entry.levelParams ==>
     CL_Model_Rules_ProjGuardSem L env m phi entry us ==>
     CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d (CL_Expr_proj sn i pe)
       (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
Proof
  rpt strip_tac >>
  irule CL_Model_Rules_InferSem_of_uniform >>
  simp [] >> rpt gen_tac >> rpt disch_tac >>
  `CL_Model_Rules_Frame d pe` by
    fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
        CL_Expr_fvarLeaves_def] >>
  `CL_Model_CtxOkS L env m phi d Deltaa pe` by
    (drule_all CL_Model_CtxOkS_proj_arg >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_proj _ _ _) = _`
    (strip_assume_tac o MATCH_MP CL_Verify_denote_proj_inv) >>
  rename1 `CL_Verify_denote m env phi d pe = SOME vp` >>
  drule_all CL_Model_Rules_InferSem_apply >>
  simp [CL_Rules_Grade_distinct] >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d tpe = SOME tpea` >>
  `CL_Model_CtxOkS L env m phi d Deltaa tpe` by
    metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  qpat_x_assum `CL_Model_Rules_RedSem _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_RedSem_def]) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`Deltaa`,`tpea`] mp_tac) >> simp [CL_Rules_Grade_distinct] >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d te = SOME tea` >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_Model_TowerEntryLaw L env m phi sn i entry` by
    fs [CL_Model_Rules_RulesInputs_def, CL_Model_TowerOk_def] >>
  qpat_x_assum `CL_Model_TowerEntryLaw _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_TowerEntryLaw_def]) >>
  rename1 `CL_Env_findQ env sn = SOME (CL_ConstantInfo_indInfo cvT capsT)` >>
  rename1 `CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC _ _ iT)` >>
  `CL_Model_TowerGuardAt L env m phi entry us cvC` by
    (qpat_x_assum `CL_Model_Rules_ProjGuardSem _ _ _ _ _ _`
      (mp_tac o Q.SPECL [`cvC`,`entry.numParams`,`entry.numFields`,`iT`] o
        REWRITE_RULE [CL_Model_Rules_ProjGuardSem_def]) >>
     simp [] >> strip_tac >> first_x_assum irule >> simp [] >>
     metis_tac [CL_ConstantInfo_11]) >>
  qpat_x_assum `!us. LENGTH us = LENGTH entry.levelParams ==> _`
    (qspec_then `us` mp_tac) >> simp [] >>
  disch_then (strip_assume_tac o CONJUNCT1) >>
  rename1 `CL_Verify_denote m env phi 0 (CL_projTele _ _) = SOME Ta` >>
  `CL_Expr_mkAppN (CL_Expr_const sn us) (CL_Expr_getAppArgs te) = te` by
    metis_tac [CL_Expr_mkAppN_getApp] >>
  `CL_Verify_denote m env phi d
     (CL_Expr_mkAppN (CL_Expr_const sn us) (CL_Expr_getAppArgs te)) = SOME tea` by simp [] >>
  pop_assum (strip_assume_tac o MATCH_MP CL_Verify_denote_mkAppN_inv) >>
  rename1 `CL_Verify_DenoteSpine m env phi d (CL_Expr_getAppArgs te) vs` >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_const sn us) = SOME vT` >>
  `vT = m sn (CL_Level_substFn phi entry.levelParams us)` by
    (mp_tac (Q.SPECL [`env`,`phi`,`m`,`d`,`sn`,`us`,`CL_ConstantInfo_indInfo cvT capsT`]
                     CL_Verify_denote_const) >>
     simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  qpat_x_assum `vT = _` SUBST_ALL_TAC >>
  qpat_x_assum `tea = _` SUBST_ALL_TAC >>
  `!a. MEM a (CL_Expr_getAppArgs te ++ [pe]) ==>
       CL_Expr_WScoped d a /\ CL_Expr_looseBVarsBounded 0 a` by
    (fs [CL_Model_Rules_Frame_def, MEM_APPEND] >>
     metis_tac [CL_Expr_WScoped_getAppArgs, CL_looseBVarsBounded_getAppArgs]) >>
  `CL_Verify_DenoteSpine m env phi d (CL_Expr_getAppArgs te ++ [pe]) (vs ++ [vp])` by
    metis_tac [CL_Verify_DenoteSpine_snoc] >>
  drule_all CL_Model_Rules_denote_typeAt_peel >> strip_tac >>
  `LENGTH vs = entry.numParams` by metis_tac [CL_Verify_DenoteSpine_length] >>
  `!l. MEM l (CL_Expr_fvarLeaves (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe)) ==>
       MEM l (CL_Expr_fvarLeaves te) \/ MEM l (CL_Expr_fvarLeaves pe)` by
    (`CL_Expr_fvarLeaves (CL_Expr_instantiateLevelParams entry.levelParams us entry.body) = []` by
       metis_tac [CL_projEntry_body_hasFvar, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
     `CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe =
        CL_Expr_instSpine (CL_Expr_getAppArgs te ++ [pe]) entry.numParams
          (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)` by
       metis_tac [CL_ProjEntry_typeAt_eq_instSpine] >>
     rpt strip_tac >>
     qpat_x_assum `MEM l (CL_Expr_fvarLeaves (CL_ProjEntry_typeAt _ _ _ _))` mp_tac >>
     asm_rewrite_tac [] >> disch_then (mp_tac o MATCH_MP (SPEC_ALL CL_fvarLeaves_instSpine)) >>
     simp [MEM_APPEND] >> metis_tac [CL_fvarLeaves_getAppArgs]) >>
  conj_tac
  >- (fs [CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def] >> rpt conj_tac
      >- (irule CL_projEntry_typeAt_WScoped >>
          metis_tac [CL_Expr_WScoped_getAppArgs])
      >- (irule CL_projEntry_typeAt_looseBVars >>
          metis_tac [CL_looseBVarsBounded_getAppArgs])
      >- metis_tac []) >>
  conj_tac
  >- (fs [CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >> metis_tac []) >>
  rename1 `CL_Term_Term_peelPis Ta (vs ++ [vp]) = SOME restA` >>
  qexists_tac `restA` >> simp [] >> rpt gen_tac >> rpt disch_tac >>
  `CL_Model_LeavesGr L env m phi d pe rho` by metis_tac [CL_Model_LeavesGr_proj_arg] >>
  `CL_Model_LeavesGr L env m phi d tpe rho` by
    metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  qpat_x_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d pe rho ==> _`
    (qspec_then `rho` mp_tac) >> simp [CL_Rules_Grade_distinct] >> strip_tac >>
  `CL_Semantics_interp L rho tpea <> CL_SetTheory_pt L` by
    metis_tac [CL_Model_WellDenotedTy_ne_pt] >>
  `CL_Semantics_WellDenoted L rho tpea` by fs [CL_Model_WellDenotedTy_def] >>
  qpat_x_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d tpe rho ==> _`
    (qspec_then `rho` mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!rho vs x rest. _` (qspecl_then [`rho`,`vs`,`vp`,`restA`] mp_tac) >>
  simp [] >> metis_tac []
QED
