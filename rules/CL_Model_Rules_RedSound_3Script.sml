Theory CL_Model_Rules_RedSound_3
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
  CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1 CL_Model_Reading_Levels_1
  CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1
  CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Red.proj_sound  Model_Rules_RedSound.lean:464 *)
Theorem CL_Model_Rules_Red_proj_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d sn i e (entry:CL_ProjEntry) us (cvC:CL_ConstantVal) nP nF cT.
    CL_Env_findProjQ env sn i = SOME entry ==>
    CL_Expr_getAppFn e = CL_Expr_const entry.ctor us ==>
    i < entry.numFields ==>
    LENGTH (CL_Expr_getAppArgs e) = entry.numParams + entry.numFields ==>
    LENGTH us = LENGTH entry.levelParams ==>
    CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nP nF cT) ==>
    CL_Model_Rules_TeleAritySem L env m phi d
      (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) (CL_Expr_getAppArgs e) ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_proj sn i e)
      (CL_List_getD (CL_Expr_getAppArgs e) (entry.numParams + i) (CL_Expr_bvar 0))
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_RedSem_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  ‘CL_Expr_fvarLeaves (CL_Expr_proj sn i e) = CL_Expr_fvarLeaves e’ by
    simp [CL_Expr_fvarLeaves_def] >>
  ‘CL_Model_Rules_Frame d e’ by
    gvs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
         CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def] >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa e’ by
    fs [CL_Model_CtxOkS_def] >>
  drule CL_Verify_denote_proj_inv >>
  disch_then (qx_choose_then ‘vp’ (qx_choose_then ‘entry0’ strip_assume_tac)) >>
  ‘CL_Model_TowerEntryLaw L env m phi sn i entry’ by
    fs [CL_Model_Rules_RulesInputs_def, CL_Model_TowerOk_def] >>
  qpat_x_assum ‘CL_Model_TowerEntryLaw _ _ _ _ _ _ _’ mp_tac >>
  PURE_REWRITE_TAC [CL_Model_TowerEntryLaw_def] >> strip_tac >>
  ‘! (cv0:CL_ConstantVal) a b c.
     CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cv0 a b c) ==>
     cv0 = cvC’ by metis_tac [optionTheory.SOME_11, CL_ConstantInfo_11] >>
  ‘cvC' = cvC’ by metis_tac [] >>
  pop_assum SUBST_ALL_TAC >>
  ‘cvC.levelParams = entry.levelParams’ by metis_tac [] >>
  ‘CL_ProjOkT env’ by fs [CL_Model_EnvModel_def] >>
  ‘CL_TowerHead env entry’ by metis_tac [CL_ProjOkT_towerHead] >>
  ‘IS_SOME (CL_Expr_stripPis (entry.numParams + entry.numFields) cvC.type)’ by
    (fs [CL_TowerHead_def] >> metis_tac []) >>
  ‘LENGTH us = LENGTH cvC.levelParams’ by fs [] >>
  qabbrev_tac ‘ty = CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type’ >>
  qabbrev_tac ‘args = CL_Expr_getAppArgs e’ >>
  qabbrev_tac ‘fa = m entry.ctor (CL_Level_substFn phi entry.levelParams us)’ >>
  ‘CL_Verify_denote m env phi d (CL_Expr_const entry.ctor us) = SOME fa’ by
    (qunabbrev_tac ‘fa’ >>
     qpat_x_assum ‘CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nP nF cT)’
       (fn h => mp_tac (MATCH_MP (Q.SPECL [‘env’, ‘phi’, ‘m’, ‘d’, ‘(entry:CL_ProjEntry).ctor’, ‘us’,
         ‘CL_ConstantInfo_ctorInfo cvC nP nF cT’] CL_Verify_denote_const) h)) >>
     fs [CL_ConstantInfo_toConstantVal_def]) >>
  ‘CL_Expr_mkAppN (CL_Expr_const entry.ctor us) args = e’ by
    (qunabbrev_tac ‘args’ >> metis_tac [CL_Expr_mkAppN_getApp]) >>
  ‘CL_Verify_denote m env phi d (CL_Expr_mkAppN (CL_Expr_const entry.ctor us) args) = SOME vp’ by
    metis_tac [] >>
  drule CL_Verify_denote_mkAppN_inv >>
  disch_then (qx_choose_then ‘vf’ (qx_choose_then ‘vs’ strip_assume_tac)) >>
  ‘vf = fa’ by metis_tac [optionTheory.SOME_11] >>
  ‘vp = CL_Term_Term_mkAppN fa vs’ by metis_tac [] >>
  qabbrev_tac ‘k = entry.numParams + i’ >>
  ‘k < LENGTH args’ by fs [Abbr ‘k’] >>
  ‘LENGTH args = LENGTH vs’ by metis_tac [CL_Verify_DenoteSpine_length] >>
  ‘k < LENGTH vs’ by simp [] >>
  ‘MEM (CL_List_getD args k (CL_Expr_bvar 0)) args’ by simp [CL_getD_mem] >>
  ‘(!x. MEM x args ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x)’ by
    (qunabbrev_tac ‘args’ >> metis_tac [CL_Model_Rules_frame_spine]) >>
  conj_tac >- metis_tac [] >>
  conj_tac >-
    (simp [CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
     qunabbrev_tac ‘args’ >> metis_tac [CL_fvarLeaves_getAppArgs]) >>
  qexists_tac ‘CL_List_getD vs k CL_Term_instInhabitedTerm’ >>
  conj_tac >- metis_tac [CL_Verify_DenoteSpine_getD_read] >>
  ‘CL_ConstWF env (CL_ConstantInfo_ctorInfo cvC nP nF cT)’ by
    metis_tac [CL_Model_EnvModel_def, CL_EnvWF_def, CL_Env_findQ_mem] >>
  ‘~CL_Expr_hasFvar ty /\ CL_Expr_looseBVarsBounded 0 ty’ by
    fs [Abbr ‘ty’, CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def,
        CL_Expr_hasFvar_instantiateLevelParams,
        CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  ‘CL_Model_Rules_Frame d ty’ by
    simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_of_not_hasFvar,
          CL_Expr_LeavesBounded_of_not_hasFvar] >>
  ‘CL_Expr_fvarLeaves ty = []’ by simp [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa ty’ by fs [CL_Model_CtxOkS_def] >>
  ‘CL_Model_ConstType L env m phi’ by fs [CL_Model_Rules_RulesInputs_def] >>
  qpat_x_assum ‘CL_Model_ConstType _ _ _ _’
    (mp_tac o Q.SPECL [‘0’, ‘(entry:CL_ProjEntry).ctor’, ‘CL_ConstantInfo_ctorInfo cvC nP nF cT’, ‘us’] o
      REWRITE_RULE [CL_Model_ConstType_def]) >>
  simp [CL_ConstantInfo_toConstantVal_def] >>
  impl_tac >- metis_tac [optionTheory.SOME_11, CL_ConstantInfo_11] >>
  disch_then (qx_choose_then ‘ta’ strip_assume_tac) >>
  ‘CL_Verify_denote m env phi 0 ty = SOME ta’ by fs [Abbr ‘ty’] >>
  ‘CL_Verify_denote m env phi d ty = SOME ta’ by
    metis_tac [CL_Verify_denote_depth_of_closed, CL_Verify_denote_liftN_eq_self,
               CL_Model_EnvModel_acval_closed, CL_Model_EnvModel_def] >>
  ‘CL_Model_Rules_PiChain (LENGTH vs) ta’ by
    (qunabbrev_tac ‘ty’ >> metis_tac [CL_Model_Rules_piChain_of_stripPis,
               CL_Expr_stripPis_instantiateLevelParams_isSome]) >>
  ‘!rho rest.
       LENGTH vs = entry.numParams + entry.numFields ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN fa vs) ==>
       CL_Model_TeleFit L rho ta (MAP (CL_Semantics_interp L rho) vs) rest ==>
       CL_Semantics_interp L rho (CL_Verify_projNV (i + 1) (CL_Term_Term_mkAppN fa vs)) <>
         CL_SetTheory_pt L ==>
       CL_Semantics_interp L rho (CL_Verify_projNV (i + 1) (CL_Term_Term_mkAppN fa vs)) =
         CL_Semantics_interp L rho (CL_List_getD vs k CL_Term_instInhabitedTerm)’ by
    (qpat_x_assum ‘!us0. LENGTH us0 = LENGTH entry.levelParams ==> _’
       (mp_tac o Q.SPEC ‘us’) >>
     fs [Abbr ‘ty’, Abbr ‘fa’, Abbr ‘k’] >>
     strip_tac >> metis_tac [optionTheory.SOME_11]) >>
  ‘?resta. !rho.
       CL_Semantics_Sat L Deltaa rho ==>
       CL_Model_LeavesGr L env m phi d ty rho ==>
       (!x. MEM x args ==> CL_Model_LeavesGr L env m phi d x rho) ==>
       CL_Semantics_WellDenoted L rho ta ==>
       (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==>
       (CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN fa vs) /\
        L.Mem (CL_Semantics_interp L rho fa) (CL_Semantics_interp L rho ta) /\
        CL_Semantics_interp L rho (CL_Term_Term_mkAppN fa vs) <> CL_SetTheory_pt L) ==>
       CL_Model_TeleFitPA L rho ta vs resta /\ CL_Semantics_WellDenoted L rho resta’ by
    (qpat_x_assum ‘CL_Model_Rules_TeleAritySem _ _ _ _ _ _ _’
       (mp_tac o REWRITE_RULE [CL_Model_Rules_TeleAritySem_def]) >>
     simp [] >> disch_then (mp_tac o Q.SPECL [‘Deltaa’, ‘ta’, ‘fa’, ‘vs’]) >> simp []) >>
  rpt (gen_tac ORELSE disch_tac) >>
  ‘CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN fa vs)’ by
    metis_tac [CL_Model_Rules_ProjAV_hoistV] >>
  ‘!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x’ by
    metis_tac [CL_Model_Rules_hoist_spineV] >>
  conj_tac >- metis_tac [CL_getD_mem] >>
  ‘CL_Model_LeavesGr L env m phi d e rho’ by
    metis_tac [CL_Model_LeavesGr_of_subset] >>
  ‘!x. MEM x args ==> CL_Model_LeavesGr L env m phi d x rho’ by
    (qunabbrev_tac ‘args’ >> metis_tac [CL_Model_Rules_leavesGr_spine]) >>
  ‘CL_Model_LeavesGr L env m phi d ty rho’ by
    metis_tac [CL_Model_LeavesGr_of_fvarLeaves_nil] >>
  ‘CL_Semantics_WellDenoted L rho ta’ by fs [CL_Model_WellDenotedTy_def] >>
  ‘L.Mem (CL_Semantics_interp L rho fa) (CL_Semantics_interp L rho ta)’ by
    fs [Abbr ‘fa’] >>
  ‘CL_Semantics_interp L rho (CL_Term_Term_mkAppN fa vs) <> CL_SetTheory_pt L’ by
    metis_tac [CL_Semantics_projNV_interp, CL_SetTheory_Tower_projS_pt] >>
  ‘CL_Model_TeleFitPA L rho ta vs resta’ by metis_tac [] >>
  ‘CL_Model_TeleFit L rho ta (MAP (CL_Semantics_interp L rho) vs)
      (CL_Semantics_interp L rho resta)’ by
    metis_tac [CL_Model_Rules_teleFit_of_teleFitPA] >>
  metis_tac []
QED
