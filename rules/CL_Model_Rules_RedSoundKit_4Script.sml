Theory CL_Model_Rules_RedSoundKit_4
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
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1
  CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1
  CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1
  CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1
  CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.teleFit_of_teleFitPA  Model_Rules_RedSoundKit.lean:620 *)
Theorem CL_Model_Rules_teleFit_of_teleFitPA:
  !L rho TT ass resta. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH ass) TT ==> CL_Model_TeleFitPA L rho TT ass resta ==>
    CL_Model_TeleFit L rho TT (MAP (CL_Semantics_interp L rho) ass) (CL_Semantics_interp L rho resta)
Proof
  rpt gen_tac >> strip_tac >>
  qsuff_tac `!TT ass resta. CL_Model_TeleFitPA L rho TT ass resta ==>
    CL_Model_Rules_PiChain (LENGTH ass) TT ==>
    CL_Model_TeleFit L rho TT (MAP (CL_Semantics_interp L rho) ass) (CL_Semantics_interp L rho resta)`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFitPA_ind >>
  simp [CL_Model_TeleFit_nil, CL_Model_Rules_PiChain_def] >> rpt strip_tac >>
  irule CL_Model_TeleFit_cons >> simp [] >>
  irule CL_Model_Rules_teleFit_of_inst0 >> simp [] >>
  metis_tac [CL_Model_Rules_PiChain_inst]
QED

(* Lean: ConLeche.Model.Rules.piChain_of_teleFit  Model_Rules_RedSoundKit.lean:636 *)
Theorem CL_Model_Rules_piChain_of_teleFit:
  !L rho TT xs rest. CL_SetTheory L ==> CL_Model_TeleFit L rho TT xs rest ==> CL_Model_Rules_PiChain (LENGTH xs) TT
Proof
  rpt gen_tac >> strip_tac >>
  qsuff_tac `!rho TT xs rest. CL_Model_TeleFit L rho TT xs rest ==> CL_Model_Rules_PiChain (LENGTH xs) TT`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFit_ind >> simp [CL_Model_Rules_PiChain_def]
QED

(* Lean: ConLeche.Model.Rules.teleFitPA_of_teleFit  Model_Rules_RedSoundKit.lean:643 *)
Theorem CL_Model_Rules_teleFitPA_of_teleFit:
  !L rho vs TT rest. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH vs) TT ==>
    CL_Model_TeleFit L rho TT (MAP (CL_Semantics_interp L rho) vs) rest ==>
    ?resta. CL_Model_TeleFitPA L rho TT vs resta
Proof
  rpt gen_tac >> strip_tac >>
  qid_spec_tac `rest` >> qid_spec_tac `TT` >> qid_spec_tac `vs` >>
  Induct >> simp []
  >- metis_tac [CL_Model_TeleFitPA_nil] >>
  rpt gen_tac >> disch_tac >>
  drule (REWRITE_RULE [GSYM ADD1] CL_Model_Rules_piChain_succ_inv) >>
  strip_tac >> gvs [] >>
  simp [Once CL_Model_TeleFit_cases] >> rpt strip_tac >>
  `CL_Model_Rules_PiChain (LENGTH vs) (CL_Term_Term_inst B h 0)` by
    metis_tac [CL_Model_Rules_PiChain_inst] >>
  `CL_Model_TeleFit L rho (CL_Term_Term_inst B h 0)
     (MAP (CL_Semantics_interp L rho) vs) rest` by
    (irule CL_Model_Rules_teleFit_inst0_of >> simp []) >>
  metis_tac [CL_Model_TeleFitPA_cons]
QED

(* Lean: ConLeche.Model.Rules.teleFit_eq_of_cond  Model_Rules_RedSoundKit.lean:658 *)
Theorem CL_Model_Rules_teleFit_eq_of_cond:
  !L ass bs TT rho r1 r2. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho TT ==>
    CL_Model_TeleFit L rho TT ass r1 ==> CL_Model_TeleFit L rho TT bs r2 ==> LENGTH ass = LENGTH bs ==>
    (!p. MEM p (ZIP (ass, bs)) ==> FST p <> CL_SetTheory_pt L ==> SND p <> CL_SetTheory_pt L ==> FST p = SND p) ==>
    ass = bs
Proof
  rpt gen_tac >> strip_tac >>
  qid_spec_tac `r2` >> qid_spec_tac `r1` >> qid_spec_tac `rho` >>
  qid_spec_tac `TT` >> qid_spec_tac `bs` >> qid_spec_tac `ass` >>
  Induct >> Cases_on `bs` >> simp [] >>
  rpt gen_tac >> disch_tac >>
  ntac 2 (disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases])) >>
  rpt disch_tac >> gvs [CL_Semantics_WellDenoted_pi] >>
  `h' = h` by metis_tac [CL_SetTheory_IsTy_eq_of_ne_pt, FST, SND] >>
  gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.denoteDefnInst  Model_Rules_RedSoundKit.lean:684 *)
Theorem CL_Model_Rules_denoteDefnInst:
  !L env m. CL_SetTheory L ==> CL_Model_EnvModel L env m ==> CL_Model_AcvalDefnInst L env m ==>
    !phi (cv:CL_ConstantVal) value us.
      (?hint. MEM (CL_ConstantInfo_defnInfo cv value hint) env.consts) ==>
      ?t. CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us value) = SOME t /\
          CL_Model_LeafReads L (m cv.name (CL_Level_substFn phi cv.levelParams us)) t
Proof
  rpt strip_tac >>
  `CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us value) =
   CL_Verify_denote m env (CL_Level_substFn phi cv.levelParams us) 0 value` by
    (irule CL_Model_denotePInstLevels >> metis_tac []) >>
  simp [] >> fs [CL_Model_AcvalDefnInst_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.wd_interp_mkAppN  Model_Rules_RedSoundKit.lean:694 *)
Theorem CL_Model_Rules_wd_interp_mkAppN:
  !L rho vs f g. CL_SetTheory L ==> (CL_Semantics_WellDenoted L rho f ==> CL_Semantics_WellDenoted L rho g) ==> CL_Semantics_interp L rho f = CL_Semantics_interp L rho g ==>
    (CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f vs) ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN g vs)) /\
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f vs) = CL_Semantics_interp L rho (CL_Term_Term_mkAppN g vs)
Proof
  ntac 2 gen_tac >> Induct >> simp [CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`CL_Term_Term_app f h`, `CL_Term_Term_app g h`] mp_tac) >>
  simp [CL_Semantics_interp_app, CL_Semantics_WellDenoted_app]
QED

(* Lean: ConLeche.Model.Rules.deltaCore  Model_Rules_RedSoundKit.lean:709 *)
Theorem CL_Model_Rules_deltaCore:
  !L env phi m d e n us ci (cv:CL_ConstantVal) value ea t. CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Expr_getAppFn e = CL_Expr_const n us ==> CL_Env_findQ env n = SOME ci ==> CL_ConstantInfo_toConstantVal ci = cv ==>
    LENGTH us = LENGTH cv.levelParams ==> ~CL_Expr_hasFvar value ==>
    (!k. CL_Term_Term_liftN 1 t k = t) ==>
    CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us value) = SOME t ==>
    CL_Model_LeafReads L (m (CL_ConstantInfo_name ci) (CL_Level_substFn phi cv.levelParams us)) t ==>
    CL_Verify_denote m env phi d e = SOME ea ==>
    ?ea'. CL_Verify_denote m env phi d (CL_Expr_mkAppN (CL_Expr_instantiateLevelParams cv.levelParams us value) (CL_Expr_getAppArgs e)) = SOME ea' /\
          (!rho. CL_Semantics_WellDenoted L rho ea ==> CL_Semantics_WellDenoted L rho ea' /\ CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea')
Proof
  rpt strip_tac >>
  `CL_ConstantInfo_name ci = n` by
    (qpat_x_assum `CL_Env_findQ _ _ = _` mp_tac >> simp [CL_Env_findQ_def] >>
     qspec_tac (`env.consts`, `cs:CL_ConstantInfo list`) >>
     Induct >> rw [FIND_thm] >> gvs []) >>
  `CL_Verify_denote m env phi d
      (CL_Expr_mkAppN (CL_Expr_getAppFn e) (CL_Expr_getAppArgs e)) = SOME ea` by
    simp [CL_Expr_mkAppN_getApp] >>
  drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_getAppFn _) = _` mp_tac >>
  simp [CL_Verify_denote_def] >> strip_tac >>
  `CL_Verify_denote m env phi d
      (CL_Expr_instantiateLevelParams cv.levelParams us value) = SOME t` by
    (irule CL_Verify_denote_depth_of_closed >>
     simp [CL_Expr_hasFvar_instantiateLevelParams] >>
     metis_tac [CL_Model_EnvModel_acval_closed]) >>
  qexists_tac `CL_Term_Term_mkAppN t vs` >> conj_tac
  >- metis_tac [CL_Verify_denote_mkAppN] >>
  rpt strip_tac >>
  `CL_Semantics_WellDenoted L rho fa ==> CL_Semantics_WellDenoted L rho t` by
    (fs [CL_Model_LeafReads_def] >> metis_tac []) >>
  `CL_Semantics_interp L rho fa = CL_Semantics_interp L rho t` by
    (fs [CL_Model_LeafReads_def, CL_Semantics_interp_def] >> metis_tac [CL_Semantics_interp_def]) >>
  mp_tac (Q.SPECL [`L`, `rho`, `vs`, `fa`, `t`] CL_Model_Rules_wd_interp_mkAppN) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.denote_unfoldDefinition  Model_Rules_RedSoundKit.lean:754 *)
Theorem CL_Model_Rules_denote_unfoldDefinition:
  !L env phi m. CL_SetTheory L ==> CL_Model_EnvModel L env m ==> CL_Model_AcvalDefnInst L env m ==>
    !d e e' ea. CL_unfoldDefinition env e = SOME e' ==> CL_Verify_denote m env phi d e = SOME ea ==>
    ?ea'. CL_Verify_denote m env phi d e' = SOME ea' /\
          (!rho. CL_Semantics_WellDenoted L rho ea ==> CL_Semantics_WellDenoted L rho ea' /\ CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea')
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_unfoldDefinition _ _ = _` mp_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_unfoldDefinition_def] >>
  rename1 `CL_Expr_getAppFn e = CL_Expr_const n us` >>
  Cases_on `CL_Env_findQ env n` >> simp [] >>
  Cases_on `x` >> simp [] >>
  TRY IF_CASES_TAC >> simp [] >> strip_tac >> gvs [] >>
  rename1 `CL_Expr_getAppFn e = CL_Expr_const n us` >>
  rename1 `CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv value hint)` >>
  `MEM (CL_ConstantInfo_defnInfo cv value hint) env.consts` by
    metis_tac [CL_Env_findQ_mem] >>
  `CL_ConstWF env (CL_ConstantInfo_defnInfo cv value hint)` by
    (fs [CL_Model_EnvModel_def, CL_EnvWF_def] >> metis_tac []) >>
  `~CL_Expr_hasFvar value /\ CL_Expr_looseBVarsBounded 0 value` by
    fs [CL_ConstWF_def] >>
  mp_tac (Q.SPECL [`L`,`env`,`m`] CL_Model_Rules_denoteDefnInst) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (qspecl_then [`phi`, `cv`, `value`, `us`] mp_tac) >>
  impl_tac >- metis_tac [] >> strip_tac >>
  `CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us value) =
   CL_Verify_denote m env (CL_Level_substFn phi cv.levelParams us) 0 value` by
    (irule CL_Model_denotePInstLevels >> metis_tac []) >>
  `!k. CL_Term_Term_liftN 1 t k = t` by
    (fs [CL_Model_EnvModel_def] >>
     metis_tac [CL_Verify_denote_liftN_eq_self]) >>
  mp_tac (Q.SPECL [`L`, `env`, `phi`, `m`, `d`, `e`, `n`, `us`,
    `CL_ConstantInfo_defnInfo cv value hint`, `cv`, `value`, `ea`, `t`]
    CL_Model_Rules_deltaCore) >>
  simp [CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_name_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.interp_mkAppN_of_pt  Model_Rules_RedSoundKit.lean:790 *)
Theorem CL_Model_Rules_interp_mkAppN_of_pt:
  !L rho f. CL_SetTheory L ==> CL_Semantics_interp L rho f = CL_SetTheory_pt L ==> !ass. CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) = CL_SetTheory_pt L
Proof
  rpt gen_tac >> strip_tac >>
  qsuff_tac `!ass f. CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) = CL_SetTheory_pt L`
  >- metis_tac [] >>
  Induct >> simp [CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >> first_x_assum irule >>
  simp [CL_Semantics_interp_app, CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Model.Rules.teleFitPA_of_graded_ne_pt  Model_Rules_RedSoundKit.lean:798 *)
Theorem CL_Model_Rules_teleFitPA_of_graded_ne_pt:
  !L rho vs TT f. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH vs) TT ==> CL_Semantics_WellDenoted L rho TT ==>
    L.Mem (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho TT) ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f vs) ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f vs) <> CL_SetTheory_pt L ==> ?rest. CL_Model_TeleFitPA L rho TT vs rest
Proof
  ntac 2 gen_tac >> Induct >> simp [CL_Model_TeleFitPA_nil, CL_Term_Term_mkAppN_def]
  >- metis_tac [CL_Model_TeleFitPA_nil] >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  drule (REWRITE_RULE [GSYM ADD1] CL_Model_Rules_piChain_succ_inv) >>
  strip_tac >> gvs [] >> rpt strip_tac >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app f h)` by
    metis_tac [CL_Model_Rules_mkAppN_head] >>
  `CL_Semantics_interp L rho f <> CL_SetTheory_pt L` by
    (strip_tac >>
     `CL_Semantics_interp L rho (CL_Term_Term_mkAppN (CL_Term_Term_app f h) vs) = CL_SetTheory_pt L` by
       (irule CL_Model_Rules_interp_mkAppN_of_pt >> simp [CL_Semantics_interp_app, CL_SetTheory_app_pt]) >>
     fs []) >>
  qpat_x_assum `L.Mem _ _` mp_tac >> simp [CL_Semantics_interp_pi] >> disch_tac >>
  `L.Mem (CL_Semantics_interp L rho f)
    (CL_SetTheory_piSet L (CL_Semantics_interp L rho A)
      (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B))` by
    (irule CL_SetModel_mem_piSet_of_mem_piV >> simp []) >>
  `CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho h)` by
    metis_tac [CL_Semantics_WellDenoted_app_clause] >>
  `L.Mem (CL_Semantics_interp L rho h) (CL_Semantics_interp L rho A)` by
    metis_tac [CL_SetModel_AppliesTo_mem] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_inst B h 0)` by
    metis_tac [CL_Semantics_WellDenoted_pi_body, CL_Semantics_WellDenoted_app_arg, CL_Semantics_WellDenoted_inst0] >>
  `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f h))
      (CL_Semantics_interp L rho (CL_Term_Term_inst B h 0))` by
    (simp [CL_Semantics_interp_inst0, CL_Semantics_interp_app] >>
     irule (BETA_RULE (Q.SPECL [`L`, `CL_Semantics_interp L rho A`, `CL_Semantics_interp L rho f`,
       `CL_Semantics_interp L rho h`, `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B`]
       CL_SetModel_app_mem_piV)) >> simp [] >> qexists_tac `A` >> simp []) >>
  `CL_Model_Rules_PiChain (LENGTH vs) (CL_Term_Term_inst B h 0)` by
    metis_tac [CL_Model_Rules_PiChain_inst] >>
  first_x_assum (qspecl_then [`CL_Term_Term_inst B h 0`, `CL_Term_Term_app f h`] mp_tac) >>
  simp [] >> strip_tac >> qexists_tac `rest` >>
  irule CL_Model_TeleFitPA_cons >> simp []
QED

(* Lean: ConLeche.Model.Rules.teleFitPA_rest_graded  Model_Rules_RedSoundKit.lean:832 *)
Theorem CL_Model_Rules_teleFitPA_rest_graded:
  !L rho TT vs rest. CL_SetTheory L ==> CL_Model_TeleFitPA L rho TT vs rest ==> CL_Semantics_WellDenoted L rho TT ==>
    (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==> CL_Semantics_WellDenoted L rho rest
Proof
  rpt gen_tac >> strip_tac >>
  qsuff_tac `!TT vs rest. CL_Model_TeleFitPA L rho TT vs rest ==>
    CL_Semantics_WellDenoted L rho TT ==>
    (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==>
    CL_Semantics_WellDenoted L rho rest`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFitPA_ind >> simp [] >> rpt strip_tac >>
  qpat_x_assum `CL_Semantics_WellDenoted _ _ (CL_Term_Term_inst _ _ _) ==> _` irule >>
  simp [] >>
  metis_tac [CL_Semantics_WellDenoted_pi_body, CL_Semantics_WellDenoted_inst0]
QED
