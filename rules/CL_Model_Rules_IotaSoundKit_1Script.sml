Theory CL_Model_Rules_IotaSoundKit_1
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
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.DenoteSpine.exists_of_all  Model_Rules_IotaSoundKit.lean:55 *)
Theorem CL_Model_Rules_DenoteSpine_exists_of_all:
  !env phi acval d ass.
    (!x. MEM x ass ==> ?v. CL_Verify_denote acval env phi d x = SOME v) ==>
    ?vs. CL_Verify_DenoteSpine acval env phi d ass vs
Proof
  rpt gen_tac >> Induct_on `ass`
  >- metis_tac[CL_Verify_DenoteSpine_nil]
  >> simp[] >> metis_tac[CL_Verify_DenoteSpine_cons]
QED

(* Lean: ConLeche.Model.Rules.interp_mkAppN_congrK  Model_Rules_IotaSoundKit.lean:70 *)
Theorem CL_Model_Rules_interp_mkAppN_congrK:
  !L. CL_SetTheory L ==>
  !rho asa bsa fa fb.
    CL_Semantics_interp L rho fa = CL_Semantics_interp L rho fb ==>
    MAP (CL_Semantics_interp L rho) asa = MAP (CL_Semantics_interp L rho) bsa ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN fa asa) =
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN fb bsa)
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `asa` >>
  gen_tac >> Cases_on `bsa` >> simp[CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >> first_x_assum irule >> simp[CL_Semantics_interp_app]
QED

(* Lean: ConLeche.Model.Rules.frame_mkAppN  Model_Rules_IotaSoundKit.lean:92 *)
Theorem CL_Model_Rules_frame_mkAppN:
  !d f ass. CL_Model_Rules_Frame d f ==>
    (!x. MEM x ass ==> CL_Model_Rules_Frame d x) ==>
    CL_Model_Rules_Frame d (CL_Expr_mkAppN f ass)
Proof
  rw[CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def]
  >- metis_tac[CL_Expr_WScoped_mkAppN]
  >- metis_tac[CL_looseBVarsBounded_mkAppN]
  >> metis_tac[CL_fvarLeaves_mkAppN]
QED

(* Lean: ConLeche.Model.Rules.leavesSub_mkAppN  Model_Rules_IotaSoundKit.lean:103 *)
Theorem CL_Model_Rules_leavesSub_mkAppN:
  !f e ass. CL_Model_Rules_LeavesSub f e ==>
    (!x. MEM x ass ==> CL_Model_Rules_LeavesSub x e) ==>
    CL_Model_Rules_LeavesSub (CL_Expr_mkAppN f ass) e
Proof
  rw[CL_Model_Rules_LeavesSub_def] >> metis_tac[CL_fvarLeaves_mkAppN]
QED

(* Lean: ConLeche.Model.Rules.leavesSub_of_not_hasFvar  Model_Rules_IotaSoundKit.lean:113 *)
Theorem CL_Model_Rules_leavesSub_of_not_hasFvar:
  !f e. ~CL_Expr_hasFvar f ==> CL_Model_Rules_LeavesSub f e
Proof
  rw[CL_Model_Rules_LeavesSub_def] >>
  drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> strip_tac >> fs[]
QED

Theorem iotakit_const_wf:
  CL_Model_EnvModel L env m /\ CL_Env_findQ env n = SOME ci ==>
  CL_ConstWF env ci
Proof
  simp[CL_Model_EnvModel_def, CL_EnvWF_def] >> metis_tac[CL_Env_findQ_mem]
QED

Theorem iotakit_closed_read:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e /\
  CL_Verify_denote m env phi 0 e = SOME ea ==>
  !d. CL_Verify_denote m env phi d e = SOME ea
Proof
  strip_tac >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
    metis_tac[CL_Model_EnvModel_acval_closed] >>
  `!n psi. CL_Term_Term_Closed (m n psi)` by fs[CL_Model_EnvModel_def] >>
  `!k. CL_Term_Term_liftN 1 ea k = ea` by
    metis_tac[CL_Verify_denote_liftN_eq_self] >>
  metis_tac[CL_Verify_denote_depth_of_closed]
QED

(* Lean: ConLeche.Model.Rules.constTy_pkg  Model_Rules_IotaSoundKit.lean:122 *)
Theorem CL_Model_Rules_constTy_pkg:
  !L. CL_SetTheory L ==>
  !env phi m. CL_Model_EnvModel L env m ==>
    CL_Model_ConstType L env m phi ==>
    !n ci. CL_Env_findQ env n = SOME ci ==>
    !us. LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
    ?ta.
      (!d. CL_Verify_denote m env phi d
        (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams
          us (CL_ConstantInfo_toConstantVal ci).type) = SOME ta) /\
      (!rho. CL_Semantics_WellDenoted L rho ta) /\
      (!rho. L.Mem
        (CL_Semantics_interp L rho (m n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)))
        (CL_Semantics_interp L rho ta)) /\
      ~CL_Expr_hasFvar
        (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams
          us (CL_ConstantInfo_toConstantVal ci).type) /\
      CL_Expr_looseBVarsBounded 0
        (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams
          us (CL_ConstantInfo_toConstantVal ci).type)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_ConstWF env ci` by metis_tac[iotakit_const_wf] >>
  qpat_x_assum `CL_Model_ConstType _ _ _ _` (mp_tac o REWRITE_RULE [CL_Model_ConstType_def]) >>
  disch_then (qspecl_then [`0`,`n`,`ci`,`us`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `ta` strip_assume_tac) >>
  qexists_tac `ta` >>
  `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us (CL_ConstantInfo_toConstantVal ci).type) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us (CL_ConstantInfo_toConstantVal ci).type)` by
    fs[CL_ConstWF_def, CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  simp[] >> conj_tac
  >- metis_tac[iotakit_closed_read]
  >> fs[CL_Model_WellDenotedTy_def]
QED

(* Lean: ConLeche.Model.Rules.frame_of_not_hasFvar  Model_Rules_IotaSoundKit.lean:153 *)
Theorem CL_Model_Rules_frame_of_not_hasFvar:
  !L. CL_SetTheory L ==>
  !env phi m. CL_Model_EnvModel L env m ==>
  !d Deltaa e.
    ~CL_Expr_hasFvar e ==> CL_Expr_looseBVarsBounded 0 e ==>
    LENGTH Deltaa = d ==>
    CL_Model_Rules_Frame d e /\ CL_Model_CtxOkS L env m phi d Deltaa e
Proof
  rw[CL_Model_Rules_Frame_def, CL_Model_CtxOkS_def]
  >- metis_tac[CL_Expr_WScoped_of_not_hasFvar]
  >- metis_tac[CL_Expr_LeavesBounded_of_not_hasFvar]
  >> drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> strip_tac >> fs[]
QED

(* Lean: ConLeche.Model.Rules.denote_const_arityK  Model_Rules_IotaSoundKit.lean:164 *)
Theorem CL_Model_Rules_denote_const_arityK:
  !env phi acval d n us ci ea. CL_Env_findQ env n = SOME ci ==>
    CL_Verify_denote acval env phi d (CL_Expr_const n us) = SOME ea ==>
    LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
    ea = acval n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)
Proof
  rw[CL_Verify_denote_def] >> gvs[] >> IF_CASES_TAC >> gvs[]
QED

(* Lean: ConLeche.Model.Rules.getD_takeAK  Model_Rules_IotaSoundKit.lean:180 *)
Theorem CL_Model_Rules_getD_takeAK:
  !ass k i. i < k ==>
    CL_List_getD (TAKE k ass) i CL_Term_instInhabitedTerm =
    CL_List_getD ass i CL_Term_instInhabitedTerm
Proof
  simp[CL_List_getD_def, oEL_THM, LENGTH_TAKE_EQ, EL_TAKE] >>
  rw[] >> fs[] >> decide_tac
QED

(* Lean: ConLeche.Model.Rules.getD_dropAK  Model_Rules_IotaSoundKit.lean:186 *)
Theorem CL_Model_Rules_getD_dropAK:
  !ass k i. CL_List_getD (DROP k ass) i CL_Term_instInhabitedTerm =
    CL_List_getD ass (k + i) CL_Term_instInhabitedTerm
Proof
  simp[CL_List_getD_def, listTheory.oEL_DROP]
QED

(* Lean: ConLeche.Model.Rules.take_getD_splitAK  Model_Rules_IotaSoundKit.lean:192 *)
Theorem CL_Model_Rules_take_getD_splitAK:
  !ass k. LENGTH ass = k + 1 ==>
    ass = TAKE k ass ++ [CL_List_getD ass k CL_Term_instInhabitedTerm]
Proof
  rpt strip_tac >>
  `LENGTH (DROP k ass) = 1` by simp[LENGTH_DROP] >>
  Cases_on `DROP k ass` >> fs[] >> Cases_on `t` >> fs[] >>
  `CL_List_getD ass k CL_Term_instInhabitedTerm = h` by
    (qspec_then `ass` (qspecl_then [`k`,`0`] mp_tac) CL_Model_Rules_getD_dropAK >>
     simp[CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  metis_tac[TAKE_DROP]
QED

(* Lean: ConLeche.Model.Rules.recRhs_depthK  Model_Rules_IotaSoundKit.lean:218 *)
Theorem CL_Model_Rules_recRhs_depthK:
  !L. CL_SetTheory L ==>
  !env phi isK m. CL_Model_EnvModel L env m ==>
  !n (cv:CL_ConstantVal) mI rP rules.
    CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    !(rl:CL_RecRule). MEM rl rules ==>
    !us Ra. CL_Verify_denote m env phi 0
      (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME Ra ==>
    (!d. CL_Verify_denote m env phi d
      (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME Ra) /\
    ~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    metis_tac[iotakit_const_wf] >>
  `~CL_Expr_hasFvar rl.rhs /\ CL_Expr_looseBVarsBounded 0 rl.rhs` by
    (pop_assum (mp_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [CL_ConstWF_def]) >>
     disch_then (qspecl_then [`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
     simp[] >> disch_then (qspec_then `rl` mp_tac) >> simp[]) >>
  `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs)` by
    simp[CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  simp[] >> metis_tac[iotakit_closed_read]
QED

(* Lean: ConLeche.Model.Rules.piResidual_frameK  Model_Rules_IotaSoundKit.lean:247 *)
Theorem CL_Model_Rules_piResidual_frameK:
  !L. CL_SetTheory L ==>
  !env phi m. CL_Model_EnvModel L env m ==>
  !d Deltaa TT args rest.
    CL_piResidual TT args = SOME rest ==>
    CL_Model_Rules_Frame d TT ==>
    CL_Model_CtxOkS L env m phi d Deltaa TT ==>
    (!x. MEM x args ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x) ==>
    CL_Model_Rules_Frame d rest /\ CL_Model_CtxOkS L env m phi d Deltaa rest
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `!x. MEM x args ==> _` mp_tac >>
  qpat_x_assum `CL_Model_CtxOkS L env m phi d Deltaa TT` mp_tac >>
  qpat_x_assum `CL_Model_Rules_Frame d TT` mp_tac >>
  qpat_x_assum `CL_piResidual TT args = SOME rest` mp_tac >>
  map_every qid_spec_tac [`rest`,`TT`,`args`] >> Induct >>
  simp[CL_piResidual_def] >> rpt gen_tac >> Cases_on `TT` >>
  simp[CL_piResidual_def] >> rpt disch_tac >>
  qmatch_asmsub_rename_tac `CL_Expr_forallE dom body` >>
  qpat_x_assum `!TT r. CL_piResidual TT args = SOME r ==> _`
    (qspecl_then [`CL_Expr_instantiate1 body h 0`,`rest`] irule) >>
  `CL_Model_Rules_Frame d h /\ CL_Model_CtxOkS L env m phi d Deltaa h` by metis_tac[] >>
  simp[] >> qexistsl_tac [`body`,`h`] >> simp[] >>
  conj_tac
  >- (fs[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
         CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
         CL_Expr_fvarLeaves_def, MEM_APPEND] >>
      rpt conj_tac
      >- metis_tac[CL_Expr_WScoped_instantiate1_gen]
      >- (qspec_then `h` mp_tac CL_Expr_looseBVarsBounded_instantiate1_gen >>
          simp[] >> disch_then (qspecl_then [`body`,`0`] mp_tac) >> simp[])
      >> metis_tac[CL_Expr_fvarLeaves_instantiate1])
  >> fs[CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_Expr_fvarLeaves_instantiate1) >>
  metis_tac[]
QED
