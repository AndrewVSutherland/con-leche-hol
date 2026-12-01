Theory CL_Model_Rules_InferSoundKit_3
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
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvGuards_1
  CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1
  CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_InferSoundKit_1 CL_Model_Rules_InferSoundKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem strLit_head:
  CL_Model_ConstType L env m phi /\
  CL_Env_findQ env n = SOME ci /\
  LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
  CL_Verify_denote m env phi 0
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
       (CL_ConstantInfo_toConstantVal ci).type) = SOME ta ==>
  CL_Semantics_WellDenoted L rho ta /\
  L.Mem (CL_Semantics_interp L rho
           (m n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)))
        (CL_Semantics_interp L rho ta)
Proof
  simp [CL_Model_ConstType_def, CL_Model_WellDenotedTy_def] >> strip_tac >>
  first_x_assum (qspecl_then [`0`, `n`, `ci`, `us`] mp_tac) >> simp [] >>
  metis_tac []
QED

Theorem strLit_apply:
  CL_SetTheory L /\
  CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) /\
  CL_Semantics_WellDenoted L rho f /\
  CL_Semantics_WellDenoted L rho a /\
  L.Mem (CL_Semantics_interp L rho f)
        (CL_Semantics_interp L rho (CL_Term_Term_pi A B)) /\
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) /\
  L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f a))
        (CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho a) rho) B)
Proof
  strip_tac >>
  `CL_Model_TeleFit L rho (CL_Term_Term_pi A B) [CL_Semantics_interp L rho a]
      (CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho a) rho) B)`
    by (irule CL_Model_TeleFit_cons >> simp [CL_Model_TeleFit_nil]) >>
  mp_tac (Q.INST [`L` |-> `L`, `sigma` |-> `rho`, `Ta` |-> `CL_Term_Term_pi A B`,
       `rho` |-> `rho`, `f` |-> `f`, `vs` |-> `[a]`,
       `rest` |-> `CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho a) rho) B`] CL_Model_Rules_wellDenoted_mkAppN_of_fit) >>
  simp [CL_Term_Term_mkAppN_def]
QED

(* Lean: ConLeche.Model.Rules.strLitFacts  Model_Rules_InferSoundKit.lean:203 *)
Theorem CL_Model_Rules_strLitFacts:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_ConstType L env m phi ==>
  CL_Model_NatHeads L env m phi ==>
  CL_strLitSupported env ==>
  !d s ea. CL_Verify_denote m env phi d (CL_Expr_lit (CL_Literal_strVal s)) = SOME ea ==>
  !rho. CL_Semantics_WellDenoted L rho ea /\
  L.Mem (CL_Semantics_interp L rho ea)
    (CL_Semantics_interp L rho (m CL_stringName (CL_Level_substFn phi [] []))) /\
  CL_SetTheory_IsTy L (CL_Semantics_interp L rho (m CL_stringName (CL_Level_substFn phi [] [])))
Proof
  rpt (disch_tac ORELSE gen_tac) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ _ = SOME ea` mp_tac >>
  simp [CL_Verify_denote_strLit] >> strip_tac >> gvs [] >>
  drule_then strip_assume_tac CL_strLitSupported_inv >>
  drule_then strip_assume_tac CL_natLitSupported_inv >>
  `!n psi sigma. CL_Semantics_interp L sigma (m n psi) =
                 CL_Semantics_interp L rho (m n psi)` by
    metis_tac [CL_Model_EnvModel_def, CL_Term_Term_Closed_def, CL_Semantics_interp_closed] >>
  `!n psi sigma. CL_Semantics_WellDenoted L sigma (m n psi)` by
    fs [CL_Model_EnvModel_def] >>
  `CL_Verify_levelParamsAt env CL_listNilName = [pN] /\
   CL_Verify_levelParamsAt env CL_listConsName = [pC]` by fs [CL_Verify_levelParamsAt_def] >>
  fs [] >>
  qabbrev_tac `KL = m CL_listName (CL_Level_substFn phi [pL] [CL_Level_zero])` >>
  qabbrev_tac `KH = m CL_charName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `KS = m CL_stringName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `KO = m CL_stringOfListName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `KF = m CL_charOfNatName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `KNat = m CL_natName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `Kz = m CL_natZeroName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `Ks = m CL_natSuccName (CL_Level_substFn phi [] [])` >>
  qabbrev_tac `KN = m CL_listNilName (CL_Level_substFn phi [pN] [CL_Level_zero])` >>
  qabbrev_tac `KC = m CL_listConsName (CL_Level_substFn phi [pC] [CL_Level_zero])` >>
  `!D. CL_Verify_denote m env phi D (CL_Expr_const CL_listName [CL_Level_zero]) = SOME KL` by
    (gen_tac >> qunabbrev_tac `KL` >>
     mp_tac (Q.SPECL [`env`, `phi`, `m`, `D`, `CL_listName`, `[CL_Level_zero]`, `ciL`]
              CL_Verify_denote_const) >> simp []) >>
  `!D. CL_Verify_denote m env phi D (CL_Expr_const CL_charName []) = SOME KH` by
    (gen_tac >> qunabbrev_tac `KH` >>
     mp_tac (Q.SPECL [`env`, `phi`, `m`, `D`, `CL_charName`, `[]`, `ciH`]
              CL_Verify_denote_const) >> simp []) >>
  `!D. CL_Verify_denote m env phi D (CL_Expr_const CL_stringName []) = SOME KS` by
    (gen_tac >> qunabbrev_tac `KS` >>
     mp_tac (Q.SPECL [`env`, `phi`, `m`, `D`, `CL_stringName`, `[]`, `ciS`]
              CL_Verify_denote_const) >> simp []) >>
  `!D. CL_Verify_denote m env phi D (CL_Expr_const CL_natName []) = SOME KNat` by
    (gen_tac >> qunabbrev_tac `KNat` >>
     mp_tac (Q.SPECL [`env`, `phi`, `m`, `D`, `CL_natName`, `[]`, `CL_ConstantInfo_indInfo cv caps`]
              CL_Verify_denote_const) >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  `L.Mem (CL_Semantics_interp L rho KH) (CL_SetTheory_univ L 1)` by
    (mp_tac (Q.INST [`n` |-> `CL_charName`, `ci` |-> `ciH`, `us` |-> `[]`,
                     `ta` |-> `CL_Term_Term_sort 1`] strLit_head) >>
     qunabbrev_tac `KH` >>
     simp [CL_Expr_instantiateLevelParams_def, CL_Level_subst_def,
           CL_Verify_denote_sort, CL_Level_eval_def, CL_Semantics_interp_def]) >>
  `L.Mem (CL_Semantics_interp L rho KS) (CL_SetTheory_univ L 1)` by
    (mp_tac (Q.INST [`n` |-> `CL_stringName`, `ci` |-> `ciS`, `us` |-> `[]`,
                     `ta` |-> `CL_Term_Term_sort 1`] strLit_head) >>
     qunabbrev_tac `KS` >>
     simp [CL_Expr_instantiateLevelParams_def, CL_Level_subst_def,
           CL_Verify_denote_sort, CL_Level_eval_def, CL_Semantics_interp_def]) >>
  qabbrev_tac `TN = CL_Term_Term_pi (CL_Term_Term_sort 1)
                              (CL_Term_Term_app KL (CL_Term_Term_bvar 0))` >>
  qabbrev_tac `TCons = CL_Term_Term_pi (CL_Term_Term_sort 1)
                    (CL_Term_Term_pi (CL_Term_Term_bvar 0)
                      (CL_Term_Term_pi (CL_Term_Term_app KL (CL_Term_Term_bvar 1))
                                       (CL_Term_Term_app KL (CL_Term_Term_bvar 2))))` >>
  qabbrev_tac `TF = CL_Term_Term_pi KNat KH` >>
  qabbrev_tac `TO = CL_Term_Term_pi (CL_Term_Term_app KL KH) KS` >>
  (`CL_Semantics_WellDenoted L rho TN /\
    L.Mem (CL_Semantics_interp L rho KN) (CL_Semantics_interp L rho TN)` by
    (mp_tac (Q.INST [`n` |-> `CL_listNilName`, `ci` |-> `ciN`, `us` |-> `[CL_Level_zero]`,
                     `ta` |-> `TN`] strLit_head) >>
     qunabbrev_tac `KN` >> qunabbrev_tac `TN` >>
     simp [CL_Expr_instantiateLevelParams_def, CL_Level_subst_def, CL_Level_subst_go_def,
           CL_Verify_denote_forallE, CL_Verify_denote_sort,
           CL_Level_eval_def, CL_Expr_instantiate1_def, CL_Verify_denote_app,
           CL_Verify_denote_fvar])) >>
  (`CL_Semantics_WellDenoted L rho TCons /\
    L.Mem (CL_Semantics_interp L rho KC) (CL_Semantics_interp L rho TCons)` by
    (mp_tac (Q.INST [`n` |-> `CL_listConsName`, `ci` |-> `ciC`, `us` |-> `[CL_Level_zero]`,
                     `ta` |-> `TCons`] strLit_head) >>
     qunabbrev_tac `KC` >> qunabbrev_tac `TCons` >>
     simp [CL_Expr_instantiateLevelParams_def, CL_Level_subst_def, CL_Level_subst_go_def,
           CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Level_eval_def,
           CL_Expr_instantiate1_def, CL_Verify_denote_app, CL_Verify_denote_fvar])) >>
  (`CL_Semantics_WellDenoted L rho TF /\
    L.Mem (CL_Semantics_interp L rho KF) (CL_Semantics_interp L rho TF)` by
    (mp_tac (Q.INST [`n` |-> `CL_charOfNatName`, `ci` |-> `ciF`, `us` |-> `[]`,
                     `ta` |-> `TF`] strLit_head) >>
     qunabbrev_tac `KF` >> qunabbrev_tac `TF` >>
     simp [CL_Expr_instantiateLevelParams_def, CL_Verify_denote_forallE,
           CL_Expr_instantiate1_def])) >>
  (`CL_Semantics_WellDenoted L rho TO /\
    L.Mem (CL_Semantics_interp L rho KO) (CL_Semantics_interp L rho TO)` by
    (mp_tac (Q.INST [`n` |-> `CL_stringOfListName`, `ci` |-> `ciO`, `us` |-> `[]`,
                     `ta` |-> `TO`] strLit_head) >>
     qunabbrev_tac `KO` >> qunabbrev_tac `TO` >>
     simp [CL_Expr_instantiateLevelParams_def, CL_Level_subst_def,
           CL_Verify_denote_forallE, CL_Expr_instantiate1_def, CL_Verify_denote_app])) >>
  fs [CL_Model_NatHeads_def] >>
  qabbrev_tac `cs = CL_Verify_charListT (CL_Term_Term_app KN KH)
                    (CL_Term_Term_app KC KH) KF Kz Ks s` >>
  (`CL_Semantics_WellDenoted L rho cs /\
    L.Mem (CL_Semantics_interp L rho cs)
          (CL_Semantics_interp L rho (CL_Term_Term_app KL KH))` by
    (mp_tac (Q.INST [`KL` |-> `KL`, `KH` |-> `KH`, `KN` |-> `KN`, `KC` |-> `KC`,
                     `KF` |-> `KF`, `Kz` |-> `Kz`, `Ks` |-> `Ks`, `KNat` |-> `KNat`]
                  CL_Model_Rules_charList_facts) >>
     MAP_EVERY qunabbrev_tac [`cs`, `TN`, `TCons`, `TF`, `KL`, `KH`, `KN`, `KC`, `KF`, `Kz`, `Ks`, `KNat`] >>
     simp [] >> disch_then (qspec_then `s` strip_assume_tac) >> simp [])) >>
  (`CL_Semantics_WellDenoted L rho (CL_Term_Term_app KO cs) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app KO cs))
          (CL_Semantics_interp L rho KS)` by
    (mp_tac (Q.INST [`A` |-> `CL_Term_Term_app KL KH`, `B` |-> `KS`,
                     `f` |-> `KO`, `a` |-> `cs`] strLit_apply) >>
     MAP_EVERY qunabbrev_tac [`TO`, `KO`, `KS`] >> simp [])) >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
