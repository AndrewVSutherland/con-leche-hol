Theory CL_Model_Rules_Sound_1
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
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_Denote_TeleOpen_1 CL_Verify_InstLevels_1
  CL_Verify_InstList_1 CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2
  CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_PropRead_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_Semantics_DefEqList_1 CL_Semantics_LitParams_1 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2
  CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_IndFrame_1 CL_Verify_Denote_IndFrame_2
  CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1
  CL_Verify_LooseBVar_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvGuards_1 CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1
  CL_Verify_InferLemmas_2 CL_Verify_ProjGuard_1 CL_Verify_ProjGuard_2 CL_Verify_ProjGuard_3
  CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2 CL_Verify_PropReadInst_3 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_Semantics_Frame_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_DefEqStep_1 CL_Semantics_Kit_1
  CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1
  CL_Semantics_LitStep_1 CL_Semantics_Skeleton_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_OpenedCtx_1 CL_Model_OpenedCtx_2 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_GuardSound_1 CL_Model_Rules_GuardSound_2 CL_Model_Rules_IotaSoundKit_1
  CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_CertsSound_1 CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
  CL_Model_Rules_FormerSound_1 CL_Model_Rules_InferSoundKit_1 CL_Model_Rules_InferSoundKit_2
  CL_Model_Rules_InferSoundKit_3 CL_Model_Rules_InferSoundKit_4 CL_Model_Rules_RedSound_1
  CL_Model_Rules_RedSound_2 CL_Model_Rules_RedSound_3 CL_Model_Rules_EtaSoundKit_1 CL_Model_Rules_InferSound_1
  CL_Model_Rules_InferSound_2 CL_Model_Rules_InferSound_3 CL_Model_Rules_InferSound_4
  CL_Model_Rules_InferSound_5 CL_Model_Rules_InferSound_6 CL_Model_Rules_InferSound_7
  CL_Model_Rules_InferSound_8 CL_Model_Rules_InferSound_9 CL_Model_Rules_InferSound_10
  CL_Model_Rules_InferSound_11 CL_Model_Rules_InferSound_12 CL_Model_Rules_ProofFastSound_1
  CL_Model_Rules_ProofFastSound_2 CL_Model_Rules_ProofFastSound_3 CL_Model_Rules_UnitSound_1
  CL_Model_Rules_UnitSound_2 CL_Model_Rules_UnitSound_3 CL_Model_Rules_UnitSound_4 CL_Model_Rules_DefEqSound_1
  CL_Model_Rules_DefEqSound_2 CL_Model_Rules_DefEqSound_3 CL_Model_Rules_DefEqSound_4
  CL_Model_Rules_DefEqSound_5 CL_Model_Rules_IotaSound_1 CL_Model_Rules_IotaSound_2 CL_Model_Rules_IotaSound_3
  CL_Model_Rules_IotaSound_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.iotaNoCert_sem  Model_Rules_Sound.lean:50 *)
Theorem CL_Model_Rules_iotaNoCert_sem:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi isK (cvj:CL_ConstantVal) TT us0 us.
        CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
        CL_iotaNoCert (CL_Env_findQ env) isK TT (LENGTH us) ==>
        CL_Model_Rules_IotaCaseSem L env m phi isK cvj us F))
Proof
  rpt strip_tac >> Cases_on `isK` >> gvs[CL_iotaNoCert_def]
  >- metis_tac[CL_Model_Rules_IotaCase_k_sound] >>
  Cases_on `CL_ctorFamily (CL_Env_findQ env) TT` >> gvs[] >>
  PairCases_on `x` >> gvs[] >>
  `CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (x0,x1)` by
    metis_tac[CL_Model_ctorTypeFamily_eq] >>
  drule CL_Model_ctorFamily_find >> strip_tac >> gvs[] >>
  `CL_PropWhen_isNever (CL_formerZ x0)` by
    metis_tac[CL_Model_EnvModel_def, CL_EnvWF_def, CL_IndWF_def, CL_Env_findQ_mem] >>
  `CL_formerNeverZero x0 us` by
    fs[CL_formerNeverZero_def, CL_PropWhen_isNever_iff,
       CL_Level_substPW_def, CL_PropWhen_bindZ_def] >>
  metis_tac[CL_Model_Rules_IotaCase_never_sound]
QED

Theorem sound_env_wf[local]:
  CL_Model_EnvModel L env m ==> CL_EnvWF env
Proof
  simp[CL_Model_EnvModel_def]
QED

Theorem sound_nat_kinds[local]:
  CL_Model_EnvModel L env m ==> CL_NatKinds env
Proof
  rw[CL_Model_EnvModel_def] >> metis_tac[CL_Verify_BasisPinnedTT_natKinds]
QED

Theorem sound_eval_zero[local]:
  CL_Level_isEquiv u CL_Level_zero = SOME T ==> !phi. CL_Level_eval phi u = 0
Proof
  strip_tac >> drule CL_Level_isEquiv_sound >> simp[CL_Level_eval_def]
QED

Theorem sound_ctor_head[local]:
  CL_Model_EnvModel L env m ==>
  CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cv nP nF TT) ==>
  ?us. CL_Expr_getAppFn (CL_Expr_piResult cv.type) = CL_Expr_const TT us
Proof
  metis_tac[sound_env_wf, CL_EnvWF_ctorHead]
QED

val have_left_conjunct : tactic = fn g =>
  SUBGOAL_THEN (lhand (#2 g)) ASSUME_TAC g;

val intro_sound_rule = rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC);

fun solve_rule lemmas = intro_sound_rule >> metis_tac lemmas;

fun infer_case lemmas pt_tac =
  intro_sound_rule >> have_left_conjunct >- metis_tac lemmas >>
  asm_rewrite_tac [] >> rpt strip_tac >> fs[CL_Model_Rules_InferSem_def] >> pt_tac;

val non_forall_pt =
  irule CL_Model_Rules_propPt_of_not_forallE >> simp[] >>
  metis_tac[CL_Model_Rules_InferSem_def];

val open_proj_guard =
  PURE_REWRITE_TAC [CL_Model_Rules_ProjGuardSem_def, CL_Model_TowerGuardAt_def] >>
  rpt strip_tac;

(* All fourteen checker relations are mutually inductive.  The inference
   motive also carries the proof-irrelevance claim used by other rules. *)
Theorem sound_mutual[local]:
  !L env m phi. CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_RulesInputs L env m phi ==>
  (
    (!d e e'. CL_Rules_Red env d e e' ==>
      CL_Model_Rules_RedSem L env m phi d e e') /\
    (!d a b. CL_Rules_DefEq env d a b ==>
      CL_Model_Rules_DefEqSem L env m phi d a b) /\
    (!d a b TT. CL_Rules_DefEqExpand env d a b TT ==>
      CL_Model_Rules_DefEqExpandSem L env m phi d a b TT) /\
    (!d TT. CL_Rules_UnitLike env d TT ==>
      CL_Model_Rules_UnitLikeSem L env m phi d TT) /\
    (!d tele n. CL_Rules_UnitFields env d tele n ==>
      CL_Model_Rules_UnitFieldsSem L env m phi d tele n) /\
    (!d a b. CL_Rules_DefEqLams env d a b ==>
      CL_Model_Rules_DefEqLamsSem L env m phi d a b) /\
    (!g d e t. CL_Rules_Infer env g d e t ==>
      (CL_Model_Rules_InferSem L env m phi g d e t /\
      (g = CL_Rules_Grade_io ==>
       !w. CL_Rules_Red env d t (CL_Expr_sort w) ==>
           CL_Model_Rules_RedSem L env m phi d t (CL_Expr_sort w) ==>
           CL_Level_eval phi w = 0 ==> CL_Model_Rules_PropPt L env m phi d e))) /\
    (!d n e s. CL_Rules_FormerSort env d n e s ==>
      CL_Model_Rules_FormerSortSem L env m phi d n e s) /\
    (!isK TT us c3. CL_Rules_IotaCase env isK TT us c3 ==>
      (! (cvj:CL_ConstantVal) us0.
      CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
      CL_Model_Rules_IotaCaseSem L env m phi isK cvj us c3)) /\
    (!isK TT us c3. CL_Rules_IotaCaseS env isK TT us c3 ==>
      (! (cvj:CL_ConstantVal) us0.
      CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
      CL_Model_Rules_IotaCaseSem L env m phi isK cvj us c3)) /\
    (!guardSort rows. CL_Rules_GuardRows env guardSort rows ==>
      CL_Model_Rules_GuardRowsSem L env m phi guardSort rows) /\
    (!entry us. CL_Rules_ProjGuard env entry us ==>
      CL_Model_Rules_ProjGuardSem L env m phi entry us) /\
    (!d TT args. CL_Rules_CertsF env d TT args ==>
      CL_Model_Rules_CertsFSem L env m phi d TT args) /\
    (!d ass bs. CL_Rules_DefEqList env d ass bs ==>
      CL_Model_Rules_DefEqListSem L env m phi d ass bs))
Proof
  rpt gen_tac >> rpt disch_tac >>
  ho_match_mp_tac CL_Rules_Red_strongind >> rpt conj_tac >|
  [
    solve_rule [CL_Model_Rules_Red_refl_sound],
    solve_rule [CL_Model_Rules_Red_trans_sound],
    solve_rule [CL_Model_Rules_Red_appFn_sound],
    solve_rule [CL_Model_Rules_Red_projArg_sound],
    solve_rule [CL_Model_Rules_Red_beta_sound],
    solve_rule [CL_Model_Rules_Red_zeta_sound],
    solve_rule [CL_Model_Rules_Red_delta_sound],
    solve_rule [CL_Model_Rules_Red_natLit_sound,
                sound_env_wf,
                sound_nat_kinds,
                CL_natLitSupported_of_stored],
    solve_rule [CL_Model_Rules_Red_strLit_sound,
                sound_env_wf,
                sound_nat_kinds,
                CL_strLitSupported_of_stored],
    solve_rule [CL_Model_Rules_Red_natSucc_sound,
                sound_env_wf,
                sound_nat_kinds,
                CL_natLitSupported_of_stored],
    solve_rule [CL_Model_Rules_Red_natOp_sound],
    solve_rule [CL_Model_Rules_Red_proj_sound,
                CL_Model_Rules_teleArity_sound],
    solve_rule [CL_Model_Rules_Red_iota_sound,
                sound_ctor_head,
                CL_Model_Rules_teleArity_sound],
    (* Red.rescueK *)
    (intro_sound_rule >>
      rename1 `CL_Rules_Red env d ttp (CL_Expr_sort v)` >>
      rename1 `CL_Rules_Infer env CL_Rules_Grade_io d tp ttp` >>
      drule sound_eval_zero >> disch_then (qspec_then `phi` assume_tac) >>
      `CL_Model_Rules_PropPt L env m phi d tp` by metis_tac[] >>
      qspec_then `L` mp_tac CL_Model_Rules_Red_rescueK_sound >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`env`, `m`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then `phi` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then
        [`d`, `e`, `e'`, `a`, `e''`, `tp`, `recName`, `cv`, `mI`, `rP`,
         `isK`, `rl`, `cvj`, `cnP`, `cnF`, `TT`, `ust`, `cvT`, `caps`] mp_tac) >>
      fs[CL_Model_Rules_InferSem_def]),
    solve_rule [CL_Model_Rules_Red_rescueEta_sound,
                CL_Model_Rules_InferSem_def],
    (* Red.rescueAnd *)
    (intro_sound_rule >> fs[CL_Model_Rules_InferSem_def] >>
     drule sound_eval_zero >>
     disch_then (qspec_then `phi` assume_tac) >>
     metis_tac[CL_Model_Rules_Red_rescueAnd_sound]),
    solve_rule [CL_Model_Rules_DefEq_refl_sound],
    solve_rule [CL_Model_Rules_DefEq_symm_sound],
    solve_rule [CL_Model_Rules_DefEq_redL_sound],
    solve_rule [CL_Model_Rules_DefEq_sort_sound],
    solve_rule [CL_Model_Rules_DefEq_fvar_sound],
    solve_rule [CL_Model_Rules_DefEq_const_sound],
    solve_rule [CL_Model_Rules_DefEq_natZero_sound],
    solve_rule [CL_Model_Rules_DefEq_natSucc_sound],
    solve_rule [CL_Model_Rules_DefEq_forallE_sound],
    solve_rule [CL_Model_Rules_DefEq_lams_sound],
    solve_rule [CL_Model_Rules_DefEq_app_sound],
    solve_rule [CL_Model_Rules_DefEq_proj_sound],
    solve_rule [CL_Model_Rules_DefEq_eta_sound,
                CL_Model_Rules_InferSem_def],
    solve_rule [CL_Model_Rules_DefEq_proofFast_sound],
    solve_rule [CL_Model_Rules_DefEq_proofIrrel_sound,
                sound_eval_zero,
                CL_Model_Rules_InferSem_def],
    solve_rule [CL_Model_Rules_DefEq_structEta_sound,
                CL_Model_Rules_InferSem_def],
    (* DefEq.unitLike *)
    (intro_sound_rule >> fs[CL_Model_Rules_InferSem_def] >>
     metis_tac[CL_Model_Rules_DefEq_unitLike_sound]),
    solve_rule [CL_Model_Rules_DefEq_etaExpand_sound,
                CL_Model_Rules_InferSem_def],
    solve_rule [CL_Model_Rules_DefEqExpand_done_sound],
    solve_rule [CL_Model_Rules_DefEqExpand_step_sound],
    solve_rule [CL_Model_Rules_UnitLike_pi_sound],
    solve_rule [CL_Model_Rules_UnitLike_struct_sound],
    solve_rule [CL_Model_Rules_UnitFields_nil_sound],
    solve_rule [CL_Model_Rules_UnitFields_prop_sound,
                sound_eval_zero,
                CL_Model_Rules_InferSem_def],
    solve_rule [CL_Model_Rules_UnitFields_unit_sound],
    solve_rule [CL_Model_Rules_DefEqLams_refl_sound],
    solve_rule [CL_Model_Rules_DefEqLams_inner_sound,
                CL_Model_Rules_InferSem_def],
    solve_rule [CL_Model_Rules_DefEqLams_outer_sound],
    infer_case [CL_Model_Rules_Infer_sort_sound] non_forall_pt,
    infer_case [CL_Model_Rules_Infer_fvar_sound] non_forall_pt,
    infer_case [CL_Model_Rules_Infer_const_sound] non_forall_pt,
    infer_case [CL_Model_Rules_Infer_natLit_sound, sound_env_wf, sound_nat_kinds, CL_natLitSupported_of_stored]
      non_forall_pt,
    infer_case [CL_Model_Rules_Infer_strLit_sound, sound_env_wf, sound_nat_kinds, CL_strLitSupported_of_stored]
      non_forall_pt,
    infer_case [CL_Model_Rules_Infer_forallE_sound]
      (metis_tac[CL_Model_Rules_propPt_forallE,
                 CL_Model_Rules_eval_zero_of_red_imax, CL_Model_Rules_InferSem_def]),
    infer_case [CL_Model_Rules_Infer_lam_sound, CL_Model_Rules_InferSem_def]
      non_forall_pt,
    infer_case [CL_Model_Rules_Infer_letE_sound, CL_Model_Rules_InferSem_def]
      non_forall_pt,
    infer_case [CL_Model_Rules_Infer_app_sound, CL_Model_Rules_InferSem_def]
      non_forall_pt,
    infer_case [CL_Model_Rules_Infer_proj_sound] non_forall_pt,
    solve_rule [CL_Model_Rules_FormerSort_sort_sound],
    solve_rule [CL_Model_Rules_FormerSort_pi_sound],
    solve_rule [CL_Model_Rules_IotaCase_three_sound],
    solve_rule [CL_Model_Rules_IotaCase_k_sound],
    solve_rule [CL_Model_Rules_IotaCase_never_sound,
                CL_Model_ctorTypeFamily_eq],
    solve_rule [CL_Model_Rules_IotaCase_walk_sound,
                CL_Model_ctorTypeFamily_eq],
    solve_rule [CL_Model_Rules_iotaNoCert_sem],
    solve_rule [] (* IotaCaseS.use *),
    solve_rule [CL_Model_Rules_GuardRows_nil_sound],
    solve_rule [CL_Model_Rules_GuardRows_row_sound,
                CL_Model_Rules_InferSem_def],
    (* ProjGuard.notProp *)
    (intro_sound_rule >> open_proj_guard >>
     metis_tac[]),
    (* ProjGuard.prop *)
    (intro_sound_rule >> open_proj_guard >>
     disj2_tac >>
     disj1_tac >>
     metis_tac[CL_Model_Rules_rowsAt_of_rows, CONJUNCT1 CL_Level_eval_def]),
    (* ProjGuard.never *)
    (intro_sound_rule >> open_proj_guard >>
     disj2_tac >>
     disj2_tac >>
     qexistsl_tac [`cvT`, `caps`, `CL_Level_eval phi s`] >>
     rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >>
     metis_tac[CL_Model_Rules_formerSort_tower, CL_Model_Rules_eval_ne_zero_of_isNever]),
    (* ProjGuard.mayVanish *)
    (intro_sound_rule >> open_proj_guard >>
     disj2_tac >>
     disj2_tac >>
     qexistsl_tac [`cvT`, `caps`, `CL_Level_eval phi guardSort`] >>
     rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >- metis_tac[CL_Model_Rules_formerSort_tower] >>
     Cases_on `CL_Level_eval phi guardSort = 0` >>
     simp[] >>
     metis_tac[CL_Model_Rules_rowsAt_of_rows]),
    solve_rule [CL_Model_Rules_CertsF_nil_sound],
    solve_rule [CL_Model_Rules_CertsF_cert_sound,
                CL_Model_Rules_InferSem_def],
    solve_rule [CL_Model_Rules_DefEqList_nil_sound],
    solve_rule [CL_Model_Rules_DefEqList_cons_sound]
  ]
QED

(* Lean: ConLeche.Model.Rules.red_sound  Model_Rules_Sound.lean:77 *)
Theorem CL_Model_Rules_red_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d e e'. CL_Rules_Red env d e e' ==> CL_Model_Rules_RedSem L env m phi d e e')))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.defeq_sound  Model_Rules_Sound.lean:121 *)
Theorem CL_Model_Rules_defeq_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d a b. CL_Rules_DefEq env d a b ==> CL_Model_Rules_DefEqSem L env m phi d a b)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.defEqExpand_sound  Model_Rules_Sound.lean:158 *)
Theorem CL_Model_Rules_defEqExpand_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d a b TT.
           CL_Rules_DefEqExpand env d a b TT ==> CL_Model_Rules_DefEqExpandSem L env m phi d a b TT)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.unitLike_sound  Model_Rules_Sound.lean:163 *)
Theorem CL_Model_Rules_unitLike_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d TT. CL_Rules_UnitLike env d TT ==> CL_Model_Rules_UnitLikeSem L env m phi d TT)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.unitFields_sound  Model_Rules_Sound.lean:169 *)
Theorem CL_Model_Rules_unitFields_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d tele n. CL_Rules_UnitFields env d tele n ==> CL_Model_Rules_UnitFieldsSem L env m phi d tele n)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.defEqLams_sound  Model_Rules_Sound.lean:179 *)
Theorem CL_Model_Rules_defEqLams_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d a b. CL_Rules_DefEqLams env d a b ==> CL_Model_Rules_DefEqLamsSem L env m phi d a b)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.infer_sound  Model_Rules_Sound.lean:188 *)
Theorem CL_Model_Rules_infer_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!g d e t. CL_Rules_Infer env g d e t ==> CL_Model_Rules_InferSem L env m phi g d e t)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.prop_pt_io  Model_Rules_Sound.lean:210 *)
Theorem CL_Model_Rules_prop_pt_io:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!g d TT tt.
           CL_Rules_Infer env g d TT tt ==>
           g = CL_Rules_Grade_io ==>
           CL_Model_Rules_InferSem L env m phi g d TT tt ==>
           (!w.
              CL_Rules_Red env d tt (CL_Expr_sort w) ==>
              CL_Model_Rules_RedSem L env m phi d tt (CL_Expr_sort w) ==>
              CL_Level_eval phi w = 0 ==>
              CL_Model_Rules_PropPt L env m phi d TT))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.formerSort_sound  Model_Rules_Sound.lean:242 *)
Theorem CL_Model_Rules_formerSort_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d n e s. CL_Rules_FormerSort env d n e s ==> CL_Model_Rules_FormerSortSem L env m phi d n e s)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.iotaCase_sound  Model_Rules_Sound.lean:247 *)
Theorem CL_Model_Rules_iotaCase_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!(cvj:CL_ConstantVal) TT us0.
           CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
           (!isK us c3.
              CL_Rules_IotaCase env isK TT us c3 ==> CL_Model_Rules_IotaCaseSem L env m phi isK cvj us c3))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.iotaCaseS_sound  Model_Rules_Sound.lean:260 *)
Theorem CL_Model_Rules_iotaCaseS_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!(cvj:CL_ConstantVal) TT us0.
           CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us0 ==>
           (!isK us c3.
              CL_Rules_IotaCaseS env isK TT us c3 ==> CL_Model_Rules_IotaCaseSem L env m phi isK cvj us c3))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.projGuard_sound  Model_Rules_Sound.lean:267 *)
Theorem CL_Model_Rules_projGuard_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!(entry:CL_ProjEntry) us.
           CL_Rules_ProjGuard env entry us ==> CL_Model_Rules_ProjGuardSem L env m phi entry us)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.guardRows_sound  Model_Rules_Sound.lean:281 *)
Theorem CL_Model_Rules_guardRows_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!guardSort rows.
           CL_Rules_GuardRows env guardSort rows ==> CL_Model_Rules_GuardRowsSem L env m phi guardSort rows)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all sound_mutual >> metis_tac[]
QED
