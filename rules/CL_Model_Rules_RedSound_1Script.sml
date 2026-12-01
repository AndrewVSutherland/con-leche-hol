Theory CL_Model_Rules_RedSound_1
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
  CL_Model_Rules_RedSoundKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Red.refl_soundU  Model_Rules_RedSound.lean:48 *)
Theorem CL_Model_Rules_Red_refl_soundU:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d e.
    CL_Model_Rules_RedSemU L env m phi d e e
Proof
  simp [CL_Model_Rules_RedSemU_def, CL_Model_Rules_LeavesSub_def] >>
  rpt strip_tac >> qexists_tac `ea` >> simp []
QED

(* Lean: ConLeche.Model.Rules.Red.refl_sound  Model_Rules_RedSound.lean:52 *)
Theorem CL_Model_Rules_Red_refl_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d e.
    CL_Model_Rules_RedSem L env m phi d e e
Proof
  metis_tac [CL_Model_Rules_RedSemU_cond, CL_Model_Rules_Red_refl_soundU]
QED

(* Lean: ConLeche.Model.Rules.Red.trans_sound  Model_Rules_RedSound.lean:55 *)
Theorem CL_Model_Rules_Red_trans_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d e1 e2 e3.
    CL_Model_Rules_RedSem L env m phi d e1 e2 ==>
    CL_Model_Rules_RedSem L env m phi d e2 e3 ==>
    CL_Model_Rules_RedSem L env m phi d e1 e3
Proof
  simp [CL_Model_Rules_RedSem_def] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_Model_Rules_Frame d e2 /\ CL_Model_Rules_LeavesSub e2 e1 /\
   ?ea2. CL_Verify_denote m env phi d e2 = SOME ea2 /\
     (!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d e1 rho ==>
       CL_Semantics_WellDenoted L rho ea ==> CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
       CL_Semantics_WellDenoted L rho ea2 /\ CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea2)`
    by metis_tac [] >>
  `CL_Model_CtxOkS L env m phi d Deltaa e2`
    by metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_Rules_Frame d e3 /\ CL_Model_Rules_LeavesSub e3 e2 /\
   ?ea3. CL_Verify_denote m env phi d e3 = SOME ea3 /\
     (!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d e2 rho ==>
       CL_Semantics_WellDenoted L rho ea2 ==> CL_Semantics_interp L rho ea2 <> CL_SetTheory_pt L ==>
       CL_Semantics_WellDenoted L rho ea3 /\ CL_Semantics_interp L rho ea2 = CL_Semantics_interp L rho ea3)`
    by metis_tac [] >>
  `CL_Model_Rules_LeavesSub e3 e1` by (fs [CL_Model_Rules_LeavesSub_def] >> metis_tac []) >>
  simp [] >> rpt strip_tac >>
  `CL_Model_LeavesGr L env m phi d e2 rho`
    by metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.Rules.appFn_syntax  Model_Rules_RedSound.lean:67 *)
Theorem CL_Model_Rules_appFn_syntax:
  !d f f' a.
    CL_Expr_WScoped d (CL_Expr_app f a) ==>
    CL_Expr_looseBVarsBounded 0 (CL_Expr_app f a) ==>
    CL_Expr_LeavesBounded (CL_Expr_app f a) ==>
    CL_Model_Rules_Frame d f' ==>
    CL_Model_Rules_LeavesSub f' f ==>
    CL_Model_Rules_Frame d (CL_Expr_app f' a) /\ CL_Model_Rules_LeavesSub (CL_Expr_app f' a) (CL_Expr_app f a)
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_fvarLeaves_def,
        CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.Rules.wellDenoted_app_fn_congr  Model_Rules_RedSound.lean:88 *)
Theorem CL_Model_Rules_wellDenoted_app_fn_congr:
  !L. CL_SetTheory L ==>
  !rho fa fa' aa.
    CL_Semantics_interp L rho fa = CL_Semantics_interp L rho fa' ==>
    CL_Semantics_WellDenoted L rho fa' ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa aa) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa' aa)
Proof
  rw [CL_Semantics_WellDenoted_app] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Red.appFn_sound  Model_Rules_RedSound.lean:97 *)
Theorem CL_Model_Rules_Red_appFn_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d f f' a.
    CL_Model_Rules_RedSem L env m phi d f f' ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_app f a) (CL_Expr_app f' a)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [CL_Model_Rules_RedSem_def] >>
  disch_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  drule_then strip_assume_tac CL_Verify_denote_app_inv >> gvs [] >>
  `CL_Model_Rules_Frame d f` by
    (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >> metis_tac []) >>
  `CL_Model_CtxOkS L env m phi d Deltaa f` by metis_tac [CL_Model_CtxOkS_app_fn] >>
  `CL_Model_Rules_Frame d f' /\ CL_Model_Rules_LeavesSub f' f /\
   ?ff. CL_Verify_denote m env phi d f' = SOME ff /\
      (!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d f rho ==>
        CL_Semantics_WellDenoted L rho fa ==> CL_Semantics_interp L rho fa <> CL_SetTheory_pt L ==>
        CL_Semantics_WellDenoted L rho ff /\ CL_Semantics_interp L rho fa = CL_Semantics_interp L rho ff)`
      by metis_tac [] >>
  `CL_Model_Rules_Frame d (CL_Expr_app f' a) /\ CL_Model_Rules_LeavesSub (CL_Expr_app f' a) (CL_Expr_app f a)`
    by metis_tac [CL_Model_Rules_appFn_syntax, CL_Model_Rules_Frame_def] >>
  simp [] >> qexists_tac `CL_Term_Term_app ff aa` >>
  simp [CL_Verify_denote_app] >> rpt strip_tac >>
  `CL_Semantics_interp L rho fa <> CL_SetTheory_pt L` by
    metis_tac [CL_Semantics_interp_app, CL_SetTheory_app_pt] >>
  `CL_Model_LeavesGr L env m phi d f rho` by metis_tac [CL_Model_LeavesGr_app_fn] >>
  `CL_Semantics_WellDenoted L rho fa` by metis_tac [CL_Semantics_WellDenoted_app_fn] >>
  `CL_Semantics_WellDenoted L rho ff /\ CL_Semantics_interp L rho fa = CL_Semantics_interp L rho ff`
    by metis_tac [] >>
  simp [CL_Semantics_interp_app] >> metis_tac [CL_Model_Rules_wellDenoted_app_fn_congr]
QED

(* Lean: ConLeche.Model.Rules.Red.projArg_sound  Model_Rules_RedSound.lean:121 *)
Theorem CL_Model_Rules_Red_projArg_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d sn i e e'.
    CL_Model_Rules_RedSem L env m phi d e e' ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_proj sn i e) (CL_Expr_proj sn i e')
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [CL_Model_Rules_RedSem_def] >>
  disch_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  drule_then strip_assume_tac CL_Verify_denote_proj_inv >> gvs [] >>
  `CL_Model_Rules_Frame d e` by
    fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  `!l. MEM l (CL_Expr_fvarLeaves e) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_proj sn i e))`
    by simp [CL_Expr_fvarLeaves_def] >>
  `CL_Model_CtxOkS L env m phi d Deltaa e` by metis_tac [CL_Model_CtxOkS_of_subset] >>
  `CL_Model_Rules_Frame d e' /\ CL_Model_Rules_LeavesSub e' e /\
   ?ip. CL_Verify_denote m env phi d e' = SOME ip /\
      (!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d e rho ==>
        CL_Semantics_WellDenoted L rho ia ==> CL_Semantics_interp L rho ia <> CL_SetTheory_pt L ==>
        CL_Semantics_WellDenoted L rho ip /\ CL_Semantics_interp L rho ia = CL_Semantics_interp L rho ip)`
      by metis_tac [] >>
  `(CL_Model_Rules_Frame d (CL_Expr_proj sn i e')) /\
   CL_Model_Rules_LeavesSub (CL_Expr_proj sn i e') (CL_Expr_proj sn i e)` by
    fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_fvarLeaves_def, CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def] >>
  simp [] >> qexists_tac `CL_Verify_projNV (i + 1) ip` >>
  simp [CL_Verify_denote_proj] >> rpt strip_tac >>
  `CL_Semantics_interp L rho ia <> CL_SetTheory_pt L` by
    metis_tac [CL_Semantics_projNV_interp, CL_SetTheory_Tower_projS_pt] >>
  `CL_Model_LeavesGr L env m phi d e rho` by metis_tac [CL_Model_LeavesGr_of_subset] >>
  `CL_Semantics_WellDenoted L rho ia` by metis_tac [CL_Model_Rules_ProjAV_hoistV] >>
  `CL_Semantics_WellDenoted L rho ip /\ CL_Semantics_interp L rho ia = CL_Semantics_interp L rho ip`
    by metis_tac [] >>
  metis_tac [CL_Model_Rules_ProjAV_congrV, CL_Model_Rules_ProjAV_interp_congr]
QED

(* Lean: ConLeche.Model.Rules.beta_syntax  Model_Rules_RedSound.lean:151 *)
Theorem CL_Model_Rules_beta_syntax:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty body a ba aa.
    CL_Expr_WScoped d (CL_Expr_app (CL_Expr_lam ty body) a) ==>
    CL_Expr_looseBVarsBounded 0 (CL_Expr_app (CL_Expr_lam ty body) a) ==>
    CL_Expr_LeavesBounded (CL_Expr_app (CL_Expr_lam ty body) a) ==>
    CL_Verify_denote m env phi (d + 1)
      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) = SOME ba ==>
    CL_Verify_denote m env phi d a = SOME aa ==>
    CL_Model_Rules_Frame d (CL_Expr_instantiate1 body a 0) /\
    CL_Model_Rules_LeavesSub (CL_Expr_instantiate1 body a 0) (CL_Expr_app (CL_Expr_lam ty body) a) /\
    CL_Verify_denote m env phi d (CL_Expr_instantiate1 body a 0) = SOME (CL_Term_Term_inst ba aa 0)
Proof
  simp [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_Model_Rules_LeavesSub (CL_Expr_instantiate1 body a 0) (CL_Expr_app (CL_Expr_lam ty body) a)` by
    (simp [CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
     metis_tac [CL_Expr_fvarLeaves_instantiate1]) >>
  `CL_Expr_WScoped d (CL_Expr_instantiate1 body a 0)`
    by metis_tac [CL_Expr_WScoped_instantiate1_gen] >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body a 0)` by
    (mp_tac (SIMP_RULE (srw_ss()) []
       (Q.SPECL [`body`,`0`] (UNDISCH (Q.SPEC `a` CL_Expr_looseBVarsBounded_instantiate1_gen)))) >>
     simp [] >> metis_tac []) >>
  `CL_Expr_LeavesBounded (CL_Expr_instantiate1 body a 0)` by
    (fs [CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def] >> metis_tac []) >>
  simp [CL_Model_Rules_Frame_def] >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi`
    by metis_tac [CL_Model_EnvModel_acval_closed] >>
  `!n psi y k. CL_Term_Term_inst (m n psi) y k = m n psi`
    by metis_tac [CL_Model_acval_inst_self] >>
  `CL_Expr_fvarsBelow d body` by metis_tac [CL_Expr_WScoped_fvarsBelow] >>
  qspecl_then [`env`,`phi`,`m`] mp_tac CL_Verify_denote_beta >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (qspecl_then [`d`,`ty`,`body`,`a`,`aa`] mp_tac) >>
  simp [] >> disch_then (qspec_then `0` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.Rules.Red.beta_sound  Model_Rules_RedSound.lean:178 *)
Theorem CL_Model_Rules_Red_beta_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty body a.
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_app (CL_Expr_lam ty body) a) (CL_Expr_instantiate1 body a 0)
Proof
  simp [CL_Model_Rules_RedSem_def] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_then strip_assume_tac CL_Verify_denote_app_inv >> gvs [] >>
  drule_then strip_assume_tac CL_Verify_denote_lam_inv >> gvs [] >>
  `CL_Model_Rules_Frame d (CL_Expr_instantiate1 body a 0) /\
   CL_Model_Rules_LeavesSub (CL_Expr_instantiate1 body a 0) (CL_Expr_app (CL_Expr_lam ty body) a) /\
   CL_Verify_denote m env phi d (CL_Expr_instantiate1 body a 0) = SOME (CL_Term_Term_inst ba aa 0)`
    by metis_tac [CL_Model_Rules_beta_syntax, CL_Model_Rules_Frame_def] >>
  simp [] >> metis_tac [CL_Model_Rules_betaV]
QED

(* Lean: ConLeche.Model.Rules.Red.appSpine_sound  Model_Rules_RedSound.lean:194 *)
Theorem CL_Model_Rules_Red_appSpine_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d f f'.
    CL_Model_Rules_RedSem L env m phi d f f' ==>
    !ass. CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN f ass) (CL_Expr_mkAppN f' ass)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qsuff_tac `!ass f f'. CL_Model_Rules_RedSem L env m phi d f f' ==>
     CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN f ass) (CL_Expr_mkAppN f' ass)` >-
     metis_tac [] >>
  Induct >> simp [CL_Expr_mkAppN_def] >> metis_tac [CL_Model_Rules_Red_appFn_sound]
QED

(* Lean: ConLeche.Model.Rules.Red.betaSpine_sound  Model_Rules_RedSound.lean:202 *)
Theorem CL_Model_Rules_Red_betaSpine_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d vals f b bs.
    CL_Expr_stripLams (LENGTH vals) f = SOME (bs,b) ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN f vals) (CL_Expr_instantiateList b (REVERSE vals) 0)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> ntac 2 gen_tac >>
  Induct_on `vals` >-
    (simp [CL_Expr_stripLams_def, CL_Expr_mkAppN_def, CL_Expr_instantiateList_nil] >>
     metis_tac [CL_Model_Rules_Red_refl_sound]) >>
  Cases_on `f` >> simp [CL_Expr_stripLams_def, CL_Expr_mkAppN_def] >>
  rename1 `CL_Expr_stripLams (LENGTH vals) body` >>
  Cases_on `CL_Expr_stripLams (LENGTH vals) body` >> simp [] >>
  PairCases_on `x` >> simp [] >> rpt gen_tac >> gvs [] >>
  rename1 `CL_Expr_mkAppN (CL_Expr_app (CL_Expr_lam ty body) v) vals` >>
  `?bs'. CL_Expr_stripLams (LENGTH vals) (CL_Expr_instantiate1 body v 0) =
          SOME (bs', CL_Expr_instantiate1 x1 v (LENGTH vals))` by
    (drule (Q.SPECL [`v`,`LENGTH (vals:CL_Expr list)`,`body`,`x0`,`x1`,`0`] CL_Expr_stripLams_instantiate1) >> simp []) >>
  `CL_Model_Rules_RedSem L env m phi d
      (CL_Expr_mkAppN (CL_Expr_app (CL_Expr_lam ty body) v) vals)
      (CL_Expr_mkAppN (CL_Expr_instantiate1 body v 0) vals)` by
    metis_tac [CL_Model_Rules_Red_beta_sound, CL_Model_Rules_Red_appSpine_sound] >>
  simp [CL_Expr_instantiateList_append_one] >> metis_tac [CL_Model_Rules_Red_trans_sound]
QED

(* Lean: ConLeche.Model.Rules.Red.zeta_soundU  Model_Rules_RedSound.lean:235 *)
Theorem CL_Model_Rules_Red_zeta_soundU:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty v body.
    CL_Model_Rules_RedSemU L env m phi d (CL_Expr_letE ty v body) (CL_Expr_instantiate1 body v 0)
Proof
  simp [CL_Model_Rules_RedSemU_def] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_then strip_assume_tac CL_Verify_denote_letE_inv >> gvs [] >>
  `CL_Model_Rules_Frame d (CL_Expr_instantiate1 body v 0) /\
   CL_Model_Rules_LeavesSub (CL_Expr_instantiate1 body v 0) (CL_Expr_letE ty v body) /\
   CL_Verify_denote m env phi d (CL_Expr_instantiate1 body v 0) = SOME (CL_Term_Term_inst ba va 0)`
    by metis_tac [CL_Model_Rules_zeta_syntax] >>
  simp [] >>
  simp [CL_Semantics_interp_zeta] >> metis_tac [CL_Semantics_WellDenoted_zeta, CL_Semantics_WellDenoted_letE_val]
QED

(* Lean: ConLeche.Model.Rules.Red.zeta_sound  Model_Rules_RedSound.lean:246 *)
Theorem CL_Model_Rules_Red_zeta_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d ty v body.
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_letE ty v body) (CL_Expr_instantiate1 body v 0)
Proof
  metis_tac [CL_Model_Rules_RedSemU_cond, CL_Model_Rules_Red_zeta_soundU]
QED

(* Lean: ConLeche.Model.Rules.Red.delta_soundU  Model_Rules_RedSound.lean:250 *)
Theorem CL_Model_Rules_Red_delta_soundU:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d e e'.
    CL_unfoldDefinition env e = SOME e' ==>
    CL_Model_Rules_RedSemU L env m phi d e e'
Proof
  simp [CL_Model_Rules_RedSemU_def, CL_Model_Rules_RulesInputs_def] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_Model_Rules_LeavesSub e' e` by metis_tac [CL_Model_Rules_LeavesSub_def, CL_unfoldDefinition_fvarLeaves] >>
  `CL_Model_Rules_Frame d e'` by
    (fs [CL_Model_Rules_Frame_def] >>
     metis_tac [CL_unfoldDefinition_WScoped, CL_unfoldDefinition_looseBVars,
                CL_Model_Rules_LeavesSub_def, CL_Expr_LeavesBounded_def]) >>
  simp [] >> metis_tac [CL_Model_Rules_denote_unfoldDefinition]
QED
