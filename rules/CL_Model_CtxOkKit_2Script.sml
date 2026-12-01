Theory CL_Model_CtxOkKit_2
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
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1
  CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1 CL_Verify_Denote_VClosed_1
  CL_SetTheory_Derive_Universe_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_EnvWF_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_EnvPreds_1 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Pinned_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CtxOkS.proj_arg  Model_CtxOkKit.lean:338 *)
Theorem CL_Model_CtxOkS_proj_arg:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_proj sn i e) ==>
  CL_Model_CtxOkS L env m phi d Deltaa e
Proof
  simp [CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def]
QED

Theorem ctxok_leaf_scoped[local]:
  CL_Expr_WScoped d e /\ MEM l (CL_Expr_fvarLeaves e) ==>
  CL_Expr_WScoped d (SND l)
Proof
  strip_tac >> drule_all CL_Expr_WScoped_leaves >> strip_tac >>
  irule CL_Expr_WScoped_mono >> qexists_tac `FST l` >> simp [] >> decide_tac
QED

Theorem ctxok_denote_weaken[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_Expr_WScoped d e ==>
  CL_Verify_denote m env phi (d + 1) e =
  OPTION_MAP (\x. CL_Term_Term_liftN 1 x 0) (CL_Verify_denote m env phi d e)
Proof
  strip_tac >> irule CL_Verify_denote_weaken_top >>
  metis_tac [CL_Model_EnvModel_acval_closed]
QED

Theorem ctxok_interp_lift[local]:
  CL_SetTheory L ==>
  CL_Semantics_interp L rho (CL_Term_Term_liftN 1 t 0) =
  CL_Semantics_interp L (\j. rho (j + 1)) t
Proof
  simp [GSYM CL_Term_Term_lift_def, CL_Semantics_interp_lift]
QED

(* Lean: ConLeche.Model.CtxOkS.weakenTop  Model_CtxOkKit.lean:344 *)
Theorem CL_Model_CtxOkS_weakenTop:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa e ==>
  CL_Model_CtxOkS L env m phi (d + 1) (Ba::Deltaa) e
Proof
  rpt strip_tac >>
  `CL_Expr_WScoped d e` by metis_tac [CL_Model_CtxOkS_wScoped] >>
  qpat_x_assum `CL_Model_CtxOkS _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_CtxOkS_def]) >>
  REWRITE_TAC [CL_Model_CtxOkS_def] >> conj_tac >- simp [ADD1] >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!l. _` (qspec_then `l` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  conj_tac >- decide_tac >> conj_tac >- (first_assum ACCEPT_TAC) >>
  `CL_Expr_WScoped d (SND l)` by metis_tac [ctxok_leaf_scoped] >>
  qexistsl_tac [`CL_Term_Term_liftN 1 tya 0`, `Aa`] >>
  conj_tac
  >- (qsuff_tac `CL_Verify_denote m env phi (d + 1) (SND l) =
                 OPTION_MAP (\x. CL_Term_Term_liftN 1 x 0) (CL_Verify_denote m env phi d (SND l))`
      >- simp [] >> metis_tac [ctxok_denote_weaken]) >>
  `d + 1 - 1 - FST l = (d - 1 - FST l) + 1` by decide_tac >>
  pop_assum SUBST1_TAC >>
  conj_tac >- fs [oEL_def] >>
  rpt strip_tac >>
  `CL_Semantics_Sat L Deltaa (\j. rho (j + 1))` by
    (drule_all CL_Semantics_Sat_tail >> simp []) >>
  qpat_x_assum `!rho. CL_Semantics_Sat _ _ rho ==> _`
    (qspec_then `\j. rho (j + 1)` mp_tac) >>
  asm_simp_tac bool_ss [ctxok_interp_lift, ADD_ASSOC]
QED

(* Lean: ConLeche.Model.CtxOkS.openS  Model_CtxOkKit.lean:363 *)
Theorem CL_Model_CtxOkS_openS:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa ty ==>
  CL_Model_CtxOkS L env m phi d Deltaa body ==>
  CL_Verify_denote m env phi d ty = SOME ta ==>
  CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)
Proof
  rpt strip_tac >>
  `CL_Expr_WScoped d ty` by metis_tac [CL_Model_CtxOkS_wScoped] >>
  `CL_Expr_fvarsBelow d ty` by metis_tac [CL_Expr_WScoped_fvarsBelow] >>
  `CL_Verify_denote m env phi (d + 1) ty = SOME (CL_Term_Term_liftN 1 ta 0)` by
    (imp_res_tac ctxok_denote_weaken >> fs []) >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa) ty /\
   CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa) body` by
    metis_tac [CL_Model_CtxOkS_weakenTop] >>
  fs [CL_Model_CtxOkS_def] >> rpt gen_tac >> disch_tac >>
  drule CL_Expr_fvarLeaves_instantiate1 >> simp [CL_Expr_fvarLeaves_def] >>
  disch_then (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
  >- metis_tac []
  >- fs [oEL_def, ctxok_interp_lift]
  >- metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.of_subset  Model_CtxOkKit.lean:394 *)
Theorem CL_Model_LeavesGr_of_subset:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d e rho ==>
  (!l. MEM l (CL_Expr_fvarLeaves e') ==> MEM l (CL_Expr_fvarLeaves e)) ==>
  CL_Model_LeavesGr L env m phi d e' rho
Proof
  rw [CL_Model_LeavesGr_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.of_fvarLeaves_nil  Model_CtxOkKit.lean:400 *)
Theorem CL_Model_LeavesGr_of_fvarLeaves_nil:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Expr_fvarLeaves e = [] ==>
  CL_Model_LeavesGr L env m phi d e rho
Proof
  simp [CL_Model_LeavesGr_def]
QED

(* Lean: ConLeche.Model.LeavesGr.app  Model_CtxOkKit.lean:406 *)
Theorem CL_Model_LeavesGr_app:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d f rho ==>
  CL_Model_LeavesGr L env m phi d x rho ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_app f x) rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.app_fn  Model_CtxOkKit.lean:415 *)
Theorem CL_Model_LeavesGr_app_fn:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_app f x) rho ==>
  CL_Model_LeavesGr L env m phi d f rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.app_arg  Model_CtxOkKit.lean:420 *)
Theorem CL_Model_LeavesGr_app_arg:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_app f x) rho ==>
  CL_Model_LeavesGr L env m phi d x rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.forallE_ty  Model_CtxOkKit.lean:425 *)
Theorem CL_Model_LeavesGr_forallE_ty:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_forallE ty body) rho ==>
  CL_Model_LeavesGr L env m phi d ty rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.forallE_body  Model_CtxOkKit.lean:431 *)
Theorem CL_Model_LeavesGr_forallE_body:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_forallE ty body) rho ==>
  CL_Model_LeavesGr L env m phi d body rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.lam_ty  Model_CtxOkKit.lean:437 *)
Theorem CL_Model_LeavesGr_lam_ty:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_lam ty body) rho ==>
  CL_Model_LeavesGr L env m phi d ty rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.lam_body  Model_CtxOkKit.lean:443 *)
Theorem CL_Model_LeavesGr_lam_body:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_lam ty body) rho ==>
  CL_Model_LeavesGr L env m phi d body rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.proj_arg  Model_CtxOkKit.lean:449 *)
Theorem CL_Model_LeavesGr_proj_arg:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_LeavesGr L env m phi d (CL_Expr_proj sn i e) rho ==>
  CL_Model_LeavesGr L env m phi d e rho
Proof
  rw [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.LeavesGr.weakenTop  Model_CtxOkKit.lean:453 *)
Theorem CL_Model_LeavesGr_weakenTop:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_CtxOkS L env m phi d Deltaa e ==>
  CL_Model_LeavesGr L env m phi d e (\j. rho (j + 1)) ==>
  CL_Model_LeavesGr L env m phi (d + 1) e rho
Proof
  rpt strip_tac >>
  `CL_Expr_WScoped d e` by metis_tac [CL_Model_CtxOkS_wScoped] >>
  fs [CL_Model_LeavesGr_def] >> rpt strip_tac >>
  `CL_Expr_WScoped d (SND l)` by metis_tac [ctxok_leaf_scoped] >>
  `CL_Verify_denote m env phi (d + 1) (SND l) =
   OPTION_MAP (\x. CL_Term_Term_liftN 1 x 0) (CL_Verify_denote m env phi d (SND l))` by
    metis_tac [ctxok_denote_weaken] >>
  gvs [optionTheory.OPTION_MAP_EQ_SOME] >>
  simp [CL_Model_WellDenotedTy_liftN, CL_Semantics_shiftE_zero] >> metis_tac []
QED
