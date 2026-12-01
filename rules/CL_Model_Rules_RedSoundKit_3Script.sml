Theory CL_Model_Rules_RedSoundKit_3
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
  CL_Model_Rules_RedSoundKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenotedTy.ne_pt  Model_Rules_RedSoundKit.lean:422 *)
Theorem CL_Model_WellDenotedTy_ne_pt:
  !L rho e. CL_SetTheory L ==> CL_Model_WellDenotedTy L rho e ==> CL_Semantics_interp L rho e <> CL_SetTheory_pt L
Proof
  simp [CL_Model_WellDenotedTy_def] >> metis_tac [CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.Model.Rules.hoist_spineV  Model_Rules_RedSoundKit.lean:426 *)
Theorem CL_Model_Rules_hoist_spineV:
  !L rho asa fa. CL_SetTheory L ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN fa asa) ==>
    CL_Semantics_WellDenoted L rho fa /\ (!x. MEM x asa ==> CL_Semantics_WellDenoted L rho x)
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >>
  first_x_assum (qspec_then `CL_Term_Term_app fa h` mp_tac) >>
  simp [] >> metis_tac [CL_Semantics_WellDenoted_app_fn, CL_Semantics_WellDenoted_app_arg]
QED

(* Lean: ConLeche.Model.Rules.leavesGr_spine  Model_Rules_RedSoundKit.lean:444 *)
Theorem CL_Model_Rules_leavesGr_spine:
  !L env phi m d a rho. CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_LeavesGr L env m phi d a rho ==>
    !x. MEM x (CL_Expr_getAppArgs a) ==> CL_Model_LeavesGr L env m phi d x rho
Proof
  rpt strip_tac >> irule CL_Model_LeavesGr_of_subset >>
  metis_tac [CL_fvarLeaves_getAppArgs]
QED

(* Lean: ConLeche.Model.Rules.frame_spine  Model_Rules_RedSoundKit.lean:451 *)
Theorem CL_Model_Rules_frame_spine:
  !L env phi m d Deltaa a. CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_Frame d a ==> CL_Model_CtxOkS L env m phi d Deltaa a ==>
    !x. MEM x (CL_Expr_getAppArgs a) ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def] >> rpt strip_tac
  >- metis_tac [CL_Expr_WScoped_getAppArgs]
  >- metis_tac [CL_looseBVarsBounded_getAppArgs]
  >- metis_tac [CL_fvarLeaves_getAppArgs]
  >> irule CL_Model_CtxOkS_of_subset >> metis_tac [CL_fvarLeaves_getAppArgs]
QED

(* Lean: ConLeche.Model.Rules.towerEntry_tele_closed  Model_Rules_RedSoundKit.lean:462 *)
Theorem CL_Model_Rules_towerEntry_tele_closed:
  !env. CL_EnvWF env ==>
    !TT i (entry:CL_ProjEntry). CL_Env_findProjQ env TT i = SOME entry ==>
    !us. ~CL_Expr_hasFvar (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) /\
         CL_Expr_looseBVarsBounded 0 (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body))
Proof
  simp [CL_projTele_hasFvar, CL_projTele_looseBVarsBounded] >>
  metis_tac [CL_projEntry_body_hasFvar, CL_projEntry_body_looseBVars]
QED

(* Lean: ConLeche.Model.Rules.towerEntry_tele_at_depth  Model_Rules_RedSoundKit.lean:476 *)
Theorem CL_Model_Rules_towerEntry_tele_at_depth:
  !L env phi m TT i (entry:CL_ProjEntry). CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Env_findProjQ env TT i = SOME entry ==>
    !us Ta. CL_Verify_denote m env phi 0 (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) = SOME Ta ==>
      (!d. CL_Verify_denote m env phi d (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) = SOME Ta) /\
      (!k. CL_Term_Term_liftN 1 Ta k = Ta)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `CL_EnvWF env /\ (!n psi. CL_Term_Term_Closed (m n psi))` by fs [CL_Model_EnvModel_def] >>
  drule_all CL_Model_Rules_towerEntry_tele_closed >> disch_then (qspec_then `us` strip_assume_tac) >>
  drule_all CL_Verify_denote_liftN_eq_self >> disch_then (qspec_then `1` assume_tac) >>
  simp [] >> irule CL_Verify_denote_depth_of_closed >>
  metis_tac [CL_Model_EnvModel_acval_closed]
QED

(* Lean: ConLeche.Model.Rules.PiChain  Model_Rules_RedSoundKit.lean:494 *)
Definition CL_Model_Rules_PiChain_def:
  (CL_Model_Rules_PiChain 0 e <=> T) /\
  (CL_Model_Rules_PiChain (SUC n) (CL_Term_Term_pi A B) <=> CL_Model_Rules_PiChain n B) /\
  (CL_Model_Rules_PiChain (SUC n) e <=> F)
End

(* Lean: ConLeche.Model.Rules.piChain_succ_inv  Model_Rules_RedSoundKit.lean:502 *)
Theorem CL_Model_Rules_piChain_succ_inv:
  !n e. CL_Model_Rules_PiChain (n + 1) e ==> ?A B. e = CL_Term_Term_pi A B /\ CL_Model_Rules_PiChain n B
Proof
  gen_tac >> Cases_on `e` >> simp [GSYM ADD1, CL_Model_Rules_PiChain_def]
QED

(* Lean: ConLeche.Model.Rules.PiChain.inst  Model_Rules_RedSoundKit.lean:509 *)
Theorem CL_Model_Rules_PiChain_inst:
  !n e a k. CL_Model_Rules_PiChain n e ==> CL_Model_Rules_PiChain n (CL_Term_Term_inst e a k)
Proof
  Induct >> simp [CL_Model_Rules_PiChain_def] >>
  Cases_on `e` >> simp [CL_Term_Term_inst_pi, CL_Model_Rules_PiChain_def]
QED

(* Lean: ConLeche.Model.Rules.piChain_of_stripPis  Model_Rules_RedSoundKit.lean:519 *)
Theorem CL_Model_Rules_piChain_of_stripPis:
  !env phi acval n d e ea. IS_SOME (CL_Expr_stripPis n e) ==>
    CL_Verify_denote acval env phi d e = SOME ea ==> CL_Model_Rules_PiChain n ea
Proof
  gen_tac >> gen_tac >> gen_tac >> Induct >> simp [CL_Model_Rules_PiChain_def] >>
  gen_tac >> Cases_on `e` >> simp [CL_Expr_stripPis_def, IS_SOME_MAP] >>
  rpt strip_tac >> drule CL_Verify_denote_forallE_inv >> strip_tac >>
  gvs [CL_Model_Rules_PiChain_def] >> metis_tac [CL_Expr_stripPis_instantiate1_isSome]
QED

(* Lean: ConLeche.Model.Rules.peelPis_of_piChain  Model_Rules_RedSoundKit.lean:545 *)
Theorem CL_Model_Rules_peelPis_of_piChain:
  !ass TT. CL_Model_Rules_PiChain (LENGTH ass) TT ==> ?rest. CL_Term_Term_peelPis TT ass = SOME rest
Proof
  Induct >> simp [CL_Term_Term_peelPis_def] >> rpt gen_tac >>
  rewrite_tac [ADD1] >> disch_then (mp_tac o MATCH_MP CL_Model_Rules_piChain_succ_inv) >>
  strip_tac >> gvs [CL_Term_Term_peelPis_def] >>
  first_x_assum irule >> irule CL_Model_Rules_PiChain_inst >> simp []
QED

(* Lean: ConLeche.Model.Rules.teleFit_of_inst  Model_Rules_RedSoundKit.lean:556 *)
Theorem CL_Model_Rules_teleFit_of_inst:
  !L aa xs E k rho rest. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH xs) E ==>
    CL_Model_TeleFit L rho (CL_Term_Term_inst E aa k) xs rest ==>
    CL_Model_TeleFit L (CL_Semantics_instE k (CL_Semantics_interp L (CL_Semantics_shiftE k 0 rho) aa) rho) E xs rest
Proof
  gen_tac >> gen_tac >> Induct
  >- (rw [] >> drule_all CL_Model_teleFit_nil_inv >>
      disch_then SUBST1_TAC >> simp [CL_Semantics_interp_inst, CL_Model_TeleFit_nil])
  >> rw [] >>
  `?A B. E = CL_Term_Term_pi A B /\ CL_Model_Rules_PiChain (LENGTH xs) B` by
    metis_tac [CL_Model_Rules_piChain_succ_inv, ADD1] >>
  gvs [CL_Term_Term_inst_pi] >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ (_::_) _`
    (mp_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases]) >> strip_tac >>
  irule CL_Model_TeleFit_cons >> conj_tac
  >- (qpat_x_assum `L.Mem h _` mp_tac >> simp [CL_Semantics_interp_inst])
  >> first_x_assum (qspecl_then [`B`, `k + 1`, `CL_Semantics_cons h rho`, `rest`] mp_tac) >>
  simp [CL_Semantics_cons_instE, CL_Semantics_shiftE_succ_cons]
QED

(* Lean: ConLeche.Model.Rules.teleFit_of_inst0  Model_Rules_RedSoundKit.lean:582 *)
Theorem CL_Model_Rules_teleFit_of_inst0:
  !L aa xs E rho rest. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH xs) E ==>
    CL_Model_TeleFit L rho (CL_Term_Term_inst E aa 0) xs rest ==>
    CL_Model_TeleFit L (CL_Semantics_cons (CL_Semantics_interp L rho aa) rho) E xs rest
Proof
  rpt strip_tac >> drule_all CL_Model_Rules_teleFit_of_inst >>
  simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero]
QED

(* Lean: ConLeche.Model.Rules.teleFit_inst_of  Model_Rules_RedSoundKit.lean:589 *)
Theorem CL_Model_Rules_teleFit_inst_of:
  !L aa xs E k rho rest. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH xs) E ==>
    CL_Model_TeleFit L (CL_Semantics_instE k (CL_Semantics_interp L (CL_Semantics_shiftE k 0 rho) aa) rho) E xs rest ==>
    CL_Model_TeleFit L rho (CL_Term_Term_inst E aa k) xs rest
Proof
  gen_tac >> gen_tac >> Induct
  >- (rw [] >> drule_all CL_Model_teleFit_nil_inv >>
      disch_then SUBST1_TAC >> simp [GSYM CL_Semantics_interp_inst, CL_Model_TeleFit_nil])
  >> rw [] >>
  `?A B. E = CL_Term_Term_pi A B /\ CL_Model_Rules_PiChain (LENGTH xs) B` by
    metis_tac [CL_Model_Rules_piChain_succ_inv, ADD1] >>
  gvs [CL_Term_Term_inst_pi] >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ (_::_) _`
    (mp_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases]) >> strip_tac >>
  irule CL_Model_TeleFit_cons >> conj_tac >> fs [CL_Semantics_interp_inst] >>
  first_x_assum (qspecl_then [`B`, `k + 1`, `CL_Semantics_cons h rho`, `rest`] mp_tac) >>
  fs [CL_Semantics_cons_instE, CL_Semantics_shiftE_succ_cons]
QED

(* Lean: ConLeche.Model.Rules.teleFit_inst0_of  Model_Rules_RedSoundKit.lean:612 *)
Theorem CL_Model_Rules_teleFit_inst0_of:
  !L aa xs E rho rest. CL_SetTheory L ==> CL_Model_Rules_PiChain (LENGTH xs) E ==>
    CL_Model_TeleFit L (CL_Semantics_cons (CL_Semantics_interp L rho aa) rho) E xs rest ==>
    CL_Model_TeleFit L rho (CL_Term_Term_inst E aa 0) xs rest
Proof
  rpt strip_tac >> irule CL_Model_Rules_teleFit_inst_of >>
  simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero]
QED
