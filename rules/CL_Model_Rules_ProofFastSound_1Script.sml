Theory CL_Model_Rules_ProofFastSound_1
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
  CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1 CL_Verify_Shift_1
  CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_PropRead_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1
  CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2
  CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2 CL_Verify_PropReadInst_3 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1 CL_Model_Reading_Levels_1
  CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1
  CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
  CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2 CL_Model_Rules_RedSound_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.redSem_mkAppN_congr  Model_Rules_ProofFastSound.lean:57 *)
Theorem CL_Model_Rules_redSem_mkAppN_congr:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d rest f f'.
    CL_Model_Rules_RedSem L env m phi d f f' ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN f rest) (CL_Expr_mkAppN f' rest)
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >> ntac 2 gen_tac >>
  Induct >> simp [CL_Expr_mkAppN_def] >>
  metis_tac [CL_Model_Rules_Red_appFn_sound]
QED

(* Lean: ConLeche.Model.Rules.instantiate1_of_bounded  Model_Rules_ProofFastSound.lean:64 *)
Theorem CL_Model_Rules_instantiate1_of_bounded:
  !v e k j. CL_Expr_looseBVarsBounded k e ==> k <= j ==> CL_Expr_instantiate1 e v j = e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_looseBVarsBounded_def, CL_Expr_instantiate1_def] >>
  rpt strip_tac >> TRY (first_x_assum irule >> metis_tac [LESS_EQ_MONO, ADD1]) >>
  `~(n = j) /\ ~(j < n)` by decide_tac >> simp []
QED

(* Lean: ConLeche.Model.Rules.IsLams  Model_Rules_ProofFastSound.lean:97 *)
Inductive CL_Model_Rules_IsLams:
[CL_Model_Rules_IsLams_zero:]
  (!e. CL_Model_Rules_IsLams (0:num) e e)
[CL_Model_Rules_IsLams_succ:]
  (!m t b body. CL_Model_Rules_IsLams m b body ==>
     CL_Model_Rules_IsLams (m + 1) (CL_Expr_lam t b) body)
End

(* Lean: ConLeche.Model.Rules.isLams_of_lamProj?  Model_Rules_ProofFastSound.lean:103 *)
Theorem CL_Model_Rules_isLams_of_lamProjQ:
  !k0 e k j. CL_lamProjQ k0 e = SOME (k,j) ==>
    ?n. k = k0 + n /\ CL_Model_Rules_IsLams n e (CL_Expr_bvar j) /\ j < k
Proof
  `!e k0 k j. CL_lamProjQ k0 e = SOME (k,j) ==>
     ?n. k = k0 + n /\ CL_Model_Rules_IsLams n e (CL_Expr_bvar j) /\ j < k`
    suffices_by metis_tac [] >>
  Induct >> simp [CL_lamProjQ_def, CL_Model_Rules_IsLams_zero] >>
  rpt strip_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  qexists_tac `n + 1` >>
  simp [CL_Model_Rules_IsLams_succ] >> decide_tac
QED

(* Lean: ConLeche.Model.Rules.IsLams.instantiate1  Model_Rules_ProofFastSound.lean:119 *)
Theorem CL_Model_Rules_IsLams_instantiate1:
  !v n e body k. CL_Model_Rules_IsLams n e body ==>
    CL_Model_Rules_IsLams n (CL_Expr_instantiate1 e v k) (CL_Expr_instantiate1 body v (k + n))
Proof
  gen_tac >>
  `!n e body. CL_Model_Rules_IsLams n e body ==>
    !k. CL_Model_Rules_IsLams n (CL_Expr_instantiate1 e v k)
      (CL_Expr_instantiate1 body v (k + n))` suffices_by metis_tac [] >>
  ho_match_mp_tac CL_Model_Rules_IsLams_ind >>
  simp [CL_Expr_instantiate1_def, CL_Model_Rules_IsLams_zero] >>
  rpt strip_tac >> irule CL_Model_Rules_IsLams_succ >>
  sg `k + (n + 1) = (k + 1) + n` >- decide_tac >>
  pop_assum SUBST1_TAC >> first_x_assum (qspec_then `k + 1` ACCEPT_TAC)
QED

(* Lean: ConLeche.Model.Rules.isLams_instantiateLevelParams  Model_Rules_ProofFastSound.lean:129 *)
Theorem CL_Model_Rules_isLams_instantiateLevelParams:
  !ks us n e body. CL_Model_Rules_IsLams n e body ==>
    CL_Model_Rules_IsLams n (CL_Expr_instantiateLevelParams ks us e)
      (CL_Expr_instantiateLevelParams ks us body)
Proof
  rpt gen_tac >> rpt (pop_assum kall_tac) >>
  qid_spec_tac `body` >> qid_spec_tac `e` >> qid_spec_tac `n` >>
  ho_match_mp_tac CL_Model_Rules_IsLams_ind >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Model_Rules_IsLams_zero,
        CL_Model_Rules_IsLams_succ]
QED

Theorem cl_pf_isLams_zero_inv:
  !e c. CL_Model_Rules_IsLams 0 e c ==> e = c
Proof
  simp [Once CL_Model_Rules_IsLams_cases]
QED

Theorem cl_pf_isLams_suc_inv:
  !n e c. CL_Model_Rules_IsLams (SUC n) e c ==>
    ?t b. e = CL_Expr_lam t b /\ CL_Model_Rules_IsLams n b c
Proof
  simp [Once CL_Model_Rules_IsLams_cases, GSYM ADD1]
QED

Theorem cl_pf_beta_spine:
  CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Model_Rules_RedSem L env m phi d
      (CL_Expr_mkAppN (CL_Expr_lam t b) (a::rest))
      (CL_Expr_mkAppN (CL_Expr_instantiate1 b a 0) rest)
Proof
  strip_tac >> simp [CL_Expr_mkAppN_def] >>
  irule CL_Model_Rules_redSem_mkAppN_congr >>
  simp [CL_Model_Rules_Red_beta_sound]
QED

Theorem cl_pf_getD_fallback:
  i < LENGTH xs ==> CL_List_getD xs i x = CL_List_getD xs i y
Proof
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

Theorem cl_pf_lams_closed:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d args n e c.
    CL_Model_Rules_IsLams n e c ==>
    LENGTH args = n ==>
    CL_Expr_looseBVarsBounded 0 c ==>
    (!a. MEM a args ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN e args) c
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >> ntac 2 gen_tac >>
  Induct >> simp []
  >- metis_tac [CL_Expr_mkAppN_def, cl_pf_isLams_zero_inv, CL_Model_Rules_Red_refl_sound] >>
  rpt strip_tac >> drule cl_pf_isLams_suc_inv >>
  disch_then (qx_choose_then `t` (qx_choose_then `b` strip_assume_tac)) >>
  gvs [] >> rename1 `CL_Expr_mkAppN (CL_Expr_lam t b) (a::rest)` >>
  `CL_Expr_instantiate1 c a (LENGTH rest) = c` by
    (irule CL_Model_Rules_instantiate1_of_bounded >> qexists_tac `0` >> simp []) >>
  `CL_Model_Rules_IsLams (LENGTH rest) (CL_Expr_instantiate1 b a 0) c` by
    (qspecl_then [`a`,`LENGTH rest`,`b`,`c`,`0`] mp_tac CL_Model_Rules_IsLams_instantiate1 >>
     simp []) >>
  irule CL_Model_Rules_Red_trans_sound >> simp [] >>
  qexists_tac `CL_Expr_mkAppN (CL_Expr_instantiate1 b a 0) rest` >>
  simp [cl_pf_beta_spine] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.redSem_lams_bvar  Model_Rules_ProofFastSound.lean:135 *)
Theorem CL_Model_Rules_redSem_lams_bvar:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d args n j e.
    CL_Model_Rules_IsLams n e (CL_Expr_bvar j) ==>
    LENGTH args = n ==>
    j < n ==>
    (!a. MEM a args ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN e args) (CL_List_getD args (n - 1 - j) e)
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >> ntac 2 gen_tac >>
  Induct >> simp [] >>
  rpt strip_tac >> drule cl_pf_isLams_suc_inv >>
  disch_then (qx_choose_then `t` (qx_choose_then `b` strip_assume_tac)) >>
  gvs [] >> rename1 `CL_Expr_mkAppN (CL_Expr_lam t b) (a::rest)` >>
  `CL_Model_Rules_IsLams (LENGTH rest) (CL_Expr_instantiate1 b a 0)
     (CL_Expr_instantiate1 (CL_Expr_bvar j) a (LENGTH rest))` by
    (qspecl_then [`a`,`LENGTH rest`,`b`,`CL_Expr_bvar j`,`0`] mp_tac
      CL_Model_Rules_IsLams_instantiate1 >> simp []) >>
  irule CL_Model_Rules_Red_trans_sound >> simp [] >>
  qexists_tac `CL_Expr_mkAppN (CL_Expr_instantiate1 b a 0) rest` >>
  simp [cl_pf_beta_spine] >>
  Cases_on `j = LENGTH rest`
  >- (gvs [CL_Expr_instantiate1_def, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
      irule cl_pf_lams_closed >>
      simp [] >> metis_tac []) >>
  `j < LENGTH rest` by decide_tac >>
  `LENGTH rest - j = SUC (LENGTH rest - 1 - j)` by decide_tac >>
  `LENGTH rest - 1 - j < LENGTH rest` by decide_tac >>
  `CL_List_getD (a::rest) (LENGTH rest - j) (CL_Expr_lam t b) =
   CL_List_getD rest (LENGTH rest - 1 - j) (CL_Expr_instantiate1 b a 0)` by
    (asm_rewrite_tac [] >> simp [CL_List_getD_def, oEL_def, oEL_THM, CL_Option_getD_def]) >>
  gvs [CL_Expr_instantiate1_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.redSem_lams_bvar.redSem_lams_closed  Model_Rules_ProofFastSound.lean:174 *)
Theorem CL_Model_Rules_redSem_lams_bvar_redSem_lams_closed:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d args n e c.
    CL_Model_Rules_IsLams n e c ==>
    LENGTH args = n ==>
    CL_Expr_looseBVarsBounded 0 c ==>
    (!a. MEM a args ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_mkAppN e args) c
Proof
  ACCEPT_TAC cl_pf_lams_closed
QED

Theorem cl_pf_unwrap_step:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_Rules_RulesInputs L env m phi /\
  CL_Expr_getAppFn e = CL_Expr_const c us /\
  CL_Env_findQ env c = SOME (CL_ConstantInfo_defnInfo cv v hints) /\
  CL_lamProjQ 0 v = SOME (k,j) /\ LENGTH (CL_Expr_getAppArgs e) = k ==>
  CL_Model_Rules_RedSem L env m phi d e
    (CL_List_getD (CL_Expr_getAppArgs e) (k - 1 - j) e)
Proof
  strip_tac >> rewrite_tac [CL_Model_Rules_RedSem_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Expr_mkAppN (CL_Expr_const c us) (CL_Expr_getAppArgs e) = e` by
    metis_tac [CL_Expr_mkAppN_getApp] >>
  `?fa. CL_Verify_denote m env phi d (CL_Expr_const c us) = SOME fa` by
    metis_tac [CL_Verify_denote_mkAppN_inv] >>
  `LENGTH us = LENGTH cv.levelParams` by
    (imp_res_tac CL_Model_Rules_denote_const_arityK >>
     fs [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Model_Rules_IsLams k v (CL_Expr_bvar j) /\ j < k` by
    (drule CL_Model_Rules_isLams_of_lamProjQ >> simp [] >> metis_tac []) >>
  `CL_unfoldDefinition env e = SOME
    (CL_Expr_mkAppN (CL_Expr_instantiateLevelParams cv.levelParams us v) (CL_Expr_getAppArgs e))` by
    simp [CL_unfoldDefinition_def] >>
  `CL_Model_Rules_IsLams k (CL_Expr_instantiateLevelParams cv.levelParams us v) (CL_Expr_bvar j)` by
    (qspecl_then [`cv.levelParams`,`us`,`k`,`v`,`CL_Expr_bvar j`] mp_tac
       CL_Model_Rules_isLams_instantiateLevelParams >>
     simp [CL_Expr_instantiateLevelParams_def]) >>
  `!a. MEM a (CL_Expr_getAppArgs e) ==> CL_Expr_looseBVarsBounded 0 a` by
    metis_tac [CL_Model_Rules_Frame_def, CL_looseBVarsBounded_getAppArgs] >>
  `k - 1 - j < LENGTH (CL_Expr_getAppArgs e)` by decide_tac >>
  `CL_List_getD (CL_Expr_getAppArgs e) (k - 1 - j)
       (CL_Expr_instantiateLevelParams cv.levelParams us v) =
     CL_List_getD (CL_Expr_getAppArgs e) (k - 1 - j) e` by
    simp [cl_pf_getD_fallback] >>
  `CL_Model_Rules_RedSem L env m phi d
    (CL_Expr_mkAppN (CL_Expr_instantiateLevelParams cv.levelParams us v) (CL_Expr_getAppArgs e))
    (CL_List_getD (CL_Expr_getAppArgs e) (k - 1 - j)
      (CL_Expr_instantiateLevelParams cv.levelParams us v))` by
    metis_tac [CL_Model_Rules_redSem_lams_bvar] >>
  `CL_Model_Rules_RedSem L env m phi d e
     (CL_List_getD (CL_Expr_getAppArgs e) (k - 1 - j) e)` by
    (irule CL_Model_Rules_Red_trans_sound >> simp [] >>
     qexists_tac `CL_Expr_mkAppN (CL_Expr_instantiateLevelParams cv.levelParams us v) (CL_Expr_getAppArgs e)` >>
     fs [] >> metis_tac [CL_Model_Rules_Red_delta_sound]) >>
  pop_assum (mp_tac o REWRITE_RULE [CL_Model_Rules_RedSem_def]) >>
  disch_then (fn th => first_assum (fn hf =>
    mp_tac (Q.SPECL [`Deltaa`,`ea`] (MP th hf)))) >> simp []
QED

(* Lean: ConLeche.Model.Rules.redSem_unwrapIdDefs  Model_Rules_ProofFastSound.lean:194 *)
Theorem CL_Model_Rules_redSem_unwrapIdDefs:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d fuel e. CL_Model_Rules_RedSem L env m phi d e (CL_unwrapIdDefs (CL_Env_findQ env) fuel e)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qid_spec_tac `e` >> Induct_on `fuel` >>
  simp [CL_unwrapIdDefs_def, CL_Model_Rules_Red_refl_sound] >>
  gen_tac >> rpt (BasicProvers.TOP_CASE_TAC >> gvs [CL_Model_Rules_Red_refl_sound]) >>
  rename1 `CL_List_getD _ (_ - (j + 1)) e` >>
  irule CL_Model_Rules_Red_trans_sound >> simp [] >>
  qexists_tac `CL_List_getD (CL_Expr_getAppArgs e) (LENGTH (CL_Expr_getAppArgs e) - 1 - j) e` >>
  simp [] >>
  sg `LENGTH (CL_Expr_getAppArgs e) - (j + 1) =
      LENGTH (CL_Expr_getAppArgs e) - 1 - j` >- decide_tac >>
  pop_assum SUBST1_TAC >> metis_tac [cl_pf_unwrap_step]
QED
