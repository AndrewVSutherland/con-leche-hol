Theory CL_Model_Rules_FormerSound_1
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
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1
  CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1
  CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1
  CL_Semantics_Frame_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.FormerSort.sort_sound  Model_Rules_FormerSound.lean:32 *)
Theorem CL_Model_Rules_FormerSort_sort_sound:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi d e s.
        CL_Model_Rules_RedSem L env m phi d e (CL_Expr_sort s) ==>
        CL_Model_Rules_FormerSortSem L env m phi d 0 e s))
Proof
  rw[CL_Model_Rules_FormerSortSem_def, CL_Model_Rules_RedSem_def,
     CL_SetModel_TowerEndsPt_def] >>
  Cases_on `CL_Semantics_interp L rho ea = CL_SetTheory_pt L` >> simp[] >>
  qpat_x_assum `CL_Model_Rules_Frame d e ==> _`
    (mp_tac o Q.SPECL [`Deltaa`, `ea`] o UNDISCH) >>
  simp[CL_Verify_denote_sort, CL_Semantics_interp_sort] >>
  metis_tac[]
QED

Theorem formerSort_open_frame:
  CL_Model_Rules_Frame d (CL_Expr_forallE dom b) ==>
  CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
Proof
  rw[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  `CL_Expr_LeavesBounded dom /\ CL_Expr_LeavesBounded b` by
    (fs[CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac[]) >>
  metis_tac[CL_Semantics_frame_open2]
QED

(* Lean: ConLeche.Model.Rules.FormerSort.pi_sound  Model_Rules_FormerSound.lean:44 *)
Theorem CL_Model_Rules_FormerSort_pi_sound:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi d n e dom b s.
        CL_Model_Rules_RedSem L env m phi d e (CL_Expr_forallE dom b) ==>
        CL_Model_Rules_FormerSortSem L env m phi (d + 1) n
          (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0) s ==>
        CL_Model_Rules_FormerSortSem L env m phi d (n + 1) e s))
Proof
  simp[CL_Model_Rules_RedSem_def, CL_Model_Rules_FormerSortSem_def,
      ONCE_REWRITE_RULE [ADD1] (CONJUNCT2 CL_SetModel_TowerEndsPt_def)] >> rpt strip_tac >>
  Cases_on `CL_Semantics_interp L rho ea = CL_SetTheory_pt L` >> simp[] >>
  qpat_x_assum `CL_Model_Rules_Frame d e ==> _`
    (mp_tac o Q.SPECL [`Deltaa`, `ea`] o UNDISCH) >> simp[] >> strip_tac >>
  first_x_assum (qspec_then `rho` mp_tac) >> simp[] >> strip_tac >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs[CL_Semantics_WellDenoted_def] >>
  qexistsl_tac [`CL_Semantics_interp L rho ta`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) ba`] >>
  conj_tac >- metis_tac[CL_Semantics_interp_pi] >> BETA_TAC >> rpt strip_tac >>
  `CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)` by
    metis_tac[formerSort_open_frame] >>
  fs[CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_forallE dom b)` by
    metis_tac[CL_Model_CtxOkS_of_subset] >>
  `CL_Model_LeavesGr L env m phi d (CL_Expr_forallE dom b) rho` by
    metis_tac[CL_Model_LeavesGr_of_subset] >>
  `CL_Model_CtxOkS L env m phi d Deltaa dom /\ CL_Model_CtxOkS L env m phi d Deltaa b` by
    metis_tac[CL_Model_CtxOkS_forallE_ty, CL_Model_CtxOkS_forallE_body] >>
  `CL_Model_LeavesGr L env m phi d dom rho /\ CL_Model_LeavesGr L env m phi d b rho` by
    metis_tac[CL_Model_LeavesGr_forallE_ty, CL_Model_LeavesGr_forallE_body] >>
  `CL_Model_WellDenotedTy L rho ta` by simp[CL_Model_WellDenotedTy_def] >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa)
    (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)` by
    metis_tac[CL_Model_CtxOkS_openS] >>
  `CL_Semantics_Sat L (ta::Deltaa) (CL_Semantics_cons a rho)` by
    metis_tac[CL_Semantics_Sat_cons] >>
  `CL_Model_LeavesGr L env m phi (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
    (CL_Semantics_cons a rho)` by metis_tac[CL_Model_LeavesGr_open] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.IotaCase.three_sound  Model_Rules_FormerSound.lean:70 *)
Theorem CL_Model_Rules_IotaCase_three_sound:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi isK cvj us. CL_Model_Rules_IotaCaseSem L env m phi isK cvj us T))
Proof
  simp[CL_Model_Rules_IotaCaseSem_def]
QED

(* Lean: ConLeche.Model.Rules.IotaCase.k_sound  Model_Rules_FormerSound.lean:74 *)
Theorem CL_Model_Rules_IotaCase_k_sound:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi cvj us. CL_Model_Rules_IotaCaseSem L env m phi T cvj us F))
Proof
  simp[CL_Model_Rules_IotaCaseSem_def]
QED

(* Lean: ConLeche.Model.Rules.IotaCase.never_sound  Model_Rules_FormerSound.lean:77 *)
Theorem CL_Model_Rules_IotaCase_never_sound:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi cvj (cvT:CL_ConstantVal) caps us.
        CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (cvT,caps) ==>
        LENGTH cvT.levelParams = LENGTH us ==>
        CL_formerNeverZero cvT us ==>
        CL_Model_Rules_IotaCaseSem L env m phi F cvj us F))
Proof
  rw[CL_Model_Rules_IotaCaseSem_def, CL_Model_FamNZ_def] >>
  qexistsl_tac [`cvT`, `caps`] >> simp[]
QED

(* Lean: ConLeche.Model.Rules.eval_ne_zero_of_isNever  Model_Rules_FormerSound.lean:84 *)
Theorem CL_Model_Rules_eval_ne_zero_of_isNever:
  !s. CL_PropWhen_isNever (CL_Level_zeronessOf s) ==>
    (!phi. CL_Level_eval phi s <> 0)
Proof
  rpt gen_tac >> Cases_on `CL_Level_zeronessOf s` >>
  simp[CL_PropWhen_isNever_def] >> gen_tac >>
  qspecl_then [`phi`, `s`] mp_tac CL_PropWhen_zeronessOf_sound >>
  simp[CL_PropWhen_holds_def]
QED

(* Lean: ConLeche.Model.Rules.formerSort_tower  Model_Rules_FormerSound.lean:94 *)
Theorem CL_Model_Rules_formerSort_tower:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi. CL_Model_Rules_RulesInputs L env m phi ==>
        (!TT (cvT:CL_ConstantVal) (caps:CL_IndCaps) us s.
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
          LENGTH us = LENGTH cvT.levelParams ==>
          CL_Model_Rules_FormerSortSem L env m phi 0 (caps.nparams + caps.nIdx)
            (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) s ==>
          (!ta. CL_Verify_denote m env phi 0
            (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) = SOME ta ==>
            (!rho. CL_SetModel_TowerEndsPt L (caps.nparams + caps.nIdx)
              (CL_Semantics_interp L rho ta) (CL_Level_eval phi s))))))
Proof
  rw[CL_Model_Rules_RulesInputs_def, CL_Model_Rules_FormerSortSem_def] >>
  (mp_tac o Q.SPEC `us` o UNDISCH o
   Q.SPECL [`TT`, `CL_ConstantInfo_indInfo cvT caps`] o UNDISCH o UNDISCH o
   Q.SPECL [`env`, `phi`, `m`] o UNDISCH o Q.SPEC `L`) CL_Model_Rules_constTy_pkg >>
  simp[CL_ConstantInfo_toConstantVal_def] >> strip_tac >>
  qpat_x_assum `!d. CL_Verify_denote _ _ _ d _ = _` (qspec_then `0` assume_tac) >>
  gvs[] >>
  (mp_tac o Q.SPECL [`0`, `[]`, `CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type`] o
   UNDISCH o Q.SPECL [`env`, `phi`, `m`] o UNDISCH o Q.SPEC `L`) CL_Model_Rules_frame_of_not_hasFvar >> simp[] >> strip_tac >>
  `CL_Semantics_Sat L [] rho` by simp[CL_Semantics_Sat_nil] >>
  `CL_Model_LeavesGr L env m phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) rho` by
    metis_tac[CL_Model_LeavesGr_of_fvarLeaves_nil, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.IotaCase.walk_sound  Model_Rules_FormerSound.lean:111 *)
Theorem CL_Model_Rules_IotaCase_walk_sound:
  !L. CL_SetTheory L ==>
    (!env m. CL_Model_EnvModel L env m ==>
      (!phi. CL_Model_Rules_RulesInputs L env m phi ==>
        (!cvj (cvT:CL_ConstantVal) (caps:CL_IndCaps) us s.
          CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (cvT,caps) ==>
          LENGTH cvT.levelParams = LENGTH us ==>
          CL_formerResSort cvT.type = NONE ==>
          CL_Model_Rules_FormerSortSem L env m phi 0 (caps.nparams + caps.nIdx)
            (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) s ==>
          CL_PropWhen_isNever (CL_Level_zeronessOf s) ==>
          CL_Model_Rules_IotaCaseSem L env m phi F cvj us F)))
Proof
  rw[CL_Model_Rules_IotaCaseSem_def, CL_Model_FamNZ_def] >>
  disj2_tac >> qexists_tac `CL_Level_eval phi s` >> conj_tac
  >- metis_tac[CL_Model_Rules_eval_ne_zero_of_isNever] >>
  drule CL_Model_ctorFamily_find >> strip_tac >>
  metis_tac[CL_Model_Rules_formerSort_tower, ADD_COMM]
QED
