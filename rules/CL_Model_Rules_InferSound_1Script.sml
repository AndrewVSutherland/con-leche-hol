Theory CL_Model_Rules_InferSound_1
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
  CL_Verify_Subst_2 CL_Semantics_LitParams_1 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2
  CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1
  CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvGuards_1
  CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1 CL_Semantics_Frame_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2
  CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1
  CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1
  CL_Semantics_LitStep_1 CL_Semantics_Skeleton_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_InferSoundKit_1 CL_Model_Rules_InferSoundKit_2 CL_Model_Rules_InferSoundKit_3
  CL_Model_Rules_InferSoundKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.InferSemFull.toIO  Model_Rules_InferSound.lean:57 *)
Theorem CL_Model_Rules_InferSemFull_toIO:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSemFull L env m phi d e t ==>
  CL_Model_Rules_InferSemIO L env m phi d e t
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_InferSemFull_def, CL_Model_Rules_InferSemIO_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_Rules_Frame d e ==> _` mp_tac >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`ea`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  strip_tac >> conj_tac >- simp [] >> conj_tac >- simp [] >>
  qexists_tac `ta` >> conj_tac >- simp [] >>
  rpt strip_tac >> irule CL_Model_Rules_IORelN_of_mem >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.InferSemFull.toSem  Model_Rules_InferSound.lean:65 *)
Theorem CL_Model_Rules_InferSemFull_toSem:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSemFull L env m phi d e t ==>
  CL_Model_Rules_InferSem L env m phi g d e t
Proof
  Cases_on `g` >> simp [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_toIO]
QED

(* Lean: ConLeche.Model.Rules.InferSem.apply  Model_Rules_InferSound.lean:72 *)
Theorem CL_Model_Rules_InferSem_apply:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d e t ==>
  CL_Model_Rules_Frame d e ==>
  (!Deltaa ea.
     CL_Model_CtxOkS L env m phi d Deltaa e ==>
     CL_Verify_denote m env phi d e = SOME ea ==>
     CL_Model_Rules_Frame d t /\
     CL_Model_Rules_LeavesSub t e /\
     (?ta. CL_Verify_denote m env phi d t = SOME ta /\
           (!rho. CL_Semantics_Sat L Deltaa rho ==>
                  CL_Model_LeavesGr L env m phi d e rho ==>
                  (CL_Rules_Grade_full = CL_Rules_Grade_io ==>
                   CL_Semantics_WellDenoted L rho ea) ==>
                  CL_Semantics_WellDenoted L rho ea /\
                  CL_Model_WellDenotedTy L rho ta /\
                  L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))))
Proof
  PURE_REWRITE_TAC [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_Rules_Frame d e ==> _` mp_tac >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`ea`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  strip_tac >> conj_tac >- simp [] >> conj_tac >- simp [] >>
  qexists_tac `ta` >> simp []
QED

(* Lean: ConLeche.Model.Rules.InferSem.of_uniform  Model_Rules_InferSound.lean:90 *)
Theorem CL_Model_Rules_InferSem_of_uniform:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  (!Deltaa ea.
     CL_Model_Rules_Frame d e ==>
     CL_Model_CtxOkS L env m phi d Deltaa e ==>
     CL_Verify_denote m env phi d e = SOME ea ==>
     CL_Model_Rules_Frame d t /\
     CL_Model_Rules_LeavesSub t e /\
     (?ta. CL_Verify_denote m env phi d t = SOME ta /\
           (!rho. CL_Semantics_Sat L Deltaa rho ==>
                  CL_Model_LeavesGr L env m phi d e rho ==>
                  (g = CL_Rules_Grade_io ==> CL_Semantics_WellDenoted L rho ea) ==>
                  CL_Semantics_WellDenoted L rho ea /\
                  CL_Model_WellDenotedTy L rho ta /\
                  L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta)))) ==>
  CL_Model_Rules_InferSem L env m phi g d e t
Proof
  Cases_on `g` >>
  (PURE_REWRITE_TAC [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def,
                    CL_Model_Rules_InferSemIO_def, CL_Rules_Grade_distinct] >>
   rpt (gen_tac ORELSE disch_tac) >>
   first_x_assum (qspecl_then [`Deltaa`,`ea`] mp_tac) >>
   impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
   strip_tac >> conj_tac >- simp [] >> conj_tac >- simp [] >>
   qexists_tac `ta` >> conj_tac >- simp [] >>
   rpt (gen_tac ORELSE disch_tac))
  >- metis_tac [] >>
  irule CL_Model_Rules_IORelN_of_mem >> metis_tac []
QED

Theorem infer_red_sort_interp:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_Rules_RedSem L env m phi d s (CL_Expr_sort u) /\
  CL_Model_Rules_Frame d s /\ CL_Model_Rules_LeavesSub s e /\
  CL_Model_CtxOkS L env m phi d Deltaa e /\
  CL_Verify_denote m env phi d s = SOME sa /\
  CL_Semantics_Sat L Deltaa rho /\ CL_Model_LeavesGr L env m phi d e rho /\
  CL_Model_WellDenotedTy L rho sa ==>
  CL_Semantics_interp L rho sa = CL_SetTheory_univ L (CL_Level_eval phi u)
Proof
  strip_tac >> fs [CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_CtxOkS L env m phi d Deltaa s` by metis_tac [CL_Model_CtxOkS_of_subset] >>
  `CL_Model_LeavesGr L env m phi d s rho` by metis_tac [CL_Model_LeavesGr_of_subset] >>
  `CL_Semantics_interp L rho sa <> CL_SetTheory_pt L` by
    metis_tac [CL_Model_WellDenotedTy_ne_pt] >>
  `CL_Semantics_WellDenoted L rho sa` by fs [CL_Model_WellDenotedTy_def] >>
  qpat_x_assum `CL_Model_Rules_RedSem _ _ _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [CL_Model_Rules_RedSem_def] >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`sa`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  simp [CL_Verify_denote_sort, CL_Semantics_interp_sort] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.Rules.sortSem_of  Model_Rules_InferSound.lean:115 *)
Theorem CL_Model_Rules_sortSem_of:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSem L env m phi g d e s ==>
  CL_Model_Rules_RedSem L env m phi d s (CL_Expr_sort u) ==>
  (g = CL_Rules_Grade_io ==> CL_Rules_Red env d s (CL_Expr_sort u)) ==>
  CL_Model_Rules_Frame d e ==>
  (!Deltaa ea.
     CL_Model_CtxOkS L env m phi d Deltaa e ==>
     CL_Verify_denote m env phi d e = SOME ea ==>
     (!rho. CL_Semantics_Sat L Deltaa rho ==>
            CL_Model_LeavesGr L env m phi d e rho ==>
            (g = CL_Rules_Grade_io ==> CL_Model_WellDenotedTy L rho ea) ==>
            CL_Semantics_WellDenoted L rho ea /\
            L.Mem (CL_Semantics_interp L rho ea) (CL_SetTheory_univ L (CL_Level_eval phi u))))
Proof
  Cases_on `g` >>
  (PURE_REWRITE_TAC [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def,
                    CL_Model_Rules_InferSemIO_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_Rules_Frame d e ==> _` mp_tac >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`Deltaa`,`ea`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  strip_tac)
  >- (first_x_assum (qspec_then `rho` mp_tac) >>
      impl_tac >- simp [] >> impl_tac >- simp [] >> strip_tac >>
      `CL_Semantics_interp L rho ta = CL_SetTheory_univ L (CL_Level_eval phi u)` by
        (irule infer_red_sort_interp >> metis_tac []) >> fs []) >>
  `CL_Model_WellDenotedTy L rho ea` by fs [] >>
  `CL_Semantics_WellDenoted L rho ea` by fs [CL_Model_WellDenotedTy_def] >>
  simp [] >> first_x_assum (qspec_then `rho` mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  PURE_REWRITE_TAC [CL_Model_Rules_IORelN_def, CL_Model_Rules_IORel_def] >>
  strip_tac
  >- metis_tac [CL_Model_WellDenotedTy_ne_pt]
  >- (`CL_Model_WellDenotedTy L rho ta /\
       L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta)` by
        metis_tac [CL_Model_Rules_IOMem_of_reading] >>
      `CL_Semantics_interp L rho ta = CL_SetTheory_univ L (CL_Level_eval phi u)` by
        (irule infer_red_sort_interp >> metis_tac []) >> fs []) >>
  `?ty body. s = CL_Expr_forallE ty body` by
    metis_tac [CL_Model_Rules_IOHered__forallE] >>
  `CL_Rules_Red env d s (CL_Expr_sort u)` by fs [] >>
  gvs [] >> imp_res_tac CL_Rules_Red_rigid >> fs [CL_Rules_IsRigid_def]
QED

(* Lean: ConLeche.Model.Rules.Infer.sort_sound  Model_Rules_InferSound.lean:163 *)
Theorem CL_Model_Rules_Infer_sort_sound:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSem L env m phi g d (CL_Expr_sort u) (CL_Expr_sort (CL_Level_succ u))
Proof
  rpt strip_tac >> irule CL_Model_Rules_InferSemFull_toSem >>
  simp [CL_Model_Rules_InferSemFull_def, CL_Verify_denote_sort,
        CL_Model_Rules_Frame_def, CL_Model_Rules_LeavesSub_def,
        CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_sort,
        CL_Semantics_interp_sort, CL_SetTheory_IsTy_univ, CL_Level_eval_def] >>
  metis_tac [CL_Semantics_sound_sort, CL_Semantics_interp_sort]
QED

(* Lean: ConLeche.Model.Rules.Infer.fvar_sound  Model_Rules_InferSound.lean:178 *)
Theorem CL_Model_Rules_Infer_fvar_sound:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  idx < d ==>
  CL_Model_Rules_InferSem L env m phi g d (CL_Expr_fvar idx ty) ty
Proof
  rpt strip_tac >> irule CL_Model_Rules_InferSemFull_toSem >> simp [] >>
  rw [CL_Model_Rules_InferSemFull_def, CL_Verify_denote_fvar] >>
  fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
      CL_Model_Rules_LeavesSub_def, CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  `CL_Expr_WScoped d ty` by metis_tac [CL_Expr_WScoped_mono, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `CL_Expr_looseBVarsBounded 0 ty` by
    (qpat_x_assum `!l. _ ==> CL_Expr_looseBVarsBounded 0 (SND l)`
       (qspec_then `(idx,ty)` mp_tac) >> simp []) >>
  `!l. MEM l (CL_Expr_fvarLeaves ty) ==> CL_Expr_looseBVarsBounded 0 (SND l)`
    by metis_tac [] >>
  fs [CL_Model_CtxOkS_def] >>
  qpat_x_assum `!l. _ ==> FST l < d /\ _`
     (qspec_then `(idx,ty)` mp_tac) >> simp [CL_Expr_fvarLeaves_def] >> strip_tac >>
  qexists_tac `tya` >> simp [CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar] >>
  rpt strip_tac
  >- (fs [CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def] >>
      first_x_assum (qspec_then `(idx,ty)` mp_tac) >> simp []) >>
  first_x_assum (qspec_then `rho` drule) >> disch_then SUBST1_TAC >>
  fs [CL_Semantics_Sat_def] >>
  `((\j:num. rho ((d - (idx + 1)) + (j + 1))) =
    (\j:num. rho (d + j - idx)))` by
      (simp [FUN_EQ_THM] >> rpt gen_tac >> AP_TERM_TAC >> decide_tac) >>
  first_x_assum (qspecl_then [`d - (idx + 1)`, `Aa`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.Rules.Infer.const_sound  Model_Rules_InferSound.lean:209 *)
Theorem CL_Model_Rules_Infer_const_sound:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RulesInputs L env m phi ==>
  (!g d n us ci.
     CL_Env_findQ env n = SOME ci ==>
     LENGTH us = LENGTH ((CL_ConstantInfo_toConstantVal ci).levelParams) ==>
     CL_Model_Rules_InferSem L env m phi g d (CL_Expr_const n us)
       (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type))
Proof
  rpt strip_tac >> irule CL_Model_Rules_InferSemFull_toSem >> simp [] >>
  rw [CL_Model_Rules_InferSemFull_def] >>
  drule_all CL_Verify_denote_const >> strip_tac >> gvs [] >>
  fs [CL_Model_Rules_RulesInputs_def, CL_Model_ConstType_def] >>
  qpat_x_assum `!d n ci us. _` (qspecl_then [`d`,`n`,`ci`,`us`] mp_tac) >>
  simp [] >> strip_tac >>
  `CL_ConstWF env ci` by
    (fs [CL_Model_EnvModel_def, CL_EnvWF_def] >> metis_tac [CL_Env_findQ_mem]) >>
  fs [CL_ConstWF_def] >>
  simp [CL_Model_Rules_Frame_def, CL_Expr_looseBVarsBounded_instantiateLevelParams,
        CL_Model_Rules_LeavesSub_def] >>
  `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams
      (CL_ConstantInfo_toConstantVal ci).levelParams us
      (CL_ConstantInfo_toConstantVal ci).type)` by
    simp [CL_Expr_hasFvar_instantiateLevelParams] >>
  simp [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_LeavesBounded_of_not_hasFvar,
        CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  fs [CL_Model_EnvModel_def]
QED

(* Lean: ConLeche.Model.Rules.Infer.natLit_sound  Model_Rules_InferSound.lean:237 *)
Theorem CL_Model_Rules_Infer_natLit_sound:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RulesInputs L env m phi ==>
  (!g d n.
     CL_natLitSupported env ==>
     CL_Model_Rules_InferSem L env m phi g d (CL_Expr_lit (CL_Literal_natVal n))
       (CL_Expr_const CL_natName []))
Proof
  rpt strip_tac >> irule CL_Model_Rules_InferSemFull_toSem >> simp [] >>
  simp [CL_Model_Rules_InferSemFull_def, CL_Verify_denote_natLit,
        CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
  rpt (gen_tac ORELSE disch_tac) >> gvs [] >>
  Cases_on `CL_Env_findQ env CL_natName`
  >- fs [CL_natLitSupported_def, CL_natIndOk_def] >>
  `((CL_ConstantInfo_toConstantVal x):CL_ConstantVal).levelParams = []` by
    metis_tac [CL_Semantics_natName_levelParams_nil] >>
  qexists_tac `m CL_natName (CL_Level_substFn phi [] [])` >>
  conj_tac >- simp [CL_Verify_denote_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  fs [CL_Model_Rules_RulesInputs_def, CL_Model_NatHeads_def, CL_Model_EnvModel_def] >>
  qspecl_then [`L`, `rho`, `m CL_natZeroName (CL_Level_substFn phi [] [])`,
               `m CL_natSuccName (CL_Level_substFn phi [] [])`,
               `m CL_natName (CL_Level_substFn phi [] [])`]
    mp_tac CL_Semantics_natLit_factsAV >>
  simp [] >> disch_then (qspec_then `n` strip_assume_tac) >>
  simp [CL_Model_WellDenotedTy_def] >> metis_tac []
QED
