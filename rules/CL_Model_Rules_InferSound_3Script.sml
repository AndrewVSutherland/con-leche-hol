Theory CL_Model_Rules_InferSound_3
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
  CL_Model_Rules_InferSoundKit_4 CL_Model_Rules_InferSound_1 CL_Model_Rules_InferSound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Infer.lam_soundFull  Model_Rules_InferSound.lean:353 *)
Theorem CL_Model_Rules_Infer_lam_soundFull:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSemFull L env m phi d ty s ==>
  CL_Model_Rules_RedSem L env m phi d s (CL_Expr_sort u) ==>
  CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full (d + 1)
    (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) bt ==>
  CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d (CL_Expr_lam ty body)
    (CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0))
Proof
  ntac 5 disch_tac >>
  simp [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def] >>
  disch_tac >> rpt gen_tac >> ntac 2 disch_tac >>
  drule CL_Verify_denote_lam_inv >>
  disch_then (qx_choose_then `ta` (qx_choose_then `ba` strip_assume_tac)) >>
  qpat_x_assum `ea = CL_Term_Term_lam _ _` SUBST_ALL_TAC >>
  `CL_Expr_WScoped d ty /\ CL_Expr_WScoped d body /\
   CL_Expr_looseBVarsBounded 0 ty /\ CL_Expr_looseBVarsBounded 1 body /\
   CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded body` by
    (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
         CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
         CL_Expr_fvarLeaves_def] >> metis_tac []) >>
  `CL_Model_Rules_Frame d ty` by simp [CL_Model_Rules_Frame_def] >>
  `CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    (simp [CL_Model_Rules_Frame_def] >> metis_tac [CL_Semantics_frame_open2]) >>
  `CL_Model_CtxOkS L env m phi d Deltaa ty /\
   CL_Model_CtxOkS L env m phi d Deltaa body` by
    metis_tac [CL_Model_CtxOkS_lam_ty, CL_Model_CtxOkS_lam_body] >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa)
     (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    metis_tac [CL_Model_CtxOkS_openS] >>
  `?btA. CL_Model_Rules_Frame (d + 1) bt /\
         CL_Model_Rules_LeavesSub bt (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) /\
         CL_Verify_denote m env phi (d + 1) bt = SOME btA /\
         (!rho. CL_Semantics_Sat L (ta::Deltaa) rho ==>
                CL_Model_LeavesGr L env m phi (d + 1)
                  (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) rho ==>
                CL_Semantics_WellDenoted L rho ba /\ CL_Model_WellDenotedTy L rho btA /\
                L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho btA))` by
    (qpat_x_assum `CL_Model_Rules_InferSem _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`ta::Deltaa`, `ba`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >> metis_tac []) >>
  `!l. MEM l (CL_Expr_fvarLeaves bt) ==>
       MEM l (CL_Expr_fvarLeaves body) \/ l = (d,ty) \/ MEM l (CL_Expr_fvarLeaves ty)` by
    (rpt strip_tac >> fs [CL_Model_Rules_LeavesSub_def] >>
     qspecl_then [`CL_Expr_fvar d ty`, `body`, `0`, `l`]
       (mp_tac o REWRITE_RULE [CL_Expr_fvarLeaves_def, MEM])
       CL_Expr_fvarLeaves_instantiate1 >> metis_tac []) >>
  `CL_Expr_fvarConsistent d ty bt` by
    (irule CL_Expr_fvarConsistent_of_leafCond >> REWRITE_TAC [CL_Expr_LeafCond_def] >>
     gen_tac >> ntac 2 disch_tac >>
     `!l. MEM l (CL_Expr_fvarLeaves ty) ==> FST l <> d` by
       metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped, prim_recTheory.LESS_REFL] >>
     `!l. MEM l (CL_Expr_fvarLeaves body) ==> FST l <> d` by
       metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped, prim_recTheory.LESS_REFL] >>
     metis_tac [SND]) >>
  `CL_Expr_WScoped (d + 1) bt /\ CL_Expr_looseBVarsBounded 0 bt` by
    fs [CL_Model_Rules_Frame_def] >>
  `CL_Expr_instantiate1 (CL_Expr_abstract1 bt d 0) (CL_Expr_fvar d ty) 0 = bt` by
    metis_tac [CL_abstract1_instantiate1] >>
  `CL_Model_Rules_LeavesSub (CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0))
      (CL_Expr_lam ty body)` by
    (rw [CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
     metis_tac [CL_Expr_fvarLeaves_abstract1_ne, FST]) >>
  conj_tac >-
    (simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
     conj_tac >- metis_tac [CL_WScoped_abstract1] >>
     conj_tac >- metis_tac [CL_looseBVarsBounded_abstract1, DECIDE ``0 + 1 = 1``] >>
     fs [CL_Model_Rules_Frame_def, CL_Model_Rules_LeavesSub_def, CL_Expr_LeavesBounded_def] >>
     metis_tac []) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `CL_Term_Term_pi ta btA` >>
  simp [CL_Verify_denote_forallE] >> gen_tac >> ntac 2 disch_tac >>
  `CL_Model_LeavesGr L env m phi d ty rho /\ CL_Model_LeavesGr L env m phi d body rho` by
    metis_tac [CL_Model_LeavesGr_lam_ty, CL_Model_LeavesGr_lam_body] >>
  `CL_Model_WellDenotedTy L rho ta` by
    (simp [CL_Model_WellDenotedTy_def] >>
     `CL_Semantics_WellDenoted L rho ta /\
      L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univ L (CL_Level_eval phi u))` by
       metis_tac [SIMP_RULE (srw_ss ()) [CL_Model_Rules_InferSem_def]
         (Q.INST [`g` |-> `CL_Rules_Grade_full`] CL_Model_Rules_sortSem_of)] >>
     metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `!x. CL_Model_LeavesGr L env m phi (d + 1)
        (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) (CL_Semantics_cons x rho)` by
    metis_tac [CL_Model_LeavesGr_open] >>
  `!x. L.Mem x (CL_Semantics_interp L rho ta) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) ba /\
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) btA /\
       CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) btA) /\
       L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) ba)
             (CL_Semantics_interp L (CL_Semantics_cons x rho) btA)` by
    (rpt strip_tac >>
     `CL_Semantics_Sat L (ta::Deltaa) (CL_Semantics_cons x rho)` by
       metis_tac [CL_Semantics_Sat_cons] >>
     fs [CL_Model_WellDenotedTy_def] >> metis_tac []) >>
  fs [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_pi] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_lam ta ba) /\
   L.Mem (CL_Semantics_interp L rho (CL_Term_Term_lam ta ba))
         (CL_Semantics_interp L rho (CL_Term_Term_pi ta btA))` by
    metis_tac [CL_Semantics_sound_lam] >>
  simp [CL_Semantics_interp_def, CL_SetModel_IsTy_piV]
QED
