Theory CL_Model_Rules_InferSound_2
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
  CL_Model_Rules_InferSoundKit_4 CL_Model_Rules_InferSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Infer.strLit_sound  Model_Rules_InferSound.lean:282 *)
Theorem CL_Model_Rules_Infer_strLit_sound:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RulesInputs L env m phi ==>
  (!g d s.
     CL_strLitSupported env ==>
     CL_Model_Rules_InferSem L env m phi g d (CL_Expr_lit (CL_Literal_strVal s))
       (CL_Expr_const CL_stringName []))
Proof
  rw[CL_Model_Rules_RulesInputs_def] >>
  irule CL_Model_Rules_InferSemFull_toSem >>
  simp[CL_Model_Rules_InferSemFull_def, CL_Model_Rules_Frame_def,
       CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def,
       CL_Model_Rules_LeavesSub_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  qexists_tac `m CL_stringName (CL_Level_substFn phi [] [])` >>
  conj_tac
  >- (drule CL_strLitSupported_inv >> strip_tac >>
      mp_tac (Q.SPECL [`env`, `phi`, `m`, `d`, `CL_stringName`, `[]`, `ciS`]
        CL_Verify_denote_const) >> simp[]) >>
  simp[CL_Model_WellDenotedTy_def] >> gen_tac >> disch_tac >> disch_tac >>
  `!n psi r. CL_Semantics_WellDenoted L r (m n psi)` by
    fs[CL_Model_EnvModel_def] >>
  drule_all CL_Model_Rules_strLitFacts >> simp[]
QED

(* Lean: ConLeche.Model.Rules.Infer.forallE_sound  Model_Rules_InferSound.lean:305 *)
Theorem CL_Model_Rules_Infer_forallE_sound:
  CL_SetTheory L ==>
  CL_Model_EnvModel L env m ==>
  CL_Model_Rules_InferSem L env m phi g d ty s ==>
  CL_Model_Rules_RedSem L env m phi d s (CL_Expr_sort u) ==>
  (g = CL_Rules_Grade_io ==> CL_Rules_Red env d s (CL_Expr_sort u)) ==>
  CL_Model_Rules_InferSem L env m phi g (d + 1)
    (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) bs ==>
  CL_Model_Rules_RedSem L env m phi (d + 1) bs (CL_Expr_sort v) ==>
  (g = CL_Rules_Grade_io ==> CL_Rules_Red env (d + 1) bs (CL_Expr_sort v)) ==>
  CL_Model_Rules_InferSem L env m phi g d (CL_Expr_forallE ty body)
    (CL_Expr_sort (CL_Level_imax u v))
Proof
  rpt strip_tac >>
  irule CL_Model_Rules_InferSem_of_uniform >>
  simp[] >> rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs[] >>
  `CL_Model_Rules_Frame d ty /\
   CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    (fs[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def] >>
     `CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded body` by
       fs[CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def,
          listTheory.MEM_APPEND] >>
     metis_tac[CL_Semantics_frame_open2]) >>
  `CL_Model_CtxOkS L env m phi d Deltaa ty` by
    metis_tac[CL_Model_CtxOkS_forallE_ty] >>
  `CL_Model_CtxOkS L env m phi d Deltaa body` by
    metis_tac[CL_Model_CtxOkS_forallE_body] >>
  `CL_Model_CtxOkS L env m phi (d + 1) (ta::Deltaa)
     (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    metis_tac[CL_Model_CtxOkS_openS] >>
  simp[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
       CL_Expr_looseBVarsBounded_def, CL_Expr_fvarLeaves_def,
       CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def,
       CL_Verify_denote_sort] >>
  gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  `CL_Model_LeavesGr L env m phi d ty rho` by
    metis_tac[CL_Model_LeavesGr_forallE_ty] >>
  `CL_Model_LeavesGr L env m phi d body rho` by
    metis_tac[CL_Model_LeavesGr_forallE_body] >>
  `CL_Semantics_WellDenoted L rho ta /\
   L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univ L (CL_Level_eval phi u))` by
    (`g = CL_Rules_Grade_io ==> CL_Model_WellDenotedTy L rho ta` by
       metis_tac[CL_Semantics_WellDenoted_pi_dom] >>
     mp_tac (Q.INST [`g` |-> `g`, `d` |-> `d`, `e` |-> `ty`,
                     `s` |-> `s`, `u` |-> `u`] CL_Model_Rules_sortSem_of) >>
     simp[] >> metis_tac[]) >>
  `CL_Model_WellDenotedTy L rho ta` by
    (simp[CL_Model_WellDenotedTy_def] >> metis_tac[CL_SetTheory_IsTy_of_mem_univ]) >>
  `!x. L.Mem x (CL_Semantics_interp L rho ta) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) ba /\
       L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) ba)
             (CL_SetTheory_univ L (CL_Level_eval phi v))` by
    (gen_tac >> disch_tac >>
     `CL_Semantics_Sat L (ta::Deltaa) (CL_Semantics_cons x rho)` by
       metis_tac[CL_Semantics_Sat_cons] >>
     `CL_Model_LeavesGr L env m phi (d + 1)
        (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)
        (CL_Semantics_cons x rho)` by
       metis_tac[CL_Model_LeavesGr_open] >>
     `(g = CL_Rules_Grade_io ==>
       CL_Model_WellDenotedTy L (CL_Semantics_cons x rho) ba)` by
       (simp[CL_Model_WellDenotedTy_def] >>
        metis_tac[CL_Semantics_WellDenoted_pi_body,
                  CL_Semantics_WellDenoted_pi_fib]) >>
     mp_tac (Q.INST [`g` |-> `g`, `d` |-> `d + 1`,
                     `e` |-> `CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0`,
                     `s` |-> `bs`, `u` |-> `v`] CL_Model_Rules_sortSem_of) >>
     simp[] >> metis_tac[]) >>
  `CL_Model_WellDenotedTy L rho
     (CL_Term_Term_sort (CL_Level_eval phi (CL_Level_imax u v)))` by
    simp[CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
         CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
  mp_tac (Q.SPECL [`L`, `CL_Level_eval phi u`, `CL_Level_eval phi v`,
                   `rho`, `ta`, `ba`] CL_Semantics_sound_pi) >>
  simp[CL_Level_eval_def, CL_Term_imax_def] >> metis_tac[]
QED
