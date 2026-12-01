Theory CL_Model_Rules_Sound_2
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
  CL_Model_Rules_IotaSound_4 CL_Model_Rules_Sound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.certsF_sound  Model_Rules_Sound.lean:288 *)
Theorem CL_Model_Rules_certsF_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d ty args. CL_Rules_CertsF env d ty args ==> CL_Model_Rules_CertsFSem L env m phi d ty args)))
Proof
  rpt strip_tac >>
  `!d e t. CL_Rules_Infer env CL_Rules_Grade_full d e t ==>
            CL_Model_Rules_InferSemFull L env m phi d e t` by
    metis_tac[CL_Model_Rules_infer_sound, CL_Model_Rules_InferSem_def] >>
  `!d a b. CL_Rules_DefEq env d a b ==> CL_Model_Rules_DefEqSem L env m phi d a b` by
    metis_tac[CL_Model_Rules_defeq_sound] >>
  qpat_x_assum `CL_Rules_CertsF env d ty args` mp_tac >>
  qid_spec_tac `ty` >> qid_spec_tac `args` >> Induct >>
  rpt gen_tac >> disch_tac
  >- metis_tac[CL_Model_Rules_CertsF_nil_sound] >>
  qpat_x_assum `CL_Rules_CertsF _ _ _ (_ :: _)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once (List.nth (CONJUNCTS (SPEC_ALL CL_Rules_Red_cases),12))]) >>
  metis_tac[CL_Model_Rules_CertsF_cert_sound]
QED

(* Lean: ConLeche.Model.Rules.defEqList_sound  Model_Rules_Sound.lean:296 *)
Theorem CL_Model_Rules_defEqList_sound:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d ass bs. CL_Rules_DefEqList env d ass bs ==> CL_Model_Rules_DefEqListSem L env m phi d ass bs)))
Proof
  rpt strip_tac >>
  `!d a b. CL_Rules_DefEq env d a b ==> CL_Model_Rules_DefEqSem L env m phi d a b` by
    metis_tac[CL_Model_Rules_defeq_sound] >>
  qpat_x_assum `CL_Rules_DefEqList env d ass bs` mp_tac >>
  qid_spec_tac `bs` >> qid_spec_tac `ass` >> Induct >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `CL_Rules_DefEqList _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once (List.nth (CONJUNCTS (SPEC_ALL CL_Rules_Red_cases),13))])
  >- metis_tac[CL_Model_Rules_DefEqList_nil_sound] >>
  metis_tac[CL_Model_Rules_DefEqList_cons_sound]
QED

(* Lean: ConLeche.Model.Rules.InferSemFull.global  Model_Rules_Sound.lean:307 *)
Theorem CL_Model_Rules_InferSemFull_global:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi d e t.
        CL_Model_Rules_InferSemFull L env m phi d e t ==>
        CL_Model_Rules_Frame d e ==>
        (!Deltaa ea.
           CL_Model_CtxOk L env m phi d Deltaa e ==>
           CL_Verify_denote m env phi d e = SOME ea ==>
           CL_Model_Rules_Frame d t /\
           CL_Model_Rules_LeavesSub t e /\
           (?ta.
              CL_Verify_denote m env phi d t = SOME ta /\
              CL_Model_Rules_Graded L Deltaa ea /\
              CL_Model_Rules_GradedTy L Deltaa ta /\
              (!rho.
                 CL_Semantics_Sat L Deltaa rho ==>
                 L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_CtxOkS L env m phi d Deltaa e` by metis_tac[CL_Model_CtxOk_toS] >>
  `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d e rho` by
    metis_tac[CL_Model_CtxOk_leavesGr] >>
  qpat_x_assum `CL_Model_Rules_InferSemFull _ _ _ _ _ _ _`
    (fn sem =>
       qpat_assum `CL_Model_Rules_Frame d e` (fn hf =>
       qpat_assum `CL_Model_CtxOkS L env m phi d Deltaa e` (fn hc =>
       qpat_assum `CL_Verify_denote m env phi d e = SOME ea` (fn hd =>
         let
           val at_ctx = Q.SPECL [`Deltaa`, `ea`]
             (MATCH_MP (REWRITE_RULE [CL_Model_Rules_InferSemFull_def] sem) hf)
         in
           strip_assume_tac (MATCH_MP (MATCH_MP at_ctx hc) hd)
         end)))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `ta` >> simp[CL_Model_Rules_Graded_def, CL_Model_Rules_GradedTy_def] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.red_sound_ty  Model_Rules_Sound.lean:321 *)
Theorem CL_Model_Rules_red_sound_ty:
!L.
  CL_SetTheory L ==>
  (!env m.
     CL_Model_EnvModel L env m ==>
     (!phi.
        CL_Model_Rules_RulesInputs L env m phi ==>
        (!d e e'.
           CL_Rules_Red env d e e' ==>
           CL_Model_Rules_Frame d e ==>
           (!Deltaa ea.
              CL_Model_CtxOk L env m phi d Deltaa e ==>
              CL_Verify_denote m env phi d e = SOME ea ==>
              CL_Model_Rules_GradedTy L Deltaa ea ==>
              CL_Model_Rules_Frame d e' /\
              CL_Model_Rules_LeavesSub e' e /\
              (?ea'.
                 CL_Verify_denote m env phi d e' = SOME ea' /\
                 CL_Model_Rules_GradedTy L Deltaa ea' /\
                 (!rho.
                    CL_Semantics_Sat L Deltaa rho ==>
                    CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea'))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_Rules_RedSem L env m phi d e e'` by metis_tac[CL_Model_Rules_red_sound] >>
  `CL_Model_CtxOkS L env m phi d Deltaa e` by metis_tac[CL_Model_CtxOk_toS] >>
  `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_LeavesGr L env m phi d e rho` by
    metis_tac[CL_Model_CtxOk_leavesGr] >>
  qpat_x_assum `CL_Model_Rules_RedSem _ _ _ _ _ _ _`
    (fn sem =>
       qpat_assum `CL_Model_Rules_Frame d e` (fn hf =>
       qpat_assum `CL_Model_CtxOkS L env m phi d Deltaa e` (fn hc =>
       qpat_assum `CL_Verify_denote m env phi d e = SOME ea` (fn hd =>
         let
           val at_ctx = Q.SPECL [`Deltaa`, `ea`]
             (MATCH_MP (REWRITE_RULE [CL_Model_Rules_RedSem_def] sem) hf)
         in
           strip_assume_tac (MATCH_MP (MATCH_MP at_ctx hc) hd)
         end)))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `ea'` >>
  fs[CL_Model_Rules_GradedTy_def, CL_Model_WellDenotedTy_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[CL_SetTheory_IsTy_ne_pt]
QED
