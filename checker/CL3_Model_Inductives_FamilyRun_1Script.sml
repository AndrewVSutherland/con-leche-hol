Theory CL3_Model_Inductives_FamilyRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CL_SetModel_Ops_2 CLT_Model_Rules_Inputs CLT_Term_Syntax CL_Verify_Abstract_1
  CL_Verify_Denote_Lemmas_1 CL_Verify_Leaves_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_ExprOps CLT_Semantics_WellDenoted CLT_Rules_Rel CL_Semantics_Sat_1 CL_Semantics_Interp_1 CLT_Model_Rules_Motive
  CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit CL_Model_Rules_Sound_2 CLT_Kernel_Level
  CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Semantics_Frame_1
  CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Model_CtxOkP_1 CL3_Verify_Rules_Refine_1 CL3_Model_Rules_Motive_1 CL3_Verify_Leaves_1
  CL3_Model_Inductives_NestPosOut_1 CL3_Model_Inductives_TypeStep_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleRed_read  Model_Inductives_FamilyRun.lean:50 *)
Theorem CL_Model_teleRed_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m phi ==>
          (!(i:num) (n:num) (e:CL_Expr) (bs:CL_Expr list) (s:CL_Level).
             CL_Rules_TeleRed env i n e bs s ==>
             CL_Model_Rules_Frame i e ==>
             (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
                CL_Model_CtxOkP L env m phi i Deltaa e ==>
                CL_Verify_denote m env phi i e = SOME ea ==>
                CL_Model_Rules_GradedTy L Deltaa ea ==>
                (?(ab:CL_Term_Term list).
                   CL_Verify_denote m env phi i (CL_closeTelescope bs i (CL_Expr_sort s)) =
                     SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval phi s))) /\
                   LENGTH ab = n /\
                   CL_Model_Rules_GradedTy L Deltaa
                     (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval phi s))) /\
                   (!(rho:num -> 'V).
                      CL_Semantics_Sat L Deltaa rho ==>
                      CL_Semantics_interp L rho ea =
                        CL_Semantics_interp L rho
                          (CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval phi s)))) /\
                   CL_Model_Rules_Frame i (CL_closeTelescope bs i (CL_Expr_sort s)) /\
                   CL_Model_Rules_LeavesSub (CL_closeTelescope bs i (CL_Expr_sort s)) e)))))
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  gen_tac >> qid_spec_tac `i` >> Induct_on `n` >>
  rpt gen_tac >> Cases_on `bs` >> simp [CL_Rules_TeleRed_def] >>
  rpt (gen_tac ORELSE (DISCH_THEN STRIP_ASSUME_TAC)) >>
  `CL_Model_CtxOk L env m phi i Deltaa e` by metis_tac [CL_Model_CtxOkP_toCtxOk]
  >- (
    `CL_Model_Rules_Frame i (CL_Expr_sort s) /\
     CL_Model_Rules_LeavesSub (CL_Expr_sort s) e /\
     ?wa. CL_Verify_denote m env phi i (CL_Expr_sort s) = SOME wa /\
          CL_Model_Rules_GradedTy L Deltaa wa /\
          !rho. CL_Semantics_Sat L Deltaa rho ==>
                CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa` by
      metis_tac [CL_Model_Rules_red_sound_ty] >>
    fs [CL_closeTelescope_def, CL_Semantics_mkPisAV_def, CL_Verify_denote_sort])
  >> rename1 `CL_Rules_Red env i e (CL_Expr_forallE dom body)`
  >> rename1 `CL_Rules_TeleRed env (i + 1) n _ bs s`
  >> `CL_Model_Rules_Frame i (CL_Expr_forallE dom body) /\
      CL_Model_Rules_LeavesSub (CL_Expr_forallE dom body) e /\
      ?wa. CL_Verify_denote m env phi i (CL_Expr_forallE dom body) = SOME wa /\
           CL_Model_Rules_GradedTy L Deltaa wa /\
           !rho. CL_Semantics_Sat L Deltaa rho ==>
                 CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa` by
    metis_tac [CL_Model_Rules_red_sound_ty]
  >> drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs []
  >> `CL_Model_Rules_GradedTy L Deltaa ta /\
      CL_Model_Rules_GradedTy L (ta :: Deltaa) ba` by (
    drule_then (qspecl_then [`Deltaa`,`ta`,`ba`] mp_tac) CL_Semantics_WellDenoted_hoist_piTy' >>
    fs [CL_Model_Rules_GradedTy_def, CL_Model_WellDenotedTy_def])
  >> `CL_Model_CtxOkP L env m phi i Deltaa (CL_Expr_forallE dom body)` by
     metis_tac [CL_Model_CtxOkP_of_subset, CL_Model_Rules_LeavesSub_def]
  >> `CL_Model_CtxOkP L env m phi (i + 1) (ta :: Deltaa)
        (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)` by
     metis_tac [CL_Model_CtxOkP_forallE_ty, CL_Model_CtxOkP_forallE_body,
                CL_Model_CtxOkP_openS, CL_Model_Rules_GradedTy_def]
  >> `CL_Model_Rules_Frame (i + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)` by (
    fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
     `CL_Expr_LeavesBounded dom /\ CL_Expr_LeavesBounded body` by
     fs [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
     metis_tac [CL_Semantics_frame_open2])
  >> qpat_x_assum `!i e bs s. _`
       (qspecl_then [`i + 1`,`CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0`,`bs`,`s`] mp_tac)
  >> simp [] >> disch_then (qspec_then `ta :: Deltaa` mp_tac) >> simp [] >> strip_tac
  >> qexists_tac `ta :: ab` >> simp [CL_closeTelescope_def, CL_Semantics_mkPisAV_def]
  >> rpt conj_tac
  >- (
    simp [CL_Verify_denote_forallE] >>
    `CL_Expr_looseBVarsBounded 0 (CL_closeTelescope bs (i + 1) (CL_Expr_sort s))` by
      fs [CL_Model_Rules_Frame_def] >>
    `CL_Expr_ErasedEq
       (CL_Expr_instantiate1 (CL_Expr_abstract1 (CL_closeTelescope bs (i + 1) (CL_Expr_sort s)) i 0)
          (CL_Expr_fvar i dom) 0)
       (CL_closeTelescope bs (i + 1) (CL_Expr_sort s))` by
      metis_tac [CL_Model_erasedEq_abstract1_instantiate1] >>
    drule (Q.SPECL [`m`,`env`,`phi`] CL_Verify_denote_erasedEq) >> simp [])
  >- ( irule CL_Model_gradedTy_pi_intro >> fs [CL_Model_Rules_Graded_def,
        CL_Model_Rules_GradedTy_def, CL_Model_WellDenotedTy_def])
  >- (
    rpt strip_tac >>
    simp [CL_Semantics_interp_pi] >> irule CL_SetModel_piV_congr >>
    simp [] >> rpt strip_tac >>
    qpat_x_assum `!r. CL_Semantics_Sat L (ta :: Deltaa) r ==>
                    CL_Semantics_interp L r ba = _`
      (qspec_then `CL_Semantics_cons x rho` match_mp_tac) >>
    irule CL_Semantics_Sat_cons >> simp [])
  >- (
    fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
    rpt conj_tac
    >- ( irule CL_WScoped_abstract1 >> simp [])
    >- ( mp_tac (Q.SPECL [`i`,`CL_closeTelescope bs (i + 1) (CL_Expr_sort s)`,`0`]
          CL_looseBVarsBounded_abstract1) >> simp [])
     >> fs [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
    rpt strip_tac >> metis_tac [CL_Expr_fvarLeaves_abstract1_lt])
  >> fs [CL_Model_Rules_LeavesSub_def, CL_Model_Rules_Frame_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  rpt strip_tac >- metis_tac [] >>
  `MEM l (CL_Expr_fvarLeaves (CL_closeTelescope bs (i + 1) (CL_Expr_sort s))) /\ FST l < i` by
    metis_tac [CL_Expr_fvarLeaves_abstract1_lt] >>
  `MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0))` by metis_tac [] >>
  drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >> strip_tac >> gvs [] >> metis_tac []
QED
