Theory CL3_Model_Inductives_TypeStep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Currency CLT_SetTheory_Derive_TypeU CL_SetModel_Ops_3
  CLT_Model_Rules_Motive CLT_SetModel_Ops CL_Semantics_Interp_1 CLT3_Kernel_Error CLT_Model_Rules_Inputs
  CLT_SetTheory_Derive_Pt CL_Model_CtxOkKit_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_Univ
  CL_Model_CtxOkKit_2 CL_Model_Rules_Sound_1 CL_SetTheory_Derive_Univ_1 CLT3_Kernel_Env
  CL_SetTheory_Derive_TypeU_1 CL_Verify_Denote_1 CLT_Kernel_Level CLT_Kernel_Env CLT_Model_Env_EnvModel
  CLT_Rules_Rel CLT_Verify_Denote CL3_Model_Rules_InferSoundKit_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_TypeChecker_1
  CL3_Verify_Rules_Bridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted.hoist_piTy'  Model_Inductives_TypeStep.lean:40 *)
Theorem CL_Semantics_WellDenoted_hoist_piTy':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Deltaa:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B)) ==>
       (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho A) /\
       (!(rho:num -> 'V). CL_Semantics_Sat L (A :: Deltaa) rho ==> CL_Model_WellDenotedTy L rho B))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  conj_tac >> rpt strip_tac
  >- (qpat_x_assum ‘!r. _ ==> CL_Semantics_WellDenoted L r (CL_Term_Term_pi A B)’
        (qspec_then ‘rho’ mp_tac) >>
      simp [CL_Semantics_WellDenoted_pi, CL_Model_WellDenotedTy_def]) >>
  ‘CL_Semantics_Sat L Deltaa (\j. rho (j + 1))’ by
    metis_tac [CL_Semantics_Sat_tail] >>
  ‘L.Mem (rho 0) (CL_Semantics_interp L (\j. rho (j + 1)) A)’ by
    (qpat_x_assum ‘CL_Semantics_Sat L (A :: Deltaa) rho’ mp_tac >>
     rewrite_tac [CL_Semantics_Sat_def] >>
     disch_then (qspecl_then [‘0’, ‘A’] mp_tac) >> simp [oEL_def]) >>
  ‘CL_Semantics_cons (rho 0) (\j. rho (j + 1)) = rho’ by
    (rw [FUN_EQ_THM] >> Cases_on ‘x’ >> simp [CL_Semantics_cons_def, ADD1]) >>
  qpat_x_assum ‘!r. _ ==> CL_Semantics_WellDenoted L r (CL_Term_Term_pi A B)’
    (qspec_then ‘\j. rho (j + 1)’ mp_tac) >>
  simp [CL_Semantics_WellDenoted_pi, CL_Model_WellDenotedTy_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.gradedTy_pi_intro  Model_Inductives_TypeStep.lean:56 *)
Theorem CL_Model_gradedTy_pi_intro:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term).
       CL_Model_Rules_Graded L Delta A ==>
       CL_Model_Rules_Graded L (A :: Delta) B ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==> CL_SetTheory_IsTy L (CL_Semantics_interp L rho A)) ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (A :: Delta) rho ==> CL_SetTheory_IsTy L (CL_Semantics_interp L rho B)) ==>
       CL_Model_Rules_GradedTy L Delta (CL_Term_Term_pi A B))
Proof
  rw [CL_Model_Rules_Graded_def, CL_Model_Rules_GradedTy_def,
      CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_pi,
      CL_Semantics_interp_pi, CL_SetModel_IsTy_piV] >>
  metis_tac [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.gradedTy_of_sort  Model_Inductives_TypeStep.lean:70 *)
Theorem CL_Model_gradedTy_of_sort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m phi ==>
          (!(FF:num) (d:num) (e:CL_Expr) (ty:CL_Expr) (u:CL_Level).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok ty ==>
             CL_ensureSortCore CL_CheckMode_verified F env FF d ty = CL_Except_ok u ==>
             CL_Model_Rules_Frame d e ==>
             (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
                CL_Model_CtxOk L env m phi d Deltaa e ==>
                CL_Verify_denote m env phi d e = SOME ea ==>
                CL_Model_Rules_GradedTy L Deltaa ea))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa e’ by
    metis_tac [CL_Model_CtxOk_toS] >>
  ‘CL_Rules_Infer env CL_Rules_Grade_full d e ty’ by
    metis_tac [CL_Rules_inferTypeCore_bridge] >>
  ‘CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d e ty’ by
    metis_tac [CL_Model_Rules_infer_sound] >>
  pop_assum (mp_tac o REWRITE_RULE
    [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def]) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [‘Deltaa’, ‘ea’] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- simp [] >> strip_tac >>
  rename1 ‘CL_Verify_denote m env phi d ty = SOME ta’ >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa ty’ by
    metis_tac [CL_Model_CtxOkS_of_subset, CL_Model_Rules_LeavesSub_def] >>
  ‘CL_Rules_Red env d ty (CL_Expr_sort u)’ by
    metis_tac [CL_Rules_whnf_bridge, CL_ensureSortCore_inv] >>
  ‘CL_Model_Rules_RedSem L env m phi d ty (CL_Expr_sort u)’ by
    metis_tac [CL_Model_Rules_red_sound] >>
  pop_assum (mp_tac o REWRITE_RULE [CL_Model_Rules_RedSem_def]) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [‘Deltaa’, ‘ta’] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- simp [] >>
  simp [CL_Verify_denote_sort] >> strip_tac >>
  rewrite_tac [CL_Model_Rules_GradedTy_def, CL_Model_WellDenotedTy_def] >>
  gen_tac >> disch_tac >>
  ‘CL_Model_LeavesGr L env m phi d e rho’ by
    metis_tac [CL_Model_CtxOk_leavesGr] >>
  ‘CL_Model_LeavesGr L env m phi d ty rho’ by
    metis_tac [CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  fs [CL_Model_WellDenotedTy_def] >>
  ‘CL_SetTheory_IsTy L (CL_Semantics_interp L rho ta)’ by metis_tac [] >>
  ‘CL_Semantics_interp L rho ta <> CL_SetTheory_pt L’ by
    metis_tac [CL_SetTheory_IsTy_ne_pt] >>
  ‘CL_Semantics_interp L rho ta = CL_SetTheory_univ L (CL_Level_eval phi u)’ by
    metis_tac [CL_Semantics_interp_sort] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
