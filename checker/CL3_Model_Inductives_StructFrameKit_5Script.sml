Theory CL3_Model_Inductives_StructFrameKit_5
Ancestors
  list CLT_Prelude rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_ExprOps CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Model_Currency CLT_Verify_Shift CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CLT_Verify_InferLeaves CLT_SetTheory_Derive_Univ CLT_Kernel_Level CL_Kernel_ExprOps_1 CL_Verify_Shift_1
  CL_Verify_Leaves_1 CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CL_Model_OpenedCtx_2
  CL_Semantics_Tower_TowerKit_1 CL_Semantics_Sat_1 CL3_Kernel_TypeChecker_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Model_Claims_1
  CL3_Model_IndTele_1 CL3_Model_IndTowerRead_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Tiers_1 CL_Verify_Denote_IndFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ClaimsAt.inferRow  Model_Inductives_StructFrameKit.lean:664 *)
Theorem CL_Model_ClaimsAt_inferRow:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(FF:num).
          CL_Model_ClaimsAt L env m phi FF ==>
          (!(d:num) (e:CL_Expr) (t:CL_Expr) (Delta:CL_Term_Term list) (ea:CL_Term_Term).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             CL_Model_CtxOk L env m phi d Delta e ==>
             CL_Verify_denote m env phi d e = SOME ea ==>
             (?(ta:CL_Term_Term).
                CL_Verify_denote m env phi d t = SOME ta /\
                (!(rho:num -> 'V). CL_Semantics_Sat L Delta rho ==> CL_Semantics_WellDenoted L rho ea) /\
                (!(rho:num -> 'V). CL_Semantics_Sat L Delta rho ==> CL_Semantics_WellDenoted L rho ta) /\
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L Delta rho ==>
                   L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))))))
Proof
  rw [CL_Model_ClaimsAt_def, CL_Model_InferReads_def, CL_Model_InferClaim_def] >>
  ‘?ta. CL_Verify_denote m env phi d t = SOME ta’ by metis_tac [] >>
  qexists_tac ‘ta’ >> fs [CL_Model_WellDenotedTy_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.ClaimsAt.sortRow  Model_Inductives_StructFrameKit.lean:680 *)
Theorem CL_Model_ClaimsAt_sortRow:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(FF:num).
          CL_Model_ClaimsAt L env m phi FF ==>
          (!(d:num) (e:CL_Expr) (t:CL_Expr) (u:CL_Level) (Delta:CL_Term_Term list) (ea:CL_Term_Term).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_ensureSortCore CL_CheckMode_verified F env FF d t = CL_Except_ok u ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             CL_Model_CtxOk L env m phi d Delta e ==>
             CL_Verify_denote m env phi d e = SOME ea ==>
             (!(rho:num -> 'V).
                CL_Semantics_Sat L Delta rho ==>
                CL_Semantics_WellDenoted L rho ea /\
                L.Mem (CL_Semantics_interp L rho ea) (CL_SetTheory_univ L (CL_Level_eval phi u))))))
Proof
  rw [CL_Model_ClaimsAt_def, CL_Model_SortSemAt_def] >>
  drule_then assume_tac CL_ensureSortCore_inv >> metis_tac []
QED

(* Lean: ConLeche.Model.ClaimsAt.defEqRow  Model_Inductives_StructFrameKit.lean:693 *)
Theorem CL_Model_ClaimsAt_defEqRow:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(FF:num).
          CL_Model_ClaimsAt L env m phi FF ==>
          (!(d:num) (a:CL_Expr) (b:CL_Expr) (Delta:CL_Term_Term list) (aa:CL_Term_Term) (ba:CL_Term_Term).
             CL_isDefEqCore CL_CheckMode_verified F env FF d a b = CL_Except_ok T ==>
             CL_Expr_WScoped d a ==>
             CL_Expr_looseBVarsBounded 0 a ==>
             CL_Expr_LeavesBounded a ==>
             CL_Expr_WScoped d b ==>
             CL_Expr_looseBVarsBounded 0 b ==>
             CL_Expr_LeavesBounded b ==>
             CL_Model_CtxOk L env m phi d Delta a ==>
             CL_Model_CtxOk L env m phi d Delta b ==>
             CL_Verify_denote m env phi d a = SOME aa ==>
             CL_Verify_denote m env phi d b = SOME ba ==>
             (!(rho:num -> 'V). CL_Semantics_Sat L Delta rho ==> CL_Model_WellDenotedTy L rho aa) ==>
             (!(rho:num -> 'V). CL_Semantics_Sat L Delta rho ==> CL_Model_WellDenotedTy L rho ba) ==>
             (!(rho:num -> 'V).
                CL_Semantics_Sat L Delta rho ==> CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba))))
Proof
  rw [CL_Model_ClaimsAt_def, CL_Model_DefEqClaim_def, CL_Model_WellDenotedTy_def] >>
  irule CL_Model_eq_of_IsTy_of_ne_pt >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.Opened  Model_Inductives_StructFrameKit.lean:717 *)
Definition CL_Model_Opened_def:
  CL_Model_Opened (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (k:num)
    (e:CL_Expr)
    (fvs:CL_Expr list)
    (oo:CL_Expr)
    (Gamma:CL_Term_Term list)
    (R:CL_Term_Term) <=>
    LENGTH Gamma = k /\
    CL_Verify_denote m env phi k oo = SOME R /\
    (!(i:num) (x:CL_Expr).
       oEL i fvs = SOME x ==>
       CL_Verify_denote m env phi i (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm)) /\
    (!(i:num).
       i < k ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (DROP (k - i) Gamma) rho ==>
          CL_Model_WellDenotedTy L rho (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm))) /\
    (!(rho:num -> 'V). CL_Semantics_Sat L Gamma rho ==> CL_Semantics_WellDenoted L rho R) /\
    (!(i:num) (x:CL_Expr).
       oEL i fvs = SOME x ==>
       (?(ty:CL_Expr). x = CL_Expr_fvar i ty) /\
       CL_Expr_WScoped i (CL_Expr_fvarTypeD x) /\
       CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x) /\
       CL_Expr_LeavesBounded (CL_Expr_fvarTypeD x) /\
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs)) /\
    (CL_Expr_WScoped k oo /\
     CL_Expr_looseBVarsBounded 0 oo /\
     CL_Expr_LeavesBounded oo /\
     (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves oo) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs)) /\
    (!(i:num).
       i <= k ==>
       (!(x:CL_Expr).
          CL_Expr_WScoped i x ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
          CL_Model_CtxOk L env m phi i (DROP (k - i) Gamma) x))
End

(* The telescope reader and the scoping lemmas use different copies of fvarTypeD. *)
Triviality frameKit_fvarTypeD:
  !x. CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x
Proof
  Cases >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                 CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.opened_of  Model_Inductives_StructFrameKit.lean:753 *)
Theorem CL_Model_opened_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (k:num) (e:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
          CL_openPisAtFvars k e 0 = SOME (fvs, oo) ==>
          ~CL_Expr_hasFvar e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          (!(TT:CL_Term_Term).
             CL_Verify_denote m env phi 0 e = SOME TT ==>
             (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho TT) ==>
             (?(Gamma:CL_Term_Term list) (R:CL_Term_Term).
                CL_Model_PiTeleAV k TT Gamma R /\ CL_Model_Opened L env m phi k e fvs oo Gamma R))))
Proof
  rpt strip_tac >>
  qpat_assum ‘CL_openPisAtFvars k e 0 = SOME (fvs,oo)’
    (fn hop => drule_then (strip_assume_tac o SIMP_RULE (srw_ss ()) [frameKit_fvarTypeD])
      (MATCH_MP CL_Model_openPisAtFvars_denotePTele hop)) >>
  ‘LENGTH Gamma = k’ by drule_then ACCEPT_TAC CL_Model_PiTeleAV_length >>
  ‘CL_Expr_WScoped 0 e’ by (irule CL_Expr_WScoped_of_not_hasFvar >> simp []) >>
  drule_all CL_openPisAtFvars_WScoped >> simp [] >> strip_tac >>
  drule_all CL_Verify_openPisAtFvars_bounded >> simp [frameKit_fvarTypeD] >> strip_tac >>
  ‘CL_Expr_fvarLeaves e = []’ by
    drule_then ACCEPT_TAC CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
  ‘!l. (MEM l (CL_Expr_fvarLeaves oo) \/
         (?x. MEM x fvs /\ MEM l (CL_Expr_fvarLeaves x))) ==>
        MEM (CL_Expr_fvar (FST l) (SND l)) fvs’ by
     (drule CL_Verify_openPisAtFvars_leaves >> simp []) >>
  ‘!i x. oEL i fvs = SOME x ==> ?ty. x = CL_Expr_fvar i ty’ by
     (drule CL_openPisAtFvars_index >> simp []) >>
  ‘!i x. oEL i fvs = SOME x ==> CL_Expr_WScoped i (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x)’ by
     (drule_then (drule_then mp_tac) CL_openPisAtFvars_typeWScoped >>
      simp [frameKit_fvarTypeD]) >>
  ‘!i x. oEL i fvs = SOME x ==> MEM x fvs’ by
     (simp [oEL_EQ_EL] >> metis_tac [EL_MEM]) >>
  ‘!i x. oEL i fvs = SOME x ==>
     !l. MEM l (CL_Expr_fvarLeaves (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x)) ==>
        MEM (CL_Expr_fvar (FST l) (SND l)) fvs’ by
     (rpt (gen_tac ORELSE disch_tac) >>
      ‘MEM x fvs’ by
        (qpat_assum ‘!i x. oEL i fvs = SOME x ==> MEM x fvs’ (qspecl_then [‘i’, ‘x’] mp_tac) >> simp []) >>
      qpat_assum ‘!i x. oEL i fvs = SOME x ==> ?ty. _’
        (qspecl_then [‘i’, ‘x’] (drule_then strip_assume_tac)) >>
      qpat_assum ‘!l. (MEM l (CL_Expr_fvarLeaves oo) \/ _) ==> _’
        (qspec_then ‘l’ irule) >>
      disj2_tac >> qexists_tac ‘x’ >>
      gvs [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CL_Expr_fvarLeaves_def]) >>
  ‘!x. (!l. MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==>
       CL_Expr_LeavesBounded x’ by
     (rw [CL_Expr_LeavesBounded_def] >>
      ‘MEM (CL_Expr_fvar (FST l) (SND l)) fvs’ by
        (qpat_assum ‘!l. MEM l (CL_Expr_fvarLeaves x) ==> _’
           (qspec_then ‘l’ (drule_then ACCEPT_TAC))) >>
      qpat_x_assum ‘!x. MEM x fvs ==> CL_Expr_looseBVarsBounded 0 _’
        (qspec_then ‘CL_Expr_fvar (FST l) (SND l)’ mp_tac) >>
      simp [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]) >>
  drule_then (drule_then (qspec_then ‘[]’ mp_tac)) CL_Model_piTeleAV_graded >>
  simp [] >> strip_tac >>
  qexistsl_tac [‘Gamma’, ‘R’] >> simp [CL_Model_Opened_def, frameKit_fvarTypeD] >>
  rpt (gen_tac ORELSE disch_tac ORELSE conj_tac) >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (res_tac >> NO_TAC)
  >- (‘MEM x fvs’ by
        (qpat_assum ‘!i x. oEL i fvs = SOME x ==> MEM x fvs’
          (qspecl_then [‘i’, ‘x’] (drule_then ACCEPT_TAC))) >>
      qpat_assum ‘!x. MEM x fvs ==> CL_Expr_looseBVarsBounded 0 (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x)’
        (qspec_then ‘x’ (drule_then ACCEPT_TAC)))
  >- (qpat_assum ‘!x. (!l. MEM l (CL_Expr_fvarLeaves x) ==>
          MEM (CL_Expr_fvar (FST l) (SND l)) fvs) ==> CL_Expr_LeavesBounded x’ irule >>
      qpat_assum ‘!i x. oEL i fvs = SOME x ==>
          !l. MEM l (CL_Expr_fvarLeaves (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x)) ==>
              MEM (CL_Expr_fvar (FST l) (SND l)) fvs’
        (qspecl_then [‘i’, ‘x’] (drule_then ACCEPT_TAC)))
  >- (irule (SIMP_RULE (srw_ss ()) [frameKit_fvarTypeD] CL_Model_ctxOk_opened) >>
      simp [] >> qexistsl_tac [‘e’, ‘fvs’, ‘oo’] >> simp [])
QED

(* Lean: ConLeche.Model.PiTeleAV.unique  Model_Inductives_StructFrameKit.lean:844 *)
Theorem CL_Model_PiTeleAV_unique:
  !(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (Gamma':CL_Term_Term list) (R:CL_Term_Term) (R':CL_Term_Term).
    CL_Model_PiTeleAV k TT Gamma R ==> CL_Model_PiTeleAV k TT Gamma' R' ==> Gamma = Gamma' /\ R = R'
Proof
  ‘!k TT Gamma R. CL_Model_PiTeleAV k TT Gamma R ==>
     !Gamma' R'. CL_Model_PiTeleAV k TT Gamma' R' ==> Gamma = Gamma' /\ R = R'’ suffices_by metis_tac [] >>
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> conj_tac
  >- simp [Once CL_Model_PiTeleAV_cases] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_Model_PiTeleAV_succ_inv) >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.piTeleAV_of_stripPisAV  Model_Inductives_StructFrameKit.lean:859 *)
Theorem CL_Model_piTeleAV_of_stripPisAV:
  !(k:num) (TT:CL_Term_Term) (pps:CL_Term_Term list) (b:CL_Term_Term).
    CL_Semantics_stripPisAV k TT = SOME (pps, b) ==> CL_Model_PiTeleAV k TT (REVERSE pps) b
Proof
  Induct_on ‘k’
  >- simp [CL_Semantics_stripPisAV_def, CL_Model_PiTeleAV_nil] >>
  Cases_on ‘TT’ >> simp [CL_Semantics_stripPisAV_def, AllCaseEqs()] >>
  rpt strip_tac >> rename1 ‘CL_Semantics_stripPisAV k _ = SOME z’ >>
  PairCases_on ‘z’ >> gvs [] >>
  irule (REWRITE_RULE [GSYM ADD1] CL_Model_PiTeleAV_cons) >> metis_tac []
QED

(* Lean: ConLeche.Model.hereditaryWalk  Model_Inductives_StructFrameKit.lean:884 *)
Theorem CL_Model_hereditaryWalk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Q:(num -> 'V) -> CL_Term_Term list -> bool) (n:num) (Gamma:CL_Term_Term list) (pps:CL_Term_Term list).
       LENGTH Gamma = n ==>
       LENGTH pps = n ==>
       (!(i:num).
          i < n ==>
          (?(p:CL_Term_Term).
             oEL i pps = SOME p /\ p = CL_List_getD Gamma (n - 1 - i) CL_Term_instInhabitedTerm)) ==>
       (!(i:num).
          i < n ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (n - i) Gamma) rho ==>
             CL_Model_WellDenotedTy L rho (CL_List_getD Gamma (n - 1 - i) CL_Term_instInhabitedTerm))) ==>
       (!(rho:num -> 'V). CL_Semantics_Sat L Gamma rho ==> Q rho []) ==>
       (!(rho:num -> 'V) (d:CL_Term_Term) (ds:CL_Term_Term list).
          MEM d pps ==>
          CL_Model_WellDenotedTy L rho d ==>
          (!(a:'V). L.Mem a (CL_Semantics_interp L rho d) ==> Q (CL_Semantics_cons a rho) ds) ==>
          Q rho (d :: ds)) ==>
       (!(i:num).
          i <= n ==> (!(rho:num -> 'V). CL_Semantics_Sat L (DROP (n - i) Gamma) rho ==> Q rho (DROP i pps))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt (disch_then assume_tac) >>
  qsuff_tac ‘!remain i. n - i = remain ==> i <= n ==> !rho.
     CL_Semantics_Sat L (DROP (n - i) Gamma) rho ==> Q rho (DROP i pps)’
  >- (disch_then assume_tac >> gen_tac >>
      qpat_x_assum ‘!remain i. n - i = remain ==> _’ (qspecl_then [‘n - i’, ‘i’] mp_tac) >> simp []) >>
  Induct_on ‘remain’
  >- (rpt strip_tac >> ‘i = n’ by decide_tac >> gvs [] >> metis_tac [DROP_LENGTH_NIL]) >>
  rpt strip_tac >> ‘i < n’ by decide_tac >>
  ‘?p. oEL i pps = SOME p /\ p = CL_List_getD Gamma (n - 1 - i) CL_Term_instInhabitedTerm’
    by metis_tac [] >>
  ‘EL i pps = p’ by fs [oEL_EQ_EL] >>
  ‘MEM p pps’ by metis_tac [MEM_EL] >>
  ‘DROP i pps = p :: DROP (SUC i) pps’ by metis_tac [DROP_CONS_EL] >>
  pop_assum SUBST1_TAC >>
  ‘CL_Model_WellDenotedTy L rho p’ by metis_tac [] >>
  qpat_x_assum ‘!rho d ds. MEM d pps ==> _’
    (qspecl_then [‘rho’, ‘p’, ‘DROP (SUC i) pps’] irule) >>
  simp [] >> rpt strip_tac >>
  ‘n - SUC i = remain /\ SUC i <= n’ by decide_tac >>
  qpat_x_assum ‘!i. n - i = remain ==> _’ (qspec_then ‘SUC i’ irule) >>
  simp [] >>
  ‘n - SUC i = n - 1 - i /\ SUC (n - 1 - i) = n - i /\ n - 1 - i < LENGTH Gamma’ by decide_tac >>
  ‘EL (n - 1 - i) Gamma = p’ by fs [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  ‘DROP (n - SUC i) Gamma = p :: DROP (n - i) Gamma’ by metis_tac [DROP_CONS_EL] >>
  qpat_x_assum ‘n - SUC i = remain’ (SUBST1_TAC o GSYM) >>
  qpat_x_assum ‘DROP (n - SUC i) Gamma = _’ SUBST1_TAC >>
  irule CL_Semantics_Sat_cons >> fs []
QED

(* Lean: ConLeche.Model.fieldsFrom  Model_Inductives_StructFrameKit.lean:942 *)
Definition CL_Model_fieldsFrom_def:
  (CL_Model_fieldsFrom : CL_Term_Term list -> num -> num -> num -> num -> CL_Term_Term list)
    (Gamma:CL_Term_Term list)
    (k:num)
    (nP:num)
    (nF:num)
    (j:num) =
    MAP (\(t:num). CL_List_getD Gamma (k - 1 - (nP + j + t)) CL_Term_instInhabitedTerm)
      (COUNT_LIST (nF - j))
End

(* Lean: ConLeche.Model.fieldsFrom_succ  Model_Inductives_StructFrameKit.lean:947 *)
Theorem CL_Model_fieldsFrom_succ:
  !(Gamma:CL_Term_Term list) (k:num) (nP:num) (nF:num) (j:num).
    j < nF ==>
    CL_Model_fieldsFrom Gamma k nP nF j =
      CL_List_getD Gamma (k - 1 - (nP + j)) CL_Term_instInhabitedTerm ::
        CL_Model_fieldsFrom Gamma k nP nF (j + 1)
Proof
  rpt strip_tac >>
  ‘nF - j = SUC (nF - (j + 1))’ by decide_tac >>
  simp [CL_Model_fieldsFrom_def, COUNT_LIST_def, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM] >>
  gen_tac >> ‘SUC t + 1 = t + 2’ by decide_tac >> simp []
QED
