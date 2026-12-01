Theory CL3_Model_Inductives_GenRecFit1_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_CoreDefs CLT_Model_Rules_Inputs CLT_Term_Syntax CL_Model_CtxOkKit_1
  CL_Verify_Denote_Lemmas_1 CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_Name CL_Model_Rules_Sound_1
  CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_Model_Rules_Motive CLT3_Kernel_Env CL_SetTheory_Derive_TypeU_1
  CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Model_Env_Laws CLT_Semantics_Sat CLT_Term_Subst
  CLT_Kernel_Env CLT_SetTheory_Core CL_Verify_Subst_1 CL_Model_Rules_Sound_2 CLT_Model_Env_EnvModel
  CL_Model_Env_EnvModel_1 CL_Verify_Denote_Inst_3 CLT_Rules_Rel CL_Model_WellDenotedTransport_1
  CLT_Model_Currency CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CLT_Verify_InferLeaves CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Rules_Defs_1
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_TypeChecker_1 CL3_Model_Capstone_1
  CL3_Model_Inductives_GenRecPins_1 CL3_Model_Inductives_GenRecPins_2 CL3_Model_Inductives_GenRecPins_3
  CL3_Model_Inductives_GenRecPins_4 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_Rules_Bridge_1 CL3_Model_CtxOkKit_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Tiers_1
  CL3_Model_Tiers_2 CL3_Model_Tiers_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fit_global[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_Rules_RulesInputs L env m psi /\
  CL_inferTypeCore CL_CheckMode_verified F env FF D e = CL_Except_ok t /\
  CL_Model_Rules_Frame D e /\ CL_Model_CtxOk L env m psi D Delta e ==>
  ?ee tt. CL_Verify_denote m env psi D e = SOME ee /\
          CL_Verify_denote m env psi D t = SOME tt /\
          CL_Model_Rules_Frame D t /\ CL_Model_CtxOk L env m psi D Delta t /\
          CL_Model_Rules_GradedTy L Delta tt /\
          (!rho. CL_Semantics_Sat L Delta rho ==>
             L.Mem (CL_Semantics_interp L rho ee) (CL_Semantics_interp L rho tt))
Proof
  strip_tac >>
  `?ee. CL_Verify_denote m env psi D e = SOME ee`
    by (fs [CL_Model_Rules_Frame_def] >> metis_tac [CL_Model_acceptedReads_of]) >>
  `CL_Rules_Infer env CL_Rules_Grade_full D e t`
    by metis_tac [CL_Rules_inferTypeCore_bridge] >>
  `CL_Model_Rules_InferSemFull L env m psi D e t`
    by (simp [GSYM (CONJUNCT1 CL_Model_Rules_InferSem_def)] >>
        metis_tac [CL_Model_Rules_infer_sound]) >>
  drule_all CL_Model_Rules_InferSemFull_global >> strip_tac >>
  qexistsl_tac [`ee`, `ta`] >> simp [] >>
  fs [CL_Model_Rules_LeavesSub_def] >> metis_tac [CL_Model_CtxOk_of_subset]
QED

Theorem fit_compare[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_Rules_RulesInputs L env m psi /\ CL_Rules_DefEq env D e f /\
  CL_Model_Rules_Frame D e /\ CL_Model_Rules_Frame D f /\
  CL_Model_CtxOk L env m psi D Delta e /\ CL_Model_CtxOk L env m psi D Delta f /\
  CL_Verify_denote m env psi D e = SOME ee /\ CL_Verify_denote m env psi D f = SOME ff /\
  CL_Semantics_Sat L Delta rho /\ CL_Model_WellDenotedTy L rho ee /\
  CL_Model_WellDenotedTy L rho ff ==>
  CL_Semantics_interp L rho ee = CL_Semantics_interp L rho ff
Proof
  strip_tac >>
  `CL_Model_Rules_DefEqSem L env m psi D e f`
    by metis_tac [CL_Model_Rules_defeq_sound] >>
  fs [CL_Model_Rules_DefEqSem_def, CL_Model_WellDenotedTy_def] >>
  `CL_Model_CtxOkS L env m psi D Delta e /\ CL_Model_CtxOkS L env m psi D Delta f`
    by metis_tac [CL_Model_CtxOk_toS] >>
  `CL_Model_LeavesGr L env m psi D e rho /\ CL_Model_LeavesGr L env m psi D f rho`
    by metis_tac [CL_Model_CtxOk_leavesGr] >>
  metis_tac [CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.Model.teleFitPA_of_inferSpine  Model_Inductives_GenRecFit1.lean:76 *)
Theorem CL_Model_teleFitPA_of_inferSpine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (FF:num) (D:num) (Delta:CL_Term_Term list) (ass:CL_Expr list) (f:CL_Expr) (tf:CL_Expr) (t:CL_Expr).
          CL_inferTypeCore CL_CheckMode_verified F envC FF D (CL_Expr_mkAppN f ass) = CL_Except_ok t ==>
          CL_inferTypeCore CL_CheckMode_verified F envC FF D f = CL_Except_ok tf ==>
          IS_SOME (CL_Expr_stripPis (LENGTH ass) tf) ==>
          CL_Model_Rules_Frame D (CL_Expr_mkAppN f ass) ==>
          CL_Model_CtxOk L envC (FST mpC) psi D Delta (CL_Expr_mkAppN f ass) ==>
          (?(asT:CL_Term_Term list).
             CL_Verify_DenoteSpine (FST mpC) envC psi D ass asT /\
             (!(TT:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi D tf = SOME TT ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L Delta rho ==> (?(r:CL_Term_Term). CL_Model_TeleFitPA L rho TT asT r))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> ntac 4 gen_tac >>
  Induct >> simp [CL_Expr_mkAppN_def] >-
    (metis_tac [CL_Verify_DenoteSpine_nil, CL_Model_TeleFitPA_nil]) >>
  rpt strip_tac >>
  rename1 `CL_inferTypeCore _ F envC FF D (CL_Expr_mkAppN (CL_Expr_app f a) ass) = CL_Except_ok t` >>
  `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_app f a)) ==>
       MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN (CL_Expr_app f a) ass))`
    by metis_tac [CL_Model_fvarLeaves_mkAppN_head'] >>
  `CL_Model_CtxOk L envC (FST mpC) psi D Delta (CL_Expr_app f a)`
    by metis_tac [CL_Model_CtxOk_of_subset] >>
  `CL_Model_Rules_Frame D (CL_Expr_app f a)`
    by (fs [CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def] >>
        metis_tac [CL_Model_WScoped_mkAppN_head, CL_Model_looseBVarsBounded_mkAppN_head]) >>
  `CL_Model_Rules_Frame D f /\ CL_Model_Rules_Frame D a`
    by (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
            CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []) >>
  `CL_Model_CtxOk L envC (FST mpC) psi D Delta f /\
   CL_Model_CtxOk L envC (FST mpC) psi D Delta a`
    by (`(!l. MEM l (CL_Expr_fvarLeaves f) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_app f a))) /\
         (!l. MEM l (CL_Expr_fvarLeaves a) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_app f a)))`
          by simp [CL_Expr_fvarLeaves_def, MEM_APPEND] >>
        metis_tac [CL_Model_CtxOk_of_subset]) >>
  `?tfa. CL_inferTypeCore CL_CheckMode_verified F envC FF D (CL_Expr_app f a) = CL_Except_ok tfa`
    by metis_tac [CL_Model_inferTypeCore_mkAppN_fn_inv] >>
  qpat_assum `CL_inferTypeCore _ _ _ _ _ (CL_Expr_app f a) = _`
    (mp_tac o MATCH_MP CL_inferTypeCore_app_inv') >> strip_tac >>
  `?dom bd. tf = CL_Expr_forallE dom bd`
    by (Cases_on `tf` >> fs [CL_Expr_stripPis_def]) >>
  gvs [] >>
  `CL_Expr_forallE ty' body' = CL_Expr_forallE dom bd`
    by (qpat_x_assum `CL_whnf _ _ _ _ _ _ = _`
         (mp_tac o MATCH_MP CL_whnf_forallE_eq) >> simp []) >>
  gvs [] >>
  `CL_Model_Rules_RulesInputs L envC (FST mpC) psi`
    by metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Rules_DefEq envC D ta dom`
    by (mp_tac (Q.SPECL [`envC`, `FF`, `CL_argEager F a`] CL_Rules_bridgeAt) >>
        simp [CL_Rules_DefEqBridge_def] >> metis_tac []) >>
  `?fa Tf. CL_Verify_denote (FST mpC) envC psi D f = SOME fa /\
      CL_Verify_denote (FST mpC) envC psi D (CL_Expr_forallE dom bd) = SOME Tf /\
      CL_Model_Rules_Frame D (CL_Expr_forallE dom bd) /\
      CL_Model_CtxOk L envC (FST mpC) psi D Delta (CL_Expr_forallE dom bd) /\
      CL_Model_Rules_GradedTy L Delta Tf /\
      (!rho. CL_Semantics_Sat L Delta rho ==>
         L.Mem (CL_Semantics_interp L rho fa) (CL_Semantics_interp L rho Tf))`
    by (irule fit_global >> simp [] >> qexists_tac `FF` >> simp []) >>
  `?aa taT. CL_Verify_denote (FST mpC) envC psi D a = SOME aa /\
      CL_Verify_denote (FST mpC) envC psi D ta = SOME taT /\
      CL_Model_Rules_Frame D ta /\ CL_Model_CtxOk L envC (FST mpC) psi D Delta ta /\
      CL_Model_Rules_GradedTy L Delta taT /\
      (!rho. CL_Semantics_Sat L Delta rho ==>
         L.Mem (CL_Semantics_interp L rho aa) (CL_Semantics_interp L rho taT))`
    by (irule fit_global >> simp [] >> qexists_tac `FF` >> simp []) >>
  `?A B. CL_Verify_denote (FST mpC) envC psi D dom = SOME A /\
      CL_Verify_denote (FST mpC) envC psi (D + 1)
        (CL_Expr_instantiate1 bd (CL_Expr_fvar D dom) 0) = SOME B /\
      CL_Verify_denote (FST mpC) envC psi D (CL_Expr_forallE dom bd) = SOME (CL_Term_Term_pi A B)`
    by metis_tac [CL_Verify_denote_forallE_inv] >>
  gvs [] >>
  `CL_Model_Rules_Frame D dom`
    by (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
            CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []) >>
  `CL_Model_CtxOk L envC (FST mpC) psi D Delta dom`
    by (`!l. MEM l (CL_Expr_fvarLeaves dom) ==>
             MEM l (CL_Expr_fvarLeaves (CL_Expr_forallE dom bd))`
          by simp [CL_Expr_fvarLeaves_def, MEM_APPEND] >>
        metis_tac [CL_Model_CtxOk_of_subset]) >>
  `!rho. CL_Semantics_Sat L Delta rho ==>
      L.Mem (CL_Semantics_interp L rho aa) (CL_Semantics_interp L rho A)`
    by (rpt strip_tac >>
        `CL_Model_WellDenotedTy L rho (CL_Term_Term_pi A B) /\
         CL_Model_WellDenotedTy L rho taT`
          by metis_tac [CL_Model_Rules_GradedTy_def] >>
        `CL_Model_WellDenotedTy L rho A`
          by (qpat_x_assum `CL_Model_WellDenotedTy L rho (CL_Term_Term_pi A B)` mp_tac >>
              simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_pi] >> metis_tac []) >>
        `CL_Semantics_interp L rho taT = CL_Semantics_interp L rho A`
          by metis_tac [fit_compare] >>
        metis_tac []) >>
  `CL_Expr_fvarsBelow D bd /\ CL_Expr_WScoped D a /\ CL_Expr_looseBVarsBounded 0 a`
    by (fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def] >>
        metis_tac [CL_Expr_WScoped_fvarsBelow]) >>
  `CL_Verify_denote (FST mpC) envC psi D (CL_Expr_instantiate1 bd a 0) =
      SOME (CL_Term_Term_inst B aa 0)`
    by (mp_tac (Q.SPECL [`envC`, `psi`,
          `FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`]
          CL_Verify_denote_beta) >>
        impl_tac >- (rpt gen_tac >> irule (Q.ISPEC `(L:'V CL_SetTheory_ops)` CL_Model_EnvModel_acval_closed) >>
                     simp [] >> qexistsl_tac [`L`, `envC`] >> simp []) >>
        impl_tac >- (rpt gen_tac >> irule (Q.ISPEC `(L:'V CL_SetTheory_ops)` (GEN_ALL CL_Model_acval_inst_self)) >>
                     simp [] >> qexistsl_tac [`L`, `envC`] >> simp []) >>
        disch_then (qspecl_then [`D`, `dom`, `bd`, `a`, `aa`] mp_tac) >>
        simp []) >>
  `IS_SOME (CL_Expr_stripPis (LENGTH ass) (CL_Expr_instantiate1 bd a 0))`
    by (fs [CL_Expr_stripPis_def, IS_SOME_MAP] >>
        metis_tac [CL_Expr_stripPis_instantiate1_isSome]) >>
  qpat_x_assum `!ff tff tt. _`
    (qspecl_then [`CL_Expr_app f a`, `CL_Expr_instantiate1 bd a 0`, `t`] mp_tac) >>
  simp [] >> strip_tac >> qexists_tac `aa :: asT` >>
  simp [CL_Verify_DenoteSpine_cons] >> rpt strip_tac >> gvs [] >>
  qpat_x_assum `!rho. _ ==> ?r. CL_Model_TeleFitPA _ rho _ _ r`
    (qspec_then `rho` mp_tac) >> simp [] >>
  strip_tac >> qexists_tac `r` >> irule CL_Model_TeleFitPA_cons >> simp []
QED
