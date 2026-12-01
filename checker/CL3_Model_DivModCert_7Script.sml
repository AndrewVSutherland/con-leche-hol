Theory CL3_Model_DivModCert_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Semantics_Interp_1 CLT3_Kernel_Error
  CL_Verify_Shift_1 CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1
  CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_SetTheory_Derive_Pt_1 CL3_Model_DivModCert_1
  CL3_Model_DivModCert_2 CL3_Model_DivModCert_3 CL3_Model_DivModCert_4 CL3_Model_DivModCert_5
  CL3_Model_DivModCert_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.dmStmtEq  Model_DivModCert.lean:828 *)
Theorem CL_Model_dmStmtEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          CL_Model_EqLaw L env (FST mp) ==>
          (!(d:num) (e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             (?(ea:CL_Term_Term). CL_Verify_denote (FST mp) env psi d e = SOME ea)) ==>
          CL_Model_InferReads L env (FST mp) psi FF ==>
          CL_Model_InferClaim L env (FST mp) psi FF ==>
          CL_Model_DefEqClaim L env (FST mp) psi FF ==>
          (!(hyps:CL_Expr list) (lhs:CL_Expr) (rhs:CL_Expr) (proof:CL_Expr).
             CL_CertRunFacts CL_CheckMode_verified env FF c value'
               (hyps,
                CL_Expr_app
                  (CL_Expr_app
                     (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                        (CL_Expr_const CL_natName []))
                     lhs)
                  rhs)
               proof ==>
             CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) lhs ==>
             CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) rhs ==>
             (!(Deltaa:CL_Term_Term list).
                LENGTH Deltaa = 4 ==>
                CL_List_getD Deltaa 3 CL_Term_instInhabitedTerm = FST mp CL_natName psi ==>
                CL_List_getD Deltaa 2 CL_Term_instInhabitedTerm = FST mp CL_natName psi ==>
                CL_Expr_WScoped 4
                  (CL_divModCertApplied (CL_Expr_substConstAll c value' proof)
                     (MAP (CL_Expr_substConst0 c value') hyps)) ==>
                CL_Expr_looseBVarsBounded 0
                  (CL_divModCertApplied (CL_Expr_substConstAll c value' proof)
                     (MAP (CL_Expr_substConst0 c value') hyps)) ==>
                CL_Expr_LeavesBounded
                  (CL_divModCertApplied (CL_Expr_substConstAll c value' proof)
                     (MAP (CL_Expr_substConst0 c value') hyps)) ==>
                CL_Model_CtxOk L env (FST mp) psi 4 Deltaa
                  (CL_divModCertApplied (CL_Expr_substConstAll c value' proof)
                     (MAP (CL_Expr_substConst0 c value') hyps)) ==>
                (!(rho4:num -> 'V).
                   CL_Semantics_Sat L Deltaa rho4 ==>
                   CL_Semantics_dmEvalV L
                     (\(n:CL_Name). CL_Semantics_interp L rho4 (CL_Model_dmLeaf L env (FST mp) c A psi n))
                     (rho4 3)
                     (rho4 2)
                     lhs =
                     CL_Semantics_dmEvalV L
                       (\(n:CL_Name). CL_Semantics_interp L rho4 (CL_Model_dmLeaf L env (FST mp) c A psi n))
                       (rho4 3)
                       (rho4 2)
                       rhs)))))
Proof
  rpt strip_tac >>
  qabbrev_tac `m = FST mp` >>
  qabbrev_tac `natT = m CL_natName psi` >>
  qabbrev_tac `natS = CL_Semantics_interp L rho4 natT` >>
  qabbrev_tac `leaf = CL_Model_dmLeaf L env m c A psi` >>
  qabbrev_tac `bins = CL_Model_dmBinNames c` >>
  qabbrev_tac `uns = CL_Model_dmUnNames c` >>
  `!rho. CL_Semantics_interp L rho natT = natS` by
    (unabbrev_all_tac >>
     metis_tac [CL_Model_acval_interp_closed]) >>
  `!n. MEM n (CL_natZeroName :: (bins ++ uns)) ==> !d.
    CL_Verify_denote m env psi d (CL_Expr_substConst0 c value' (CL_Expr_const n [])) =
      SOME (leaf n)` by
    (rpt strip_tac >> unabbrev_all_tac >>
     metis_tac [CL_Model_DmFrame_read, CL_Model_mem_dmHeadNames]) >>
  `CL_Verify_denote m env psi 4 (CL_Expr_substConst0 c value' (CL_Expr_const CL_natName [])) =
      SOME natT` by
    (`MEM CL_natName (CL_Model_dmHeadNames c)` by simp [CL_Model_dmHeadNames_def] >>
     unabbrev_all_tac >> metis_tac [CL_Model_DmFrame_read, CL_Model_DmFrame_natLeaf]) >>
  `!rho. CL_Semantics_Sat L Deltaa rho ==> L.Mem (rho 3) natS /\ L.Mem (rho 2) natS` by
    (rpt gen_tac >> disch_tac >>
     map_every qunabbrev_tac [`natS`, `natT`, `m`] >>
     metis_tac [CL_Model_dmSat_slots]) >>
  `!n rho. CL_Semantics_WellDenoted L rho (leaf n)` by
    (qpat_x_assum `CL_Model_DmFrame _ _ _ _ _ _ _` mp_tac >>
     qunabbrev_tac `leaf` >> simp [CL_Model_DmFrame_def]) >>
  `!n. MEM n bins ==> !rho. CL_Model_DmBinV L natS natS (CL_Semantics_interp L rho (leaf n))` by
    (qpat_x_assum `CL_Model_DmFrame _ _ _ _ _ _ _` mp_tac >>
     map_every qunabbrev_tac [`bins`, `leaf`, `natT`] >> simp [CL_Model_DmFrame_def]) >>
  `!n. MEM n uns ==> !rho. CL_Model_DmUnV L natS natS (CL_Semantics_interp L rho (leaf n))` by
    (qpat_x_assum `CL_Model_DmFrame _ _ _ _ _ _ _` mp_tac >>
     map_every qunabbrev_tac [`uns`, `leaf`, `natT`] >> simp [CL_Model_DmFrame_def]) >>
  `!rho. L.Mem (CL_Semantics_interp L rho (leaf CL_natZeroName)) natS` by
    (qpat_x_assum `CL_Model_DmFrame _ _ _ _ _ _ _` mp_tac >>
     map_every qunabbrev_tac [`leaf`, `natT`] >> simp [CL_Model_DmFrame_def]) >>
  `CL_Verify_EqStored env /\ ~CL_Expr_hasFvar value' /\ CL_Expr_looseBVarsBounded 0 value' /\
    L.Mem natS (CL_SetTheory_univ L 1)` by
    (qpat_x_assum `CL_Model_DmFrame _ _ _ _ _ _ _` mp_tac >>
     map_every qunabbrev_tac [`natS`, `natT`] >>
     simp [CL_Model_DmFrame_def]) >>
  `!e. CL_Model_dmNatFrag bins uns e ==>
    ?ea. CL_Verify_denote m env psi 4 (CL_Expr_substConst0 c value' e) = SOME ea /\
      !rho. L.Mem (rho 3) natS ==> L.Mem (rho 2) natS ==>
        CL_Semantics_WellDenoted L rho ea /\
        L.Mem (CL_Semantics_interp L rho ea) natS /\
        CL_Semantics_interp L rho ea =
          CL_Semantics_dmEvalV L (\n. CL_Semantics_interp L rho (leaf n)) (rho 3) (rho 2) e` by
    (qspecl_then [`L`] mp_tac CL_Model_dmNatFrag_graded >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`psi`, `c`, `A`, `value'`, `bins`, `uns`, `4`, `natS`] mp_tac) >>
     (* Restore the head function without unfolding the rest of the frame. *)
     qunabbrev_tac `leaf` >> fs [CL_Model_dmLeaf_def] >>
     (impl_tac >- first_assum ACCEPT_TAC) >> simp []) >>
  qpat_x_assum `!e. CL_Model_dmNatFrag _ _ e ==> _`
    (fn th =>
      mp_tac (Q.SPEC `lhs` th) >> (impl_tac >- (first_assum ACCEPT_TAC)) >>
      disch_then (qx_choose_then `lhsa` strip_assume_tac) >>
      mp_tac (Q.SPEC `rhs` th) >> (impl_tac >- (first_assum ACCEPT_TAC)) >>
      disch_then (qx_choose_then `rhsa` strip_assume_tac)) >>
  qabbrev_tac `eqE = CL_Expr_app
    (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
      (CL_Expr_const CL_natName [])) lhs) rhs` >>
  qabbrev_tac `eqPsi = CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero]` >>
  qabbrev_tac `eqT = CL_Term_Term_app
    (CL_Term_Term_app (CL_Term_Term_app (m CL_eqName eqPsi) natT) lhsa) rhsa` >>
  `CL_Verify_denote m env psi 4 (CL_Expr_substConst0 c value' eqE) = SOME eqT` by
    (map_every qunabbrev_tac [`eqT`, `eqE`, `eqPsi`] >>
     irule CL_Model_denote_eqSpine >> simp []) >>
  `!rho. CL_Semantics_Sat L Deltaa rho ==>
    CL_Semantics_WellDenoted L rho lhsa /\ CL_Semantics_WellDenoted L rho rhsa /\
    L.Mem (CL_Semantics_interp L rho lhsa) natS /\ L.Mem (CL_Semantics_interp L rho rhsa) natS` by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum `!rho. CL_Semantics_Sat _ _ rho ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `!r. _ ==> _ ==> CL_Semantics_WellDenoted _ r lhsa /\ _`
       (qspec_then `rho` mp_tac) >>
     qpat_assum `!r. _ ==> _ ==> CL_Semantics_WellDenoted _ r rhsa /\ _`
       (qspec_then `rho` mp_tac) >> simp []) >>
  `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho eqT` by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum `!rho. CL_Semantics_Sat _ _ rho ==> CL_Semantics_WellDenoted _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     `CL_Semantics_WellDenoted L rho natT` by
       (map_every qunabbrev_tac [`natT`, `m`] >> fs [CL_Model_EnvModel_def]) >>
     `eqPsi (CL_Verify_eqLp env) = 1` by
       (qunabbrev_tac `eqPsi` >> simp [CL_Model_eqSubst_uN]) >>
     qspecl_then [`L`] mp_tac CL_Model_EqLaw_at >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >>
     rpt (impl_tac >- (first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `eqPsi` (mp_tac o CONJUNCT2)) >>
     disch_then (qspecl_then [`rho`, `natT`, `lhsa`, `rhsa`] mp_tac) >>
     qpat_assum `!rho. CL_Semantics_interp L rho natT = natS`
       (fn th => PURE_REWRITE_TAC [th]) >>
     rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (simp [] >> NO_TAC))) >>
     qunabbrev_tac `eqT` >>
     rw [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_def]) >>
  `CL_Semantics_dmLeavesOk lhs /\ CL_Expr_looseBVarsBounded 0 lhs /\ CL_Expr_WScoped 4 lhs` by
    (qpat_x_assum `CL_Model_dmNatFrag _ _ lhs` (mp_tac o MATCH_MP CL_Model_dmNatFrag_syntax) >> simp []) >>
  `CL_Semantics_dmLeavesOk rhs /\ CL_Expr_looseBVarsBounded 0 rhs /\ CL_Expr_WScoped 4 rhs` by
    (qpat_x_assum `CL_Model_dmNatFrag _ _ rhs` (mp_tac o MATCH_MP CL_Model_dmNatFrag_syntax) >> simp []) >>
  `CL_Semantics_dmLeavesOk eqE` by
    (qunabbrev_tac `eqE` >> fs [CL_Semantics_dmLeavesOk_def, CL_Expr_fvarLeaves_def, EVERY_APPEND]) >>
  `CL_Expr_WScoped 4 (CL_Expr_substConst0 c value' eqE)` by
    (irule CL_Model_wscoped_substConst0 >> qunabbrev_tac `eqE` >>
     simp [CL_Expr_WScoped_def] >>
     rpt (irule CL_Semantics_dmApp_wscoped >> simp [CL_Expr_WScoped_def])) >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_substConst0 c value' eqE)` by
    (irule CL_Semantics_looseBVarsBounded_substConst0 >> qunabbrev_tac `eqE` >>
     simp [CL_Expr_looseBVarsBounded_def]) >>
  `CL_Expr_LeavesBounded (CL_Expr_substConst0 c value' eqE)` by
    (irule CL_Semantics_dmLeavesOk_leavesBounded >>
     irule CL_Semantics_dmLeavesOk_substConst0 >> simp []) >>
  `CL_Model_CtxOk L env m psi 4 Deltaa (CL_Expr_substConst0 c value' eqE)` by
    (qunabbrev_tac `m` >> metis_tac [CL_Model_dmCtxOk_natLeaves]) >>
  `?w. L.Mem w (CL_Semantics_interp L rho4 eqT)` by
    (qunabbrev_tac `m` >>
     qspecl_then [`L`] mp_tac CL_Model_certValue >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`env`, `FF`, `mp`] mp_tac) >>
     (impl_tac >- simp []) >>
     disch_then (qspec_then `psi` mp_tac) >>
     rpt (impl_tac >- (first_assum ACCEPT_TAC)) >>
     disch_then (qspecl_then [`c`, `value'`, `(hyps, eqE)`, `proof`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `Deltaa` mp_tac) >>
     PURE_REWRITE_TAC [FST, SND] >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `eqT` mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `rho4` mp_tac) >> simp []) >>
  `CL_Semantics_interp L rho4 eqT =
     CL_SetTheory_eqv L (CL_Semantics_interp L rho4 lhsa) (CL_Semantics_interp L rho4 rhsa)` by
    (qpat_x_assum `!rho. CL_Semantics_Sat _ _ rho ==> CL_Semantics_WellDenoted _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     `eqPsi (CL_Verify_eqLp env) = 1` by
       (qunabbrev_tac `eqPsi` >> simp [CL_Model_eqSubst_uN]) >>
     qspecl_then [`L`] mp_tac CL_Model_EqLaw_at >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >>
     rpt (impl_tac >- (first_assum ACCEPT_TAC)) >>
     disch_then (qspec_then `eqPsi` (mp_tac o CONJUNCT1)) >>
     disch_then (qspecl_then [`rho4`, `natS`, `CL_Semantics_interp L rho4 lhsa`,
       `CL_Semantics_interp L rho4 rhsa`] mp_tac) >>
     qunabbrev_tac `eqT` >> simp [CL_Semantics_interp_def]) >>
  `CL_Semantics_interp L rho4 lhsa = CL_Semantics_interp L rho4 rhsa` by
    metis_tac [CL_SetTheory_eq_of_mem_eqv] >>
  metis_tac []
QED
