Theory CL3_Model_Harvest_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT3_Kernel_Error
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CL_Semantics_WellDenoted_1 CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Level CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CL_Semantics_Sat_1 CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Model_Env_Laws CLT_Semantics_Sat CLT_Verify_Denote_VClosed
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF CL_SetTheory_Derive_Pt_2
  CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_EnvGuards_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_Interp_1
  CL3_Model_Capstone_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4
  CL3_Model_RecRulesCons_5 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1
  CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Rules_Recompose_1 CL3_Semantics_DeclRun_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Reading_Levels_1 CL3_Model_CtxOkKit_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Harvest_1 CL3_Model_Harvest_2 CL3_Model_Harvest_3 CL3_Model_Harvest_4
  CL3_Model_Harvest_5 CL3_Verify_Extend_Sibs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The proof fields of Lean's coreCons are separate from its HOL valuation. *)
Theorem harvest_coreCons_ok:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c) = NONE /\ CL_Model_ConsHead env c a /\
  (!psi1 psi2. (!p. MEM p (CL_ConstantInfo_toConstantVal c).levelParams ==>
                    psi1 p = psi2 p) ==> a psi1 = a psi2) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (a psi)) ==>
  CL_Model_EnvModel L <|consts := c :: env.consts; tables := env.tables|>
    (CL_Model_coreCons L env m c a)
Proof
  simp [CL_Model_EnvModel_def, CL_Model_coreCons_def, CL_Model_ConsHead_def] >>
  strip_tac >> rpt conj_tac
  >- (rpt gen_tac >> Cases_on `n = CL_ConstantInfo_name c` >>
      gvs [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne])
  >- (irule CL_Model_basisPinnedTT_consFresh >>
      simp [CL_Verify_acvalWith_self] >> qexists_tac `m` >>
      simp [CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self] >> metis_tac [])
  >- metis_tac [CL_Verify_ProjOkT_cons]
  >- (mp_tac (Q.SPECL [`env`, `c`] CL_RecCtorsStored_cons) >> simp [])
  >- (mp_tac (Q.SPECL [`m`, `env`, `c`, `a`] CL_Verify_acvalWith_params) >> simp [])
  >- (irule CL_Model_acvalWith_wellDenoted >> simp [])
QED

Theorem harvest_infer_rows:
  CL_Model_InferReads L env m psi fuel /\ CL_Model_InferClaim L env m psi fuel /\
  CL_inferTypeCore CL_CheckMode_verified F env fuel 0 e = CL_Except_ok ty /\
  CL_Expr_WScoped 0 e /\ CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_LeavesBounded e /\
  CL_Model_CtxOk L env m psi 0 [] e /\ CL_Verify_denote m env psi 0 e = SOME ea ==>
  ?ta. CL_Verify_denote m env psi 0 ty = SOME ta /\
       (!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_WellDenoted L rho ea) /\
       (!rho. CL_Semantics_Sat L [] rho ==> CL_Model_WellDenotedTy L rho ta) /\
       (!rho. CL_Semantics_Sat L [] rho ==>
          L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta))
Proof
  rw [CL_Model_InferReads_def, CL_Model_InferClaim_def] >>
  first_x_assum (qspecl_then [`0`, `e`, `ty`, `[]`, `ea`] mp_tac) >> simp [] >>
  strip_tac >> qexists_tac `ta` >> simp [] >>
  first_x_assum (qspecl_then [`0`, `e`, `ty`, `[]`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`ea`, `ta`] mp_tac) >> simp []
QED

Theorem harvest_closed_val_type:
  CL_EnvWF env /\
  CL_inferTypeCore CL_CheckMode_verified F env fuel 0 e = CL_Except_ok ty /\
  CL_Expr_WScoped 0 e /\ CL_Expr_looseBVarsBounded 0 e /\ CL_Expr_fvarLeaves e = [] ==>
  CL_Expr_WScoped 0 ty /\ CL_Expr_looseBVarsBounded 0 ty /\
  CL_Expr_fvarLeaves ty = []
Proof
  strip_tac >>
  `CL_Expr_LeavesBounded e` by simp [CL_Expr_LeavesBounded_def] >>
  rpt conj_tac
  >- metis_tac [CL_inferTypeCore_WScoped]
  >- metis_tac [CL_inferTypeCore_looseBVars]
  >- (Cases_on `CL_Expr_fvarLeaves ty` >> simp [] >>
      `MEM h (CL_Expr_fvarLeaves ty)` by simp [] >>
      metis_tac [CL_inferTypeCore_fvarLeaves, MEM])
QED

(* Lean: ConLeche.Model.harvestThm  Model_Harvest.lean:594 *)
Theorem CL_Model_harvestThm:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal) (value:CL_Expr) (env2:CL_Env).
          CL_Semantics_DeclThmRun FF env cv value env2 ==>
          CL_EnvWF env2 ==>
          ~MEM cv.name CL_reservedBasisNames ==>
          CL_Model_CoverStepLeaf L env mp env2 cv.name T))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_Semantics_DeclThmRun_def, CL_Semantics_ConstantValRun_def,
        CL_Semantics_ValueFrontRun_def] >> rpt strip_tac >> gvs [] >>
  rename1 `CL_inferTypeCore _ _ _ FF 0 value = CL_Except_ok vtype` >>
  rename1 `CL_Level_isEquiv u CL_Level_zero = SOME T` >>
  rename1 `CL_ensureSortCore _ _ env FF 0 stype = CL_Except_ok u` >>
  `CL_Env_findQ env cv.name = NONE` by
    (Cases_on `CL_Env_findQ env cv.name` >> gvs []) >>
  `CL_Expr_WScoped 0 cv.type /\ CL_Expr_WScoped 0 value /\
   CL_Expr_fvarLeaves cv.type = [] /\ CL_Expr_fvarLeaves value = []` by
    simp [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  `CL_Expr_LeavesBounded cv.type /\ CL_Expr_LeavesBounded value` by
    simp [CL_Expr_LeavesBounded_def] >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_Expr_WScoped 0 vtype /\ CL_Expr_looseBVarsBounded 0 vtype /\
   CL_Expr_fvarLeaves vtype = []` by metis_tac [harvest_closed_val_type] >>
  `CL_Expr_LeavesBounded vtype` by simp [CL_Expr_LeavesBounded_def] >>
  `!psi. CL_Model_Rules_RulesInputs L env (FST mp) psi` by
    metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `!psi. CL_Model_WhnfClaim L env (FST mp) psi FF /\
         CL_Model_DefEqClaim L env (FST mp) psi FF /\
         CL_Model_InferClaim L env (FST mp) psi FF` by
    metis_tac [CL_Model_Rules_checkSoundAt] >>
  fs [FORALL_AND_THM] >>
  `!psi. CL_Model_InferReads L env (FST mp) psi FF` by
    metis_tac [CL_Model_inferReads_of] >>
  `!psi. CL_Model_SortSemAt L env (FST mp) psi FF` by
    metis_tac [CL_Model_sortSemAt_of_claims] >>
  `!psi. CL_Model_CtxOk L env (FST mp) psi 0 [] cv.type /\
         CL_Model_CtxOk L env (FST mp) psi 0 [] value /\
         CL_Model_CtxOk L env (FST mp) psi 0 [] vtype` by
    metis_tac [CL_Model_CtxOk_nil] >>
  fs [FORALL_AND_THM] >>
  `!psi. ?ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta` by
    metis_tac [CL_Model_acceptedReads_of] >>
  `!psi. ?ea. CL_Verify_denote (FST mp) env psi 0 value = SOME ea` by
    metis_tac [CL_Model_acceptedReads_of] >>
  `CL_whnf CL_CheckMode_verified F env FF 0 stype = CL_Except_ok (CL_Expr_sort u)` by
    metis_tac [CL_ensureSortCore_inv] >>
  `CL_Semantics_PropTypeRun env cv.type` by
    (simp [CL_Semantics_PropTypeRun_def] >> qexistsl_tac [`FF`, `stype`, `u`] >> simp []) >>
  `!rho. CL_Semantics_Sat L [] rho` by simp [CL_Semantics_Sat_nil] >>
  `!psi ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
     !rho. CL_Model_WellDenotedTy L rho ta` by
   (rw [CL_Model_WellDenotedTy_def] >>
    qpat_x_assum `!psi. CL_Model_SortSemAt _ _ _ psi _`
      (qspec_then `psi` mp_tac) >> simp [CL_Model_SortSemAt_def] >>
    disch_then (qspecl_then [`0`, `cv.type`, `stype`, `u`, `[]`, `ta`] mp_tac) >>
    simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `!psi ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
     !rho. L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho ta)` by
   (rpt strip_tac >>
    qpat_x_assum `!psi. ?ea. CL_Verify_denote _ _ psi 0 value = SOME ea`
      (qspec_then `psi` strip_assume_tac) >>
    `?va. CL_Verify_denote (FST mp) env psi 0 vtype = SOME va /\
          (!rho. CL_Semantics_Sat L [] rho ==> CL_Semantics_WellDenoted L rho ea) /\
          (!rho. CL_Semantics_Sat L [] rho ==> CL_Model_WellDenotedTy L rho va) /\
          (!rho. CL_Semantics_Sat L [] rho ==>
            L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho va))` by
      metis_tac [harvest_infer_rows] >>
    `!sigma. CL_Model_WellDenotedTy L sigma va /\ CL_Model_WellDenotedTy L sigma ta` by metis_tac [] >>
    `CL_Semantics_interp L rho va = CL_Semantics_interp L rho ta` by
     (irule CL_Model_eq_of_IsTy_of_ne_pt >> qexists_tac `L` >>
      fs [CL_Model_WellDenotedTy_def, FORALL_AND_THM] >>
      qpat_x_assum `!psi. CL_Model_DefEqClaim _ _ _ psi _`
        (qspec_then `psi` mp_tac) >> simp [CL_Model_DefEqClaim_def] >>
      disch_then (qspecl_then [`0`, `vtype`, `cv.type`, `[]`] mp_tac) >>
      simp [] >> metis_tac []) >>
    `L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho ta)` by metis_tac [] >>
    `L.Mem (CL_Semantics_interp L rho ta) (CL_SetTheory_univZero L)` by
       metis_tac [CL_Model_propTypeRun_mem_univZero] >>
    metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]) >>
  qabbrev_tac `c = CL_ConstantInfo_thmInfo
                     (<| name := cv.name; levelParams := cv.levelParams; type := cv.type |> : CL_ConstantVal)` >>
  qabbrev_tac `a = \(psi:CL_Name -> num). CL_Term_Term_prf` >>
  `CL_ConstantInfo_name c = cv.name /\ (CL_ConstantInfo_toConstantVal c).type = cv.type` by
    simp [Abbr`c`, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Env_findQ env (CL_ConstantInfo_name c) = NONE` by simp [] >>
  `CL_Model_ConsHead env c a` by
    (irule CL_Model_ConsHead_ofFresh >>
     simp [Abbr`c`, Abbr`a`, CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def]) >>
  `!psi rho. CL_Semantics_interp L rho (a psi) = CL_SetTheory_pt L` by
    simp [Abbr`a`, CL_Semantics_interp_prf] >>
  `!psi rho. CL_Semantics_WellDenoted L rho (a psi)` by
    simp [Abbr`a`, CL_Semantics_WellDenoted_prf] >>
  `CL_Model_EnvModel L <|consts := c :: env.consts; tables := env.tables|>
                      (CL_Model_coreCons L env (FST mp) c a)` by
    (irule harvest_coreCons_ok >> simp [Abbr`a`]) >>
  `CL_Verify_ConstsBound env cv.type` by metis_tac [CL_Verify_constsBound_of_constsResolve] >>
  `!psi ta. CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
     CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c) a)
       <|consts := c :: env.consts; tables := env.tables|> psi 0 cv.type = SOME ta` by
    metis_tac [CL_Model_denote_cons_mono] >>
  `(!z caps. c <> CL_ConstantInfo_indInfo z caps) /\
   (!z n k i. c <> CL_ConstantInfo_ctorInfo z n k i) /\
   (!z n k b rs. c <> CL_ConstantInfo_recInfo z n k b rs) /\
   (!z. c <> CL_ConstantInfo_axiomInfo z)` by simp [Abbr`c`] >>
  `~MEM cv.name CL_natOpNames /\ ~MEM cv.name CL_natDivModNames` by
    metis_tac [CL_not_mem_natOpNames_of] >>
  `(!phi. CL_Model_DivMod L env (FST mp) phi) /\
   (!phi. CL_Model_NatOps L env (FST mp) phi) /\
   CL_Model_EqLaw L env (FST mp) /\ CL_Model_ReduceOps L env (FST mp)` by
    fs [CL_Model_EnvModelM_def] >>
  qsuff_tac `CL_Model_CoverStepLeaf L env mp
      <|consts := c :: env.consts; tables := env.tables|> (CL_ConstantInfo_name c) T`
  >- simp [] >>
  irule CL_Model_coverStepLeaf_cons >> simp [] >>
  qpat_x_assum `CL_ConstantInfo_name c = cv.name`
    (fn th => ONCE_REWRITE_TAC [GSYM th] >> assume_tac th) >>
  irule CL_Model_declStep_preserves_of_cons >> simp [] >> rpt conj_tac
  >- simp [Abbr`c`]
  >- (rpt strip_tac >> qpat_x_assum `!psi. ?ta. CL_Verify_denote _ _ psi 0 cv.type = SOME ta`
         (qspec_then `psi` strip_assume_tac) >> metis_tac [optionTheory.SOME_11])
  >- (rpt strip_tac >> qpat_x_assum `!psi. ?ta. CL_Verify_denote _ _ psi 0 cv.type = SOME ta`
         (qspec_then `psi` strip_assume_tac) >> metis_tac [optionTheory.SOME_11])
  >- simp [Abbr`a`]
  >- (gen_tac >> qpat_x_assum `!psi. ?ta. CL_Verify_denote _ _ psi 0 cv.type = SOME ta`
         (qspec_then `psi` strip_assume_tac) >> metis_tac [])
  >> fs [CL_Model_coreCons_def]
  >- metis_tac [CL_Model_divMod_cons_fresh]
  >- (mp_tac (Q.SPECL [`c`, `a`]
       (UNDISCH (Q.SPECL [`env`, `mp`]
         (UNDISCH (Q.SPEC `L` CL_Model_natHeads_cons_fresh))))) >> simp [])
  >- metis_tac [CL_Model_natOps_cons_fresh]
  >- metis_tac [CL_Model_recRules_cons_fresh]
  >- metis_tac [CL_Model_towerOk_cons_fresh]
  >- metis_tac [CL_Model_eqLaw_cons_valueKind]
  >- metis_tac [CL_Model_reduceOps_cons_fresh]
QED
