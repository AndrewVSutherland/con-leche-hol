Theory CL3_Model_ReduceOps_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_TrustAxioms CL_Verify_Denote_1 CLT_SetModel_Ops CL_Semantics_Interp_1 CLT3_Kernel_Error
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_SetTheory_Derive_Graphs CLT3_Kernel_Env
  CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CL_SetModel_Ops_3 CLT_Term_Subst CLT_Semantics_Sat
  CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_StdAxioms CLT_Verify_Shift
  CL_Model_Env_EnvModel_1 CL_Kernel_Expr_2 CL_Kernel_ExprOps_1 CLT_Model_Currency CL_Kernel_Name_1
  CL_Verify_Denote_Closed_1 CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Verify_OfReducePin_1 CL3_Model_Capstone_1 CL3_Model_Claims_1 CL3_Model_Env_Laws_1
  CL3_Kernel_TrustAxioms_1 CL3_Model_Rules_Recompose_1 CL3_Kernel_TypeChecker_1 CL3_Semantics_DeclRun_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_ReduceOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.reduceOps_install  Model_ReduceOps.lean:145 *)
Theorem CL_Model_reduceOps_install:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (cv:CL_ConstantVal) (value:CL_Expr) (type':CL_Expr) (value':CL_Expr) (A:(CL_Name -> num) -> CL_Term_Term) (Ta:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env cv.name = NONE ==>
          ~CL_Expr_hasFvar value' ==>
          CL_Expr_looseBVarsBounded 0 value' ==>
          value' = value ==>
          (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 value' = SOME (A psi)) ==>
          (!(psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (A psi) k = A psi) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 type' = SOME (Ta psi)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (Ta psi)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho (Ta psi))) ==>
          (MEM cv.name CL_reduceOpNames ==>
           CL_Semantics_ReducePinRun FF env
             <| consts := (CL_ConstantInfo_axiomInfo
                           (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                           env.consts) ;
                tables := env.tables |>
             cv.name
             value) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L
               <| consts := (CL_ConstantInfo_axiomInfo
                             (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                             env.consts) ;
                  tables := env.tables |>
               m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) cv.name A ==>
             CL_Model_ReduceOps L
               <| consts := (CL_ConstantInfo_axiomInfo
                             (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                             env.consts) ;
                  tables := env.tables |>
               m2)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_ReduceOps_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `m = FST mp` >>
  qabbrev_tac `c0 = CL_ConstantInfo_axiomInfo
    (<| name := cv.name; levelParams := cv.levelParams; type := type' |> : CL_ConstantVal)` >>
  qabbrev_tac `env2 = <| consts := c0 :: env.consts; tables := env.tables |>` >>
  `CL_ConstantInfo_name c0 = cv.name` by
    simp [Abbr `c0`, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  Cases_on `c = cv.name` >| [
    (* The installed operation: retrieve the certificate at the prefix. *)
    qpat_x_assum `c = cv.name` SUBST_ALL_TAC >>
    qpat_x_assum `value' = value` SUBST_ALL_TAC >>
    `CL_Semantics_ReducePinRun FF env env2 cv.name value` by metis_tac [] >>
    fs [CL_Semantics_ReducePinRun_def] >>
    drule CL_Verify_reduceElem_sort >> strip_tac >>
    `CL_reduceElemName cv.name <> cv.name` by metis_tac [optionTheory.NOT_NONE_SOME] >>
    `(<|consts := env.consts; tables := env.tables|> : CL_Env) = env` by
      simp [CL_Env_component_equality] >>
    `CL_Env_findQ env2 cv.name = SOME c0` by
      (qpat_x_assum `Abbrev (env2 = _)` (fn h =>
         qpat_x_assum `CL_ConstantInfo_name c0 = _` (fn hn =>
           PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] h,
                             CL_Env_findQ_cons, hn, COND_CLAUSES])) >> simp []) >>
    `CL_Env_findQ env2 (CL_reduceElemName cv.name) = SOME ci` by
      simp [Abbr `env2`, CL_Env_findQ_cons] >>
    conj_tac >- simp [] >>
    qmatch_assum_rename_tac `CL_ConstantVal_matchesPin cvR (CL_reduceOpCvA cv.name)` >>
    `CL_ConstantInfo_axiomInfo cvR = c0` by metis_tac [optionTheory.SOME_11] >>
    `type' = CL_Expr_forallE (CL_reduceElemTy cv.name) (CL_reduceElemTy cv.name)` by
      (irule CL_Model_reduceOp_shapeS >>
       gvs [Abbr `c0`, CL_ConstantVal_matchesPin_def]) >>
    `m2 (CL_reduceElemName cv.name) = m (CL_reduceElemName cv.name)` by
      (qpat_x_assum `m2 = _` (fn th => REWRITE_TAC [th]) >> simp [CL_Verify_acvalWith_ne]) >>
    `m2 cv.name = A` by
      (qpat_x_assum `m2 = _` (fn th => REWRITE_TAC [th]) >> simp [CL_Verify_acvalWith_self]) >>
    `!rho1 rho2 psi. CL_Semantics_interp L rho1 (A psi) = CL_Semantics_interp L rho2 (A psi)` by
      (rpt gen_tac >>
       qsuff_tac `CL_Semantics_interp L rho1 (m2 cv.name psi) =
                   CL_Semantics_interp L rho2 (m2 cv.name psi)` >- simp [] >>
       metis_tac [CL_Model_acval_interp_closed]) >>
    `!n psi rho rho'. CL_Semantics_interp L rho (m n psi) = CL_Semantics_interp L rho' (m n psi)` by
      metis_tac [CL_Model_acval_interp_closed] >>
    `!psi d. CL_Verify_denote m env psi d (CL_reduceElemTy cv.name) =
       SOME (m (CL_reduceElemName cv.name) psi)` by
      (simp [CL_Model_reduceElemTy_constS] >> metis_tac [CL_Model_denote_levelless_const]) >>
    `!psi. Ta psi = CL_Term_Term_pi (m (CL_reduceElemName cv.name) psi)
                                   (m (CL_reduceElemName cv.name) psi)` by
      (gen_tac >>
       `!v. CL_Expr_instantiate1 (CL_reduceElemTy cv.name) v 0 = CL_reduceElemTy cv.name` by
         (simp [CL_Model_reduceElemTy_constS, CL_Expr_instantiate1_eq_self, CL_Expr_looseBVarsBounded_def]) >>
       qpat_x_assum `!psi. CL_Verify_denote m env psi 0 type' = _` (qspec_then `psi` mp_tac) >>
       simp [CL_Verify_denote_forallE]) >>
    `!psi rho. CL_SetTheory_IsTy L (CL_Semantics_interp L rho (m (CL_reduceElemName cv.name) psi))` by
      (rpt gen_tac >> qpat_x_assum `!psi rho. CL_Semantics_WellDenoted L rho (Ta psi)`
         (qspecl_then [`psi`,`rho`] mp_tac) >> simp [CL_Semantics_WellDenoted_pi]) >>
    `!psi rho. CL_Semantics_WellDenoted L rho (m (CL_reduceElemName cv.name) psi)` by
      fs [CL_Model_EnvModel_def] >>
    (* Syntactic obligations for the two sides of the certificate. *)
    qabbrev_tac `cert = CL_reduceCertVar cv.name` >>
    `CL_Expr_fvarLeaves value = []` by simp [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
    `CL_Expr_fvarLeaves cert = [(0, CL_reduceElemTy cv.name)]` by
      simp [Abbr `cert`, CL_Model_reduceCertVar_fvarLeaves] >>
    `CL_Expr_fvarLeaves (CL_Expr_app value cert) = CL_Expr_fvarLeaves cert` by
      simp [CL_Expr_fvarLeaves_def] >>
    `CL_Expr_WScoped 1 cert /\ CL_Expr_looseBVarsBounded 0 cert /\ CL_Expr_LeavesBounded cert` by
      (conj_tac >- simp [Abbr `cert`, CL_reduceCertVar_def, CL_Model_reduceElemTy_constS, CL_Expr_WScoped_def] >>
       conj_tac >- simp [Abbr `cert`, CL_reduceCertVar_def, CL_Expr_looseBVarsBounded_def] >>
       simp [CL_Expr_LeavesBounded_def, CL_Model_reduceElemTy_constS, CL_Expr_looseBVarsBounded_def]) >>
    `CL_Expr_WScoped 1 (CL_Expr_app value cert) /\
     CL_Expr_looseBVarsBounded 0 (CL_Expr_app value cert) /\ CL_Expr_LeavesBounded (CL_Expr_app value cert)` by
      fs [CL_Expr_WScoped_def, CL_Expr_WScoped_of_not_hasFvar, CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def] >>
    `!psi. CL_Verify_denote m env psi 1 value = SOME (A psi)` by
      (gen_tac >> irule CL_Verify_denote_depth_of_closed >>
       metis_tac [CL_Model_EnvModel_acval_closed]) >>
    `!psi. CL_Verify_denote m env psi 1 cert = SOME (CL_Term_Term_bvar 0)` by
      simp [Abbr `cert`, CL_reduceCertVar_def, CL_Verify_denote_fvar] >>
    `!psi. CL_Verify_denote m env psi 1 (CL_Expr_app value cert) =
       SOME (CL_Term_Term_app (A psi) (CL_Term_Term_bvar 0))` by
      simp [CL_Verify_denote_app] >>
    rpt gen_tac >> disch_tac >>
    (* Interpret the certificate in the one-entry element context. *)
    qabbrev_tac `elt = m (CL_reduceElemName cv.name) psi` >>
    qabbrev_tac `ctx = CL_Model_elemCtx L env m cv.name psi` >>
    `ctx = [elt]` by simp [Abbr `ctx`, Abbr `elt`, CL_Model_elemCtx_def, CL_Model_elemA_def] >>
    `!r1 r2. CL_Semantics_interp L r1 elt = CL_Semantics_interp L r2 elt` by
      simp [Abbr `elt`] >>
    `CL_Model_CtxOk L env m psi 1 ctx cert` by
      (`CL_Expr_fvarsBelow 0 (CL_reduceElemTy cv.name)` by
         simp [CL_Model_reduceElemTy_constS, CL_Expr_fvarsBelow_def] >>
       simp [CL_Model_CtxOk_def, oEL_THM, CL_Model_WellDenotedTy_def] >> simp [Abbr `elt`]) >>
    `CL_Model_CtxOk L env m psi 1 ctx (CL_Expr_app value cert)` by
      (qpat_x_assum `CL_Model_CtxOk L env m psi 1 ctx cert` mp_tac >> simp [CL_Model_CtxOk_def]) >>
    `!r. CL_Semantics_Sat L ctx r ==> L.Mem (r 0) (CL_Semantics_interp L r elt)` by
      (rpt strip_tac >>
       qpat_x_assum `CL_Semantics_Sat L ctx r` (mp_tac o REWRITE_RULE [CL_Semantics_Sat_def]) >>
       disch_then (qspecl_then [`0`, `elt`] mp_tac) >>
       `CL_Semantics_interp L (\j. r (j + 0 + 1)) elt = CL_Semantics_interp L r elt` by
         first_assum MATCH_ACCEPT_TAC >>
       simp [oEL_THM]) >>
    `!r. L.Mem (CL_Semantics_interp L r (A psi))
                (CL_SetModel_piV L (CL_Semantics_interp L r elt) (\y. CL_Semantics_interp L r elt))` by
      (gen_tac >>
       `Ta psi = CL_Term_Term_pi elt elt` by simp [Abbr `elt`] >>
       `(\y. CL_Semantics_interp L (CL_Semantics_cons y r) elt) =
         (\y. CL_Semantics_interp L r elt)` by
         (rw [FUN_EQ_THM] >> first_assum MATCH_ACCEPT_TAC) >>
       qpat_x_assum `!psi rho. L.Mem _ _` (qspecl_then [`psi`,`r`] mp_tac) >>
       simp [CL_Semantics_interp_pi]) >>
    `!r. CL_Semantics_Sat L ctx r ==> CL_Semantics_WellDenoted L r (CL_Term_Term_app (A psi) (CL_Term_Term_bvar 0))` by
      (rpt strip_tac >> simp [CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar] >>
       irule CL_SetModel_appliesTo_of_mem_piV >> simp [] >>
       qexistsl_tac [`CL_Semantics_interp L r elt`, `\y. CL_Semantics_interp L r elt`] >>
       simp [] >> simp [Abbr `elt`]) >>
    `!r. CL_Semantics_Sat L ctx r ==> L.Mem
       (CL_Semantics_interp L r (CL_Term_Term_app (A psi) (CL_Term_Term_bvar 0)))
       (CL_Semantics_interp L r elt)` by
      (rpt strip_tac >> simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar] >>
       irule (SIMP_RULE bool_ss []
         (Q.SPECL [`LL`, `DD`, `ff`, `z`, `\y. DD`] CL_SetModel_app_mem_piV)) >>
       simp []) >>
    `CL_Semantics_Sat L ctx (CL_Semantics_cons x rho)` by
      (qpat_x_assum `Abbrev (ctx = _)`
        (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
       irule CL_Model_sat_elemCtx >>
       qpat_x_assum `L.Mem x _` mp_tac >>
       simp [CL_Model_elemA_def, Abbr `elt`, CL_Verify_acvalWith_ne]) >>
    (* The claim equates the two members of the element type. *)
    `CL_Model_Rules_RulesInputs L env m psi` by
      (mp_tac CL_Model_Rules_RulesInputs_ofSem >>
       disch_then (qspec_then `L` mp_tac) >> simp [] >>
       disch_then (qspecl_then [`env`,`mp`] mp_tac) >> simp [Abbr `m`]) >>
    `CL_Model_DefEqClaim L env m psi FF` by metis_tac [CL_Model_Rules_checkSoundAt] >>
    `CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Term_Term_app (A psi) (CL_Term_Term_bvar 0)) =
       CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Term_Term_bvar 0)` by
      (irule CL_SetTheory_IsTy_eq_of_ne_pt >>
       qexistsl_tac [`L`, `CL_Semantics_interp L (CL_Semantics_cons x rho) elt`] >>
       simp [CL_Semantics_interp_bvar] >>
       reverse conj_tac >- simp [Abbr `elt`] >>
       qpat_x_assum `CL_Model_DefEqClaim _ _ _ _ _` mp_tac >>
       simp [CL_Model_DefEqClaim_def] >>
       disch_then (qspecl_then [`1`, `CL_Expr_app value cert`, `cert`, `ctx`] mp_tac) >>
       simp [CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar] >>
       disch_then (qspec_then `CL_Semantics_cons x rho` mp_tac) >>
       qpat_x_assum `CL_Semantics_Sat L ctx (CL_Semantics_cons x rho)` mp_tac >> simp []) >>
    qpat_x_assum `CL_Semantics_interp L _ (CL_Term_Term_app _ _) = _` mp_tac >>
    simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def] >>
    metis_tac [],
    (* An older operation crosses the insertion unchanged. *)
    `CL_Model_ReduceOps L env m` by fs [CL_Model_EnvModelM_def] >>
    `(<|consts := c0 :: env.consts; tables := env.tables|> : CL_Env) = env2` by
      simp [Abbr `env2`] >>
    mp_tac (Q.SPEC `L` CL_Model_reduceOps_entry_cons) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`env`, `m`] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`c0`, `A`] mp_tac) >>
    impl_tac >- simp [] >>
    disch_then (qspec_then `m2` mp_tac) >>
    impl_tac >- (qpat_x_assum `CL_Model_EnvModel L env2 m2` mp_tac >> simp []) >>
    impl_tac >- simp [] >>
    disch_then (qspec_then `c` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    impl_tac >- simp [] >>
    simp []
  ]
QED
