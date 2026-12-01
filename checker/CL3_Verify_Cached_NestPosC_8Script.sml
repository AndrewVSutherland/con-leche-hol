Theory CL3_Verify_Cached_NestPosC_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Level CLT_Kernel_ExprOps CLT3_Cached_CheckerC CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CLT_Kernel_CoreDefs
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_SimCS_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Mono_3 CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nestFields_fuel_ok:
  (!prog base j cur st. CL_FueledM_ok (rec prog base j cur st)) ==>
  !n prog base err j cur st. CL_FueledM_ok (CL_nestFields_FueledM rec prog base err n j cur st)
Proof
  strip_tac >> Induct >> simp [CL_nestFields_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `cur` >>
  simp [CL_nestFields_FueledM_def, CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >> PairCases_on `a` >> simp [] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >> PairCases_on `a` >>
  simp [CL_FueledM_ok_pure]
QED

Theorem nestCtors_stable_bind:
  (?n. !f:num. n <= f ==> m f = CL_Except_ok a) /\
  (?n. !f:num. n <= f ==> k a f = CL_Except_ok b) ==>
  ?n. !f:num. n <= f ==> CL_FueledM_bind m k f = CL_Except_ok b
Proof
  strip_tac >> qexists_tac `MAX n n'` >> simp [CL_FueledM_bind_def, CL_Except_bind_ok] >>
  rpt strip_tac >> qexists_tac `a` >> fs [MAX_DEF] >> metis_tac [LESS_IMP_LESS_OR_EQ, NOT_LESS, LESS_EQ_TRANS]
QED

Theorem nestCtors_stable_of_run:
  CL_FueledM_ok m /\ CL_Cached_Runs m a ==>
  ?n. !f:num. n <= f ==> m f = CL_Except_ok a
Proof
  simp [CL_FueledM_ok_def, CL_Cached_Runs_def] >> metis_tac []
QED

Theorem nestCtors_infer_ok:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem nestCtors_sort_ok:
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_ensureSortCore_mono]
QED

(* Keep a sufficient fuel threshold in the induction hypothesis so all binds
   can run at the same fuel. *)
Theorem nestCtors_stable_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(recC:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (recC':CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
       (!(a0:CL_Expr) (a1:CL_NestHole list) (a2:num) (a3:num) (a4:CL_Expr) (a5:CL_NestState).
          CL_FueledM_ok (recC' a0 a1 a2 a3 a4 a5)) ==>
       (!(x:CL_Expr). CL_Cached_RecSpec CL_CheckMode_verified env (recC x) (recC' x)) ==>
       (!(ctx:CL_NestCtx) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list).
          CL_Cached_AllWS hi ds ==>
          CL_Cached_AllWS hi holes ==>
          LENGTH names <= LENGTH holes ==>
          (!(cs:(CL_ConstantVal # num) list) (st:CL_NestState) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Cached_ListAll CL_Cached_CtorClosed cs ==>
             CL_Triple_CheckCM
               (CL_nestCtors_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  recC
                  prog
                  hi
                  us
                  ds
                  names
                  holes
                  cs
                  st)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:(CL_NestFieldKind list # CL_Expr) list # CL_NestState) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  (?fuel. !ff. fuel <= ff ==>
                    CL_nestCtors_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env recC' prog hi us ds
                       names holes cs st ff = CL_Except_ok v) /\
                  CL_Cached_ListAll (CL_Cached_OutWS hi) (FST v)))))
Proof
  ntac 5 (gen_tac ORELSE disch_tac) >> disch_tac >>
  ntac 7 gen_tac >> ntac 3 disch_tac >>
  Induct_on `cs` >-
    simp [CL_Triple_CheckCM_run, CL_nestCtors_CheckCM_def, CL_StateT_pure_apply,
          CL_nestCtors_FueledM_def, CL_FueledM_pure_def, CL_Cached_ListAll_nil_eq] >>
  rpt gen_tac >> rename1 `CL_nestCtors_CheckCM _ _ _ _ _ _ _ _ _ _ (h :: cs) _` >>
  PairCases_on `h` >> rename1 `(cv,nF) :: cs` >>
  simp [CL_Triple_CheckCM_run, Once CL_nestCtors_CheckCM_def, LET_THM,
        CL_Cached_ListAll_cons_eq, CL_Cached_CtorClosed_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_Name_nodup cv.levelParams` >>
  simp [CL_StateT_bind_throw, CL_StateT_throw_apply] >>
  Cases_on `CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)` >>
  simp [CL_unwrapOr_def, CL_StateT_bind_throw, CL_StateT_throw_apply, CL_StateT_bind_pure] >>
  rename1 `CL_nestCrest _ _ _ _ _ = SOME crest` >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `ty` (qx_choose_then `s1` strip_assume_tac)) >>
  `CL_Expr_WScoped hi crest` by metis_tac [CL_Cached_wscoped_nestCrest] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType env hi crest) ty /\
   CL_Expr_WScoped hi ty` by (
    mp_tac (Q.SPECL [`hi`,`crest`,`s0`] (UNDISCH (Q.SPEC `env` CL_Cached_inferS_spec))) >>
    simp [CL_Triple_CheckCM_run] >> disch_then (qspecl_then [`ty`,`s1`] mp_tac) >> simp []) >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >> simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `lev` (qx_choose_then `s2` strip_assume_tac)) >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s2 /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).ensureSort env hi ty) lev` by (
    mp_tac (Q.SPECL [`hi`,`ty`,`s1`] (UNDISCH (Q.SPEC `env` CL_Cached_sortS_spec))) >>
    simp [CL_Triple_CheckCM_run] >> disch_then (qspecl_then [`lev`,`s2`] mp_tac) >> simp []) >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >> simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `fields` (qx_choose_then `s3` strip_assume_tac)) >>
  PairCases_on `fields` >>
  rename1 `CL_Except_ok ((ks,nds,cur,st1),s3)` >>
  `!a0 a1 a2 a3 a4. CL_FueledM_ok (recC' crest a0 a1 a2 a3 a4)` by simp [] >>
  `CL_Cached_RecSpec CL_CheckMode_verified env (recC crest) (recC' crest)` by simp [] >>
  qpat_x_assum `CL_nestFields_CheckCM _ _ _ _ _ _ _ _ _ = _` (fn run =>
    let
      val err = List.nth (snd (strip_comb (lhs (concl run))),3)
      val spec = Q.SPECL [`CL_CheckMode_verified`,`env`,`recC (crest:CL_Expr)`,`recC' (crest:CL_Expr)`] CL_Cached_nestFieldsS_spec
    in
      ASSUME_TAC run >>
      mp_tac (Q.SPECL [`prog`,`hi`,`^err`,`nF`,`0`,`crest`,`st`,`s2`] (UNDISCH (UNDISCH spec))) >>
      simp [CL_Triple_CheckCM_run] >> strip_tac
    end) >>
  Cases_on `EXISTS (\i. CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                        CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i) (COUNT_LIST nF)` >>
  Cases_on `CL_nestResHead cur /\ EVERY (\x. ~CL_Expr_nestOcc ctx.names ctx.nP hi x) (CL_Expr_getAppArgs cur)` >>
  gvs [LET_THM, CL_StateT_bind_throw, CL_StateT_throw_apply] >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >> simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `outs` (qx_choose_then `s4` strip_assume_tac)) >>
  PairCases_on `outs` >> rename1 `CL_Except_ok ((os,st3),s4)` >>
  gvs [CL_StateT_pure_apply] >>
  qpat_x_assum `CL_nestCtors_CheckCM _ _ _ _ _ _ _ _ _ _ cs _ s3 = _` (fn run =>
    let val st2 = List.nth (snd (strip_comb (lhs (concl run))),11) in
      ASSUME_TAC run >>
      qpat_x_assum `!st s0. _` (qspecl_then [`^st2`,`s3`] mp_tac) >>
      simp [CL_Triple_CheckCM_run] >> strip_tac
    end) >>
  simp [CL_Cached_ListAll_cons_eq, CL_Cached_OutWS_eq] >>
  conj_tac >- (
    simp [Once CL_nestCtors_FueledM_def, LET_THM, CL_unwrapOr_FueledM_def] >>
    irule nestCtors_stable_bind >> qexists_tac `crest` >> simp [CL_FueledM_pure_def] >>
    irule nestCtors_stable_bind >> qexists_tac `ty` >> simp [] >>
    conj_tac >- metis_tac [nestCtors_stable_of_run,nestCtors_infer_ok] >>
    irule nestCtors_stable_bind >> qexists_tac `lev` >> simp [] >>
    conj_tac >- metis_tac [nestCtors_stable_of_run,nestCtors_sort_ok] >>
    irule nestCtors_stable_bind >> qexists_tac `(ks,nds,cur,st1)` >> simp [LET_THM] >>
    conj_tac >- (irule nestCtors_stable_of_run >> simp [] >> irule nestFields_fuel_ok >> simp []) >>
    `~EXISTS (\i. CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                 CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i) (COUNT_LIST nF)` by simp [] >>
    simp [] >> irule nestCtors_stable_bind >> qexists_tac `(os,st3)` >>
    simp [CL_FueledM_pure_def] >> qexists_tac `fuel` >> simp []) >>
  metis_tac [CL_Cached_closeTelescope_wscopedA]

QED

(* Lean: ConLeche.Cached.nestCtorsS_spec  Verify_Cached_NestPosC.lean:348 *)
Theorem CL_Cached_nestCtorsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(recC:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (recC':CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
       (!(a0:CL_Expr) (a1:CL_NestHole list) (a2:num) (a3:num) (a4:CL_Expr) (a5:CL_NestState).
          CL_FueledM_ok (recC' a0 a1 a2 a3 a4 a5)) ==>
       (!(x:CL_Expr). CL_Cached_RecSpec CL_CheckMode_verified env (recC x) (recC' x)) ==>
       (!(ctx:CL_NestCtx) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list).
          CL_Cached_AllWS hi ds ==>
          CL_Cached_AllWS hi holes ==>
          LENGTH names <= LENGTH holes ==>
          (!(cs:(CL_ConstantVal # num) list) (st:CL_NestState) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Cached_ListAll CL_Cached_CtorClosed cs ==>
             CL_Triple_CheckCM
               (CL_nestCtors_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  recC
                  prog
                  hi
                  us
                  ds
                  names
                  holes
                  cs
                  st)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:(CL_NestFieldKind list # CL_Expr) list # CL_NestState) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_nestCtors_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env recC' prog hi us ds
                       names
                       holes
                       cs
                       st)
                    v /\
                  CL_Cached_ListAll (CL_Cached_OutWS hi) (FST v)))))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_Runs_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  mp_tac (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] nestCtors_stable_spec) >>
  disch_then (qspecl_then [`env`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`recC`,`recC'`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`ctx`,`prog`,`hi`,`us`,`ds`,`names`,`holes`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`cs`,`st`,`s0`] mp_tac) >> simp [] >>
  metis_tac [LESS_EQ_REFL]
QED
