Theory CL3_Verify_Cached_BlockRunC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Env CLT3_Cached_StateC CLT_Kernel_Expr
  CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv CLT_Kernel_ExprOps
  CLT3_Cached_CheckerC CLT3_Kernel_CheckerBase CL_Kernel_Expr_2 CLT_Verify_EnvWF CLT_Verify_Shift
  CL_Kernel_ExprOps_1 CLT_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Name CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Verify_Cached_BridgeCS1_1 CL3_Verify_Cached_BridgeCS1_2 CL3_Verify_Cached_BridgeCS1_3
  CL3_Verify_Cached_BridgeCS1_4 CL3_Verify_Cached_BridgeCS1_5 CL3_Verify_Cached_BridgeCS1_6
  CL3_Verify_Cached_BridgeCS1_7 CL3_Verify_Cached_BridgeCS3_1 CL3_Verify_Cached_BridgeCS3_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_SimCS_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Mono_3
  CL3_Kernel_Inductives_StructInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.liftFueledS_spec  Verify_Cached_BlockRunC.lean:75 *)
Theorem CL_Cached_liftFueledS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (what:CL_String) (oo:'alpha option) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode F env s0 ==>
    CL_Triple_CheckCM (CL_liftFueled what oo) (\(s:CL_Cached_CState). s = s0)
      (\(v:'alpha) (s':CL_Cached_CState).
         CL_Cached_CSOK mode F env s' /\ CL_Cached_Runs (CL_liftFueled_FueledM what oo) v)
Proof
  rpt gen_tac >> Cases_on `oo` >>
  simp [CL_Triple_CheckCM_run, CL_liftFueled_def, CL_liftFueled_FueledM_def,
        CL_StateT_pure_apply, CL_StateT_throw_apply, CL_Cached_Runs_pure_eq] >>
  metis_tac []
QED

Theorem blockrun_bind:
  CL_FueledM_ok m /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs m a /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind m k) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok, CL_FueledM_ok_def] >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >>
  conj_tac >> first_assum (fn th => match_mp_tac th) >>
  simp [arithmeticTheory.MAX_LE] >> goal_assum (first_assum o mp_then Any mp_tac) >> simp []
QED

Theorem blockrun_ops_ok:
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d a) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d a) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d a)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_isDefEqCore_mono, CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_whnf_mono]
QED

Theorem blockrun_lifts_ok:
  CL_FueledM_ok (CL_liftFueled_FueledM what oo) /\
  CL_FueledM_ok (CL_unwrapOr_FueledM oo err)
Proof
  Cases_on `oo` >> simp [CL_liftFueled_FueledM_def, CL_unwrapOr_FueledM_def,
                         CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem blockrun_sumtele_ok:
  CL_FueledM_ok (CL_checkSumTele_FueledM n cv)
Proof
  simp [CL_FueledM_ok_def, CL_checkSumTele_datF]
QED

Theorem blockrun_throw_bind:
  CL_FueledM_bind (CL_FueledM_throw err) k = CL_FueledM_throw err
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_simps]
QED

val trivial_fuel = [CL_FueledM_ok_pure, CL_FueledM_ok_throw, blockrun_lifts_ok,
                    blockrun_ops_ok, blockrun_sumtele_ok];
fun solve_tac ths = (fs ths >> NO_TAC);
fun fuel_goal (g as (_,w)) =
  if #Name (dest_thy_const (rator w)) = "CL_FueledM_ok" then ALL_TAC g else NO_TAC g;
fun fuel_mono defs g =
  (rpt gen_tac >> fuel_goal >> simp (pairTheory.UNCURRY :: blockrun_throw_bind :: defs) >>
   (solve_tac trivial_fuel ORELSE
    ((irule CL_FueledM_ok_bind >> conj_tac) ORELSE
     COND_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC) >> fuel_mono defs)) g;


Theorem blockrun_constant_ok:
  CL_FueledM_ok (CL_checkConstantVal_FueledM (CL_fueledOpsM mode) env cv a b c)
Proof
  fuel_mono [CL_checkConstantVal_FueledM_def, LET_THM]
QED

Theorem blockrun_bind_intro:
  !m a. CL_Cached_Runs m a ==>
  !k b. CL_FueledM_ok m /\ CL_FueledM_ok (k a) /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind m k) b
Proof
  metis_tac [blockrun_bind]
QED

Theorem blockrun_pure_bind:
  CL_FueledM_bind (CL_FueledM_pure a) k = k a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

val state_simps = [CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply,
                   CL_unwrapOr_def, CL_liftFueled_def, CL_StateT_bind_throw, CL_StateT_if_apply, LET_THM];
val fuel_simps = [CL_Cached_Runs_pure_eq, blockrun_pure_bind, CL_unwrapOr_FueledM_def,
                  CL_liftFueled_FueledM_def, LET_THM];
fun fuel_runs monos g =
  (fs fuel_simps >>
   (first_assum (fn th => irule (MATCH_MP blockrun_bind_intro th))) >>
   rpt conj_tac >>
   (solve_tac (fuel_simps @ monos @ trivial_fuel) ORELSE
    fuel_mono (monos @ fuel_simps) ORELSE fuel_runs monos)) g;
val state_intro = rpt (gen_tac ORELSE disch_tac);
fun run_spec th =
  drule_at_then (Pat `CL_Except_ok _`)
    (fn inst => FIRST [qspec_then `env` mp_tac inst, mp_tac inst])
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] th) >>
  TRY (impl_tac >- (simp [] >> metis_tac [])) >> strip_tac;

(* Lean: ConLeche.Cached.checkBlockTeleS_spec  Verify_Cached_BlockRunC.lean:89 *)
Theorem CL_Cached_checkBlockTeleS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(nP:num) (ms:CL_MemberShape) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkBlockTele_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env nP ms)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantVal # CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkBlockTele_FueledM (CL_fueledOpsM CL_CheckMode_verified) env nP ms) v /\
            CL_Expr_WScoped 0 (FST v).type))
Proof
  simp [CL_Triple_CheckCM_run] >> state_intro >>
  fs (CL_checkBlockTele_CheckCM_def :: state_simps) >>
  run_spec CL_Cached_checkConstantValS_spec >>
  run_spec CL_Cached_checkSumTeleS_spec >>
  PairCases_on `xx` >> gvs [] >>
  Cases_on `CL_Expr_stripPis (nP + ms.nIdx) xx0.type` >>
  gvs state_simps >> PairCases_on `x` >>
  Cases_on `x1 = CL_Expr_sort xx1` >> gvs state_simps >>
  fs (CL_checkBlockTele_FueledM_def :: fuel_simps) >>
  fuel_runs [blockrun_constant_ok]
QED

Theorem blockrun_tele_ok:
  CL_FueledM_ok (CL_checkBlockTele_FueledM (CL_fueledOpsM mode) env nP ms)
Proof
  fuel_mono [CL_checkBlockTele_FueledM_def, blockrun_constant_ok, LET_THM, pairTheory.FORALL_PROD]
QED

Theorem blockrun_teles_ok:
  !l. CL_FueledM_ok (CL_checkBlockTeles_FueledM (CL_fueledOpsM mode) env nP l)
Proof
  Induct >> fuel_mono [CL_checkBlockTeles_FueledM_def, blockrun_tele_ok]
QED

(* Lean: ConLeche.Cached.checkBlockTelesS_spec  Verify_Cached_BlockRunC.lean:98 *)
Theorem CL_Cached_checkBlockTelesS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(nP:num) (mss:CL_MemberShape list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkBlockTeles_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env nP mss)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:(CL_ConstantVal # CL_Level) list) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkBlockTeles_FueledM (CL_fueledOpsM CL_CheckMode_verified) env nP mss) v /\
            CL_Cached_CvsWS (MAP (\x. FST x) v)))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `mss` >>
  simp [CL_Triple_CheckCM_run, CL_checkBlockTeles_CheckCM_def, CL_checkBlockTeles_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_CvsWS_nil_eq] >>
  state_intro >>
  fs state_simps >> gvs [] >>
  run_spec CL_Cached_checkBlockTeleS_spec >>
  first_x_assum (fn th => run_spec th) >>
  fs (CL_Cached_CvsWS_cons_eq :: fuel_simps) >> fuel_runs [blockrun_tele_ok, blockrun_teles_ok]
QED

Theorem blockrun_doms_ok:
  !j. CL_FueledM_ok (CL_checkBlockDomsAt_FueledM (CL_fueledOpsM mode) env off fvs doms j)
Proof
  Induct >> fuel_mono [CL_checkBlockDomsAt_FueledM_def, LET_THM]
QED

(* The opener lemmas use the trusted T3 constant; the block runner uses T2. *)
Theorem blockrun_fvarTypeD_eq[local]:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD
Proof
  simp [FUN_EQ_THM] >> Cases >>
  simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
        CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.checkBlockDomsAtS_spec  Verify_Cached_BlockRunC.lean:114 *)
Theorem CL_Cached_checkBlockDomsAtS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(off:num) (fvs:CL_Expr list) (doms:CL_Expr list).
       (!(i:num) (x:CL_Expr). oEL i fvs = SOME x ==> CL_Expr_WScoped (off + i) (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x)) ==>
       (!(i:num) (x:CL_Expr). oEL i doms = SOME x ==> CL_Expr_WScoped (off + i) x) ==>
       (!(j:num) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkBlockDomsAt_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env off
               fvs
               doms
               j)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkBlockDomsAt_FueledM (CL_fueledOpsM CL_CheckMode_verified) env off fvs doms j)
                 v)))
Proof
  PURE_REWRITE_TAC [blockrun_fvarTypeD_eq] >>
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> disch_tac >> Induct >>
  simp [CL_Triple_CheckCM_run, CL_checkBlockDomsAt_CheckCM_def, CL_checkBlockDomsAt_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  state_intro >>
  Cases_on `oEL j fvs` >> Cases_on `oEL j doms` >>
  fs state_simps >>
  Cases_on `r:bool` >> gvs state_simps >>
  run_spec CL_Cached_defeqS_spec >>
  first_x_assum (fn th => run_spec th) >>
  fs fuel_simps >> fuel_runs [blockrun_doms_ok]
QED

Theorem blockrun_agree_ok:
  !l. CL_FueledM_ok (CL_checkBlockAgree_FueledM (CL_fueledOpsM mode) env nP cv s l)
Proof
  Induct >> rpt gen_tac >> TRY (PairCases_on `h`) >>
  fuel_mono [CL_checkBlockAgree_FueledM_def, blockrun_doms_ok, LET_THM]
QED

(* Lean: ConLeche.Cached.checkBlockAgreeS_spec  Verify_Cached_BlockRunC.lean:132 *)
Theorem CL_Cached_checkBlockAgreeS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(nP:num) (cvTa0:CL_ConstantVal) (s0:CL_Level).
       CL_Expr_WScoped 0 cvTa0.type ==>
       (!(cvs:(CL_ConstantVal # CL_Level) list) (s01:CL_Cached_CState).
          CL_Cached_CvsWS (MAP (\x. FST x) cvs) ==>
          CL_Cached_CSOK CL_CheckMode_verified F env s01 ==>
          CL_Triple_CheckCM
            (CL_checkBlockAgree_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env nP
               cvTa0
               s0
               cvs)
            (\(s:CL_Cached_CState). s = s01)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkBlockAgree_FueledM (CL_fueledOpsM CL_CheckMode_verified) env nP cvTa0 s0 cvs)
                 v)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> Induct_on `cvs` >>
  simp [CL_Triple_CheckCM_run, CL_checkBlockAgree_CheckCM_def, CL_checkBlockAgree_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_CvsWS_cons_eq] >>
  state_intro >> PairCases_on `h` >>
  fs [CL_checkBlockAgree_CheckCM_def, CL_checkBlockAgree_FueledM_def] >>
  Cases_on `CL_openPisAtFvars nP cvTa0.type 0` >>
  Cases_on `CL_openPisAtFvars nP h0.type 0` >>
  fs state_simps >>
  Cases_on `LENGTH (FST x') = LENGTH (FST x)` >> fs state_simps >>
  Cases_on `CL_Level_isEquiv h1 s0` >> fs state_simps >>
  Cases_on `r` >> gvs state_simps >>
  `!i e. oEL i (FST x') = SOME e ==> CL_Expr_WScoped (0 + i) (CL_Expr_fvarTypeD e)` by
    (PairCases_on `x'` >> gvs [] >>
     qpat_x_assum `CL_openPisAtFvars nP h0.type 0 = SOME _`
       (mp_tac o MATCH_MP CL_Cached_openers_fvarTypeD_WScoped) >> fs [blockrun_fvarTypeD_eq]) >>
  `!i e. oEL i (MAP CL_Expr_fvarTypeD (FST x)) = SOME e ==> CL_Expr_WScoped (0 + i) e` by
    (PairCases_on `x` >> gvs [] >>
     qpat_x_assum `CL_openPisAtFvars nP cvTa0.type 0 = SOME _`
       (mp_tac o MATCH_MP CL_Cached_openers_doms_WScoped) >> fs [blockrun_fvarTypeD_eq]) >>
  run_spec (PURE_REWRITE_RULE [blockrun_fvarTypeD_eq] CL_Cached_checkBlockDomsAtS_spec) >>
  first_x_assum (fn th => run_spec th) >>
  fs fuel_simps >> fuel_runs [blockrun_doms_ok, blockrun_agree_ok]
QED

(* Lean: ConLeche.Cached.checkBlockIndsS_spec  Verify_Cached_BlockRunC.lean:151 *)
Theorem CL_Cached_checkBlockIndsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (isRec:bool) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkBlockInds_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p isRec)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Env # CL_BlockShape) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkBlockInds_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p isRec) v))
Proof
  simp [CL_Triple_CheckCM_run] >> state_intro >>
  Cases_on `p.members` >> fs (CL_checkBlockInds_CheckCM_def :: state_simps) >>
  run_spec CL_Cached_checkBlockTeleS_spec >>
  PairCases_on `xx` >> gvs state_simps >>
  run_spec CL_Cached_checkBlockTelesS_spec >>
  run_spec CL_Cached_checkBlockAgreeS_spec >>
  fs (CL_checkBlockInds_FueledM_def :: fuel_simps) >>
  fuel_runs [blockrun_tele_ok, blockrun_teles_ok, blockrun_agree_ok]
QED

Theorem blockrun_structdoms_ok:
  !j. CL_FueledM_ok (CL_checkStructDomsAt_FueledM (CL_fueledOpsM mode) env off fvs doms j)
Proof
  Induct >> fuel_mono [CL_checkStructDomsAt_FueledM_def, LET_THM]
QED

Theorem blockrun_structsorts_ok:
  !j. CL_FueledM_ok (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env prop large s nP fvs idxArgs j)
Proof
  Induct >> fuel_mono [CL_checkStructFieldSortsI_FueledM_def, LET_THM]
QED

Theorem blockrun_sumctor_ok:
  CL_FueledM_ok (CL_checkSumCtor_FueledM (CL_fueledOpsM mode) env0 env n lps nP nIdx s prop large cv nF cvTa)
Proof
  fuel_mono [CL_checkSumCtor_FueledM_def, blockrun_constant_ok, blockrun_structdoms_ok,
             blockrun_structsorts_ok, LET_THM, pairTheory.FORALL_PROD]
QED

Theorem blockrun_sumctors_ok:
  !l. CL_FueledM_ok (CL_checkSumCtors_FueledM (CL_fueledOpsM mode) env0 env n lps nP nIdx s prop large cvTa l)
Proof
  Induct >> rpt gen_tac >> TRY (PairCases_on `h`) >>
  fuel_mono [CL_checkSumCtors_FueledM_def, blockrun_sumctor_ok]
QED

Theorem blockrun_ctors_ok:
  !l. CL_FueledM_ok (CL_checkBlockCtors_FueledM (CL_fueledOpsM mode) env0 env p l)
Proof
  Induct >> fuel_mono [CL_checkBlockCtors_FueledM_def, blockrun_sumctors_ok]
QED

(* Lean: ConLeche.Cached.checkBlockCtorsS_spec  Verify_Cached_BlockRunC.lean:159 *)
Theorem CL_Cached_checkBlockCtorsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(env0:CL_Env) (p:CL_BlockShape) (l:CL_MemberShape list) (s0:CL_Cached_CState).
       (!(x:CL_MemberShape). MEM x l ==> ~CL_Expr_hasFvar x.cvT.type) ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkBlockCtors_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env0 env p
            l)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkBlockCtors_FueledM (CL_fueledOpsM CL_CheckMode_verified) env0 env p l) v))
Proof
  gen_tac >> disch_tac >> gen_tac >> gen_tac >> Induct_on `l` >>
  simp [CL_Triple_CheckCM_run, CL_checkBlockCtors_CheckCM_def, CL_checkBlockCtors_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  state_intro >> fs state_simps >> gvs [] >>
  run_spec CL_Cached_checkSumCtorsS_spec >>
  first_x_assum (fn th => run_spec th) >>
  fs [] >> fuel_runs [blockrun_sumctors_ok, blockrun_ctors_ok]
QED
