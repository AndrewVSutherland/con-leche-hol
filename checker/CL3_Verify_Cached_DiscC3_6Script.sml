Theory CL3_Verify_Cached_DiscC3_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_StateC
  CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvWF CLT_Verify_Shift CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_T3FEnvOk
  CL_T3TeleS CL_Kernel_Name_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7
  CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_DiscC2_1 CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3
  CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5 CL3_Verify_Cached_DiscC2_6 CL3_Verify_Cached_DiscC2_7
  CL3_Verify_Cached_DiscC2_8 CL3_Verify_Cached_DiscC2_9 CL3_Verify_EnvBound_1 CL3_Verify_Cached_DiscC3_1
  CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4 CL3_Verify_Cached_DiscC3_5
  CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_PairM_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun solve_tac ts = FIRST (map (fn t => t >> NO_TAC) ts);

Theorem disc3_fueled_fields[local]:
  (!c d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE d a b)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> rpt (conj_tac ORELSE strip_tac) >>
  TRY (solve_tac (map (fn th => irule th >> qexists_tac `f` >> simp [])
    [CL_whnfCore_mono, CL_whnf_mono, CL_inferTypeCore_mono,
     CL_isDefEqCore_mono, CL_inferTypeIO_mono])) >>
  qspecl_then [`mode`,`eager`,`env`,`f`,`f'`] mp_tac CL_pureFns_mono >>
  simp [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def] >> metis_tac []
QED

Theorem disc3_former_loop_ok[local]:
  (!d e. CL_FueledM_ok (wh d e)) ==>
  !n d e. CL_FueledM_ok (CL_formerSortLoop_FueledM wh d n e)
Proof
  strip_tac >> Induct >> simp [CL_formerSortLoop_FueledM_def] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

val field_ok = CONJUNCTS disc3_fueled_fields;
val fuel_ok = FIRST [solve_tac [simp (CL_FueledM_ok_pure :: field_ok)],
                    irule CL_FueledM_ok_bind >> conj_tac,
                    gen_tac, CHANGED_TAC BETA_TAC, BasicProvers.TOP_CASE_TAC, IF_CASES_TAC];

Theorem disc3_family_ok[local]:
  CL_FueledM_ok (CL_familyNeverZeroAt_FueledM
    (CL_fueledFns mode eager env).whnf cvT caps us)
Proof
  simp [CL_familyNeverZeroAt_FueledM_def, CL_formerNeverZeroAt_FueledM_def] >>
  rpt (FIRST [solve_tac [irule disc3_former_loop_ok >> simp field_ok], fuel_ok])
QED

val run_spec = SIMP_RULE bool_ss [CL_Triple_CheckCM_run];
fun open_spec th =
  if is_forall (concl th) then open_spec (SPEC_ALL th)
  else if is_imp (concl th) then open_spec (UNDISCH th) else th;

fun run_result th =
  let val opn = open_spec (run_spec th)
      val hs = hyp opn
      val h = valOf (List.find is_eq hs)
      val rest = List.filter (fn p => not (aconv h p)) hs
      val cond = list_mk_conj rest
      val result = foldl (fn (a,t) => PROVE_HYP a t) opn (CONJUNCTS (ASSUME cond))
      val imp = DISCH h (DISCH cond result)
      val fixed = free_vars (concl th)
      val vars = List.filter (fn v => not (List.exists (aconv v) fixed))
        (free_vars (concl imp))
  in GENL vars imp end;

fun run_from pat th = qpat_assum pat (fn h =>
  mp_tac (MATCH_MP (run_result th) h) >> impl_tac >- simp [] >> strip_tac);

val mtc_pure = [CL_StateT_pure_apply, CL_StateT_bind_pure,
  CL_Cached_mkAppNM_def, CL_Cached_MajorView_expr_stuck, CL_Cached_MajorView_OK_stuck,
  CL_Cached_ctorViewC_expr, CL_Cached_ctorViewC_OK, CL_FEnv_ok_mkFEnv,
  CL_Cached_wscopedBC_eq, CL_Cached_leafGuard_eq, CL_Expr_getAppArgsC_spec];

Theorem disc3_infer_whnf_run[local]:
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s0 /\
  CL_Expr_WScoped d i /\
  CL_Cached_inferI mode (CL_mkFEnv env) eager f T d i s0 = CL_Except_ok (tm,s1) /\
  CL_Cached_whnfI mode (CL_mkFEnv env) eager f d tm s1 = CL_Except_ok (tm',s2) ==>
  CL_Cached_CSOK mode eager env s2 /\ CL_Expr_WScoped d tm' /\
  CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d i) tm /\
  CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d tm) tm'
Proof
  strip_tac >>
  run_from `CL_Cached_inferI _ _ _ _ _ _ _ _ = _` CL_Cached_SSimC_inferIO_spec >>
  run_from `CL_Cached_whnfI _ _ _ _ _ _ _ = _` CL_Cached_SSimC_whnf_spec >> simp []
QED

Theorem disc3_runs_bind_eq[local]:
  !x a k. CL_Cached_Runs x a ==>
          CL_FueledM_ok x /\ (!v. CL_FueledM_ok (k v)) ==>
          !b. CL_Cached_Runs (CL_FueledM_bind x k) b <=> CL_Cached_Runs (k a) b
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  irule CL_Cached_Runs_bind_eq >> simp []
QED

fun runs_reduce ok (asl,w) =
  let val h = find_term (can (match_term ``CL_Cached_Runs (CL_FueledM_bind x k) b``)) w
      val [m,_] = snd (strip_comb h)
      val [x,k] = snd (strip_comb m)
      fun find a = case strip_comb a of (c,[y,_]) =>
        same_const c ``CL_Cached_Runs`` andalso aconv x y | _ => false
      val r = valOf (List.find find asl)
      val [_,v] = snd (strip_comb r)
      val th = MP (ISPECL [x,v,k] disc3_runs_bind_eq) (ASSUME r)
      val mono = prove (fst (dest_imp (concl th)), conj_tac >> ok)
  in simp [MP th mono] (asl,w) end;

val st_bind = qpat_x_assum `CL_StateT_bind _ _ _ = _`
  (strip_assume_tac o SIMP_RULE bool_ss [Once CL_StateT_bind_ok]);

val eta_ok = rpt (FIRST [solve_tac [simp [disc3_family_ok]],
  CHANGED_TAC (simp [CL_Cached_mtcEtaCont_FueledM_def]), fuel_ok]);

(* Lean: ConLeche.Cached.mtcEtaC_spec  Verify_Cached_DiscC3.lean:638 *)
Theorem CL_Cached_mtcEtaC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (major:CL_Expr) (TT:CL_Name) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (tbl:CL_ProjTable) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d major ==>
       ~CL_Expr_hasFvar cvT.type ==>
       ~CL_isCtorApp env major ==>
       CL_Triple_CheckCM (CL_Cached_mtcEtaI mode (CL_mkFEnv env) eager f d major TT cvT caps tbl)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Cached_MajorView) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_FueledM_bind ((CL_fueledFns mode eager env).inferIO d major)
                 (\(tm:CL_Expr).
                    CL_FueledM_bind ((CL_fueledFns mode eager env).whnf d tm)
                      (CL_Cached_mtcEtaCont_FueledM (CL_fueledFns mode eager env) d major TT cvT caps tbl)))
              (CL_Cached_MajorView_expr v) /\
            CL_Cached_MajorView_OK env v /\
            CL_Expr_WScoped d (CL_Cached_MajorView_expr v)))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_mtcEtaI_def] >> rpt (gen_tac ORELSE disch_tac) >>
  st_bind >> st_bind >> drule_all disc3_infer_whnf_run >> strip_tac >>
  runs_reduce eta_ok >> runs_reduce eta_ok >>
  fs [CL_Cached_mtcEtaCont_FueledM_def] >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (ty,_)` >>
  Cases_on `CL_Expr_getAppFn ty` >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  rename1 `CL_Expr_getAppFn ty = CL_Expr_const c us` >>
  IF_CASES_TAC >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  st_bind >>
  rename1 `CL_Cached_familyNeverZeroI _ _ _ _ _ _ _ _ = CL_Except_ok (nz,s3)` >>
  run_from `CL_Cached_familyNeverZeroI _ _ _ _ _ _ _ _ = _` CL_Cached_familyNeverZeroC_spec >>
  runs_reduce eta_ok >>
  Cases_on `nz:bool` >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  st_bind >>
  
  run_from `CL_Cached_projNodesI _ _ _ _ = _`
    (Q.SPECL [`mode`,`eager`,`env`] CL_Cached_projNodesC_spec) >>
  gvs (mtc_pure @ [CL_etaFabArgsE_def, CL_etaProjs_def, CL_Cached_projsOf_def]) >>
  IF_CASES_TAC >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  metis_tac [CL_Cached_wscoped_of_wscopedB]
QED

Theorem disc3_lift_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM s x)
Proof
  Cases_on `x` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem disc3_proof_irrel_ok[local]:
  CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b)
Proof
  simp [CL_proofIrrel_FueledM_def] >>
  rpt (FIRST [solve_tac [simp [disc3_lift_ok]], fuel_ok])
QED

val and_ok = rpt (FIRST [solve_tac [simp [disc3_proof_irrel_ok]],
  CHANGED_TAC (simp [CL_Cached_mtcAndCont_FueledM_def, CL_Cached_proofIrrelGate_FueledM_def,
                    CL_CheckMode_verifiedChecks_def]), fuel_ok]);

(* Lean: ConLeche.Cached.mtcAndC_spec  Verify_Cached_DiscC3.lean:653 *)
Theorem CL_Cached_mtcAndC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    (!(d:num) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (TT:CL_Name) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d major ==>
       ~CL_isCtorApp env major ==>
       CL_Triple_CheckCM
         (CL_Cached_mtcAndI CL_CheckMode_verified (CL_mkFEnv env) eager f d major rl cvj cnP TT)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Cached_MajorView) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_FueledM_bind ((CL_fueledFns CL_CheckMode_verified eager env).inferIO d major)
                 (\(tm:CL_Expr).
                    CL_FueledM_bind ((CL_fueledFns CL_CheckMode_verified eager env).whnf d tm)
                      (CL_Cached_mtcAndCont_FueledM CL_CheckMode_verified
                         (CL_fueledFns CL_CheckMode_verified eager env)
                         env
                         d
                         major
                         rl
                         cvj
                         cnP
                         TT)))
              (CL_Cached_MajorView_expr v) /\
            CL_Cached_MajorView_OK env v /\
            CL_Expr_WScoped d (CL_Cached_MajorView_expr v)))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_mtcAndI_def] >> rpt (gen_tac ORELSE disch_tac) >>
  st_bind >> st_bind >> drule_all disc3_infer_whnf_run >> strip_tac >>
  runs_reduce and_ok >> runs_reduce and_ok >>
  simp [CL_Cached_mtcAndCont_FueledM_def, CL_Cached_proofIrrelGate_FueledM_def,
        CL_CheckMode_verifiedChecks_def] >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (ty,_)` >>
  Cases_on `CL_Expr_getAppFn ty` >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  rename1 `CL_Expr_getAppFn ty = CL_Expr_const c us` >>
  IF_CASES_TAC >> gvs (CL_Cached_andRescueSlotsF_eq :: CL_Cached_Runs_pure_eq :: mtc_pure) >>
  st_bind >>
  run_from `CL_Cached_projNodesI _ _ _ _ = _`
    (Q.SPECL [`CL_CheckMode_verified`,`eager`,`env`] CL_Cached_projNodesC_spec) >>
  gvs (CL_Cached_projsOf_def :: mtc_pure) >>
  IF_CASES_TAC >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  qabbrev_tac `fab = CL_Expr_mkAppN (CL_Expr_const rl.ctor us)
      (CL_Expr_getAppArgs ty ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major])` >>
  `CL_Expr_WScoped d fab` by metis_tac [CL_Cached_wscoped_of_wscopedB] >>
  st_bind >> rename1 `CL_Cached_inferI _ _ _ _ T _ fab _ = CL_Except_ok (tf,s4)` >>
  run_from `CL_Cached_inferI _ _ _ _ T _ fab _ = _` CL_Cached_SSimC_inferIO_spec >>
  runs_reduce and_ok >> st_bind >>
  rename1 `CL_Cached_defeqI _ _ _ _ _ ty tf _ = CL_Except_ok (eq,s5)` >>
  run_from `CL_Cached_defeqI _ _ _ _ _ ty tf _ = _` CL_Cached_SSimC_defeq_spec >>
  runs_reduce and_ok >> Cases_on `eq:bool` >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure) >>
  fs [CL_Cached_certAtI_def, CL_CheckMode_verifiedChecks_def] >> st_bind >>
  rename1 `CL_Cached_proofIrrelI _ _ _ _ _ fab major _ = CL_Except_ok (pi,s6)` >>
  run_from `CL_Cached_proofIrrelI _ _ _ _ _ fab major _ = _` CL_Cached_proofIrrelC_spec >>
  runs_reduce and_ok >> Cases_on `pi:bool` >> gvs (CL_Cached_Runs_pure_eq :: mtc_pure)
QED

(* Lean: ConLeche.Cached.mtcBodyC_spec  Verify_Cached_DiscC3.lean:670 *)
Theorem CL_Cached_mtcBodyC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (major:CL_Expr) (isK:bool) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (TT:CL_Name) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d major ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       ~CL_isCtorApp env major ==>
       CL_Triple_CheckCM
         (CL_Cached_mtcBodyI CL_CheckMode_verified (CL_mkFEnv env) eager f d major isK rl cvj cnP TT cvT caps)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Cached_MajorView) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_Cached_mtcBodyP_FueledM CL_CheckMode_verified
                 (CL_fueledFns CL_CheckMode_verified eager env)
                 env
                 d
                 major
                 isK
                 rl
                 cvj
                 cnP
                 TT
                 cvT
                 caps)
              (CL_Cached_MajorView_expr v) /\
            CL_Cached_MajorView_OK env v /\
            CL_Expr_WScoped d (CL_Cached_MajorView_expr v)))
Proof
  rpt strip_tac >>
  fs [CL_Cached_mtcBodyI_def, CL_Cached_mtcBodyP_FueledM_def,
      CL_mkFEnv_findTableQ, CL_Triple_CheckCM_run] >>
  Cases_on `isK` >> fs [] >-
    metis_tac [SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_mtcKC_spec] >>
  Cases_on `CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps` >> fs [] >-
    (Cases_on `TT = CL_andName` >>
     fs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq,
         CL_Cached_MajorView_expr_stuck, CL_Cached_MajorView_OK_stuck] >>
     metis_tac [SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_mtcAndC_spec]) >>
  metis_tac [SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_mtcEtaC_spec,
             CL_Cached_EnvWF_indTy_closed]
QED

Theorem disc3_view_is_ctor[local]:
  CL_Cached_MajorView_isCtor (CL_Cached_ctorViewC (CL_mkFEnv env) i) <=>
  CL_isCtorApp env i
Proof
  mp_tac (Q.SPECL [`env`, `CL_Cached_ctorViewC (CL_mkFEnv env) i`]
    CL_Cached_MajorView_isCtor_of_OK) >> simp mtc_pure
QED

val mtc_stuck = solve_tac [simp [Once CL_majorToCtor_FueledM_def, CL_Cached_Runs_pure]];

(* Lean: ConLeche.Cached.majorToCtorC_spec  Verify_Cached_DiscC3.lean:683 *)
Theorem CL_Cached_majorToCtorC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM
         (CL_Cached_majorToCtorI CL_CheckMode_verified (CL_mkFEnv env) eager f d recName isK rules i)
         (\(s:CL_Cached_CState). s = s0)
         (\(m:CL_Cached_MajorView) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_majorToCtor_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
                 env
                 d
                 recName
                 isK
                 rules
                 i)
              (CL_Cached_MajorView_expr m) /\
            CL_Cached_MajorView_OK env m /\
            CL_Expr_WScoped d (CL_Cached_MajorView_expr m)))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_majorToCtorI_eq, CL_FEnv_ok_mkFEnv,
        CL_StateT_bind_pure, CL_mkFEnv_findQ, disc3_view_is_ctor] >>
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_isCtorApp env i` >> gvs mtc_pure >-
    simp (CL_Cached_Runs_pure :: CL_Cached_mtc_isCtor_FueledM :: field_ok) >>
  Cases_on `rules` >> gvs mtc_pure >> TRY mtc_stuck >>
  Cases_on `t` >> gvs mtc_pure >> TRY mtc_stuck >>
  Cases_on `CL_Env_findQ env h.ctor` >> gvs mtc_pure >> TRY mtc_stuck >>
  rename1 `CL_Env_findQ env h.ctor = SOME ci` >>
  Cases_on `ci` >> gvs mtc_pure >> TRY mtc_stuck >>
  rename1 `CL_Env_findQ env h.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT)` >>
  Cases_on `CL_Env_findQ env TT` >> gvs mtc_pure >> TRY mtc_stuck >>
  rename1 `CL_Env_findQ env TT = SOME ci` >>
  Cases_on `ci` >> gvs mtc_pure >> TRY mtc_stuck >>
  rename1 `CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps)` >>
  `CL_majorToCtor_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
    env d recName isK [h] i =
   CL_Cached_mtcBodyP_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
    env d i isK h cvj cnP TT cvT caps` by
    (irule CL_Cached_mtc_body_FueledM >> simp field_ok >> qexists_tac `cnF` >> simp []) >>
  gvs [] >>
  run_from `CL_Cached_mtcBodyI _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` CL_Cached_mtcBodyC_spec >> simp []
QED

Theorem disc3_lit_ctor[local]:
  CL_isCtorApp env e ==>
  CL_litMajorToCtor_FueledM r env d e = CL_FueledM_pure e
Proof
  Cases_on `e` >>
  simp [CL_litMajorToCtor_FueledM_def, CL_litToCtorIfNat_def,
        CL_isCtorApp_def, CL_Expr_getAppFn_def]
QED

Theorem disc3_lit_ok[local]:
  CL_FueledM_ok (CL_litMajorToCtor_FueledM (CL_fueledFns mode eager env) env d e)
Proof
  namedCases_on `e` ["", "", "", "", "", "", "", "", "lit", ""] >>
  simp [CL_litMajorToCtor_FueledM_def, CL_FueledM_ok_pure] >>
  Cases_on `lit` >> simp [CL_litMajorToCtor_FueledM_def, CL_FueledM_ok_pure] >>
  IF_CASES_TAC >> simp (CL_FueledM_ok_pure :: field_ok)
QED

Theorem disc3_major_ok[local]:
  CL_FueledM_ok (CL_majorToCtor_FueledM mode (CL_fueledFns mode eager env)
      env d recName isK rules i)
Proof
  simp [Once CL_majorToCtor_FueledM_def] >>
  rpt (FIRST [solve_tac [simp [disc3_family_ok, disc3_proof_irrel_ok]], fuel_ok])
QED

val prepare_ok = rpt (FIRST [solve_tac [simp [disc3_major_ok, disc3_lit_ok]], fuel_ok]);

val view_ctor = [CL_Cached_MajorView_isCtor_of_OK, CL_Cached_isCtorApp_of_isStrLit,
   CL_Cached_MajorView_isCtor_stuck];

Theorem disc3_prepare_tail[local]:
  CL_Cached_SSimC CL_CheckMode_verified eager env f /\ CL_EnvWF env /\
  CL_Cached_CSOK CL_CheckMode_verified eager env s0 /\
  CL_Cached_MajorView_OK env ve /\ CL_Expr_WScoped d (CL_Cached_MajorView_expr ve) /\
  (if CL_Cached_MajorView_isCtor ve /\ ~CL_Expr_isNatSuccApp (CL_Cached_MajorView_expr ve) then
      CL_StateT_pure ve
   else
      CL_StateT_bind (CL_Cached_whnfI CL_CheckMode_verified (CL_mkFEnv env) eager f d
        (CL_Cached_MajorView_expr ve)) (\major0.
      CL_StateT_bind (CL_Cached_litMajorToCtorI CL_CheckMode_verified (CL_mkFEnv env) eager f d major0)
       (\major1. CL_Cached_majorToCtorI CL_CheckMode_verified (CL_mkFEnv env) eager f d recName F rules major1)))
      s0 = CL_Except_ok (v,s') ==>
    CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
    CL_Cached_Runs
      (if CL_isCtorApp env (CL_Cached_MajorView_expr ve) /\ ~CL_Expr_isNatSuccApp (CL_Cached_MajorView_expr ve) then
         CL_FueledM_pure (CL_Cached_MajorView_expr ve)
       else CL_FueledM_bind ((CL_fueledFns CL_CheckMode_verified eager env).whnf d (CL_Cached_MajorView_expr ve))
          (\major0. CL_FueledM_bind (CL_litMajorToCtor_FueledM (CL_fueledFns CL_CheckMode_verified eager env)
              env d major0)
            (\major1. CL_majorToCtor_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
                env d recName F rules major1))) (CL_Cached_MajorView_expr v) /\
    CL_Cached_MajorView_OK env v /\ CL_Expr_WScoped d (CL_Cached_MajorView_expr v)
Proof
  strip_tac >>
  `CL_Cached_MajorView_isCtor ve <=> CL_isCtorApp env (CL_Cached_MajorView_expr ve)` by
    metis_tac [CL_Cached_MajorView_isCtor_of_OK] >>
  fs [] >> IF_CASES_TAC >> fs (CL_Cached_Runs_pure_eq :: mtc_pure) >> gvs [] >>
  st_bind >> st_bind >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (i0,s1)` >>
  run_from `CL_Cached_whnfI _ _ _ _ _ _ _ = _` CL_Cached_SSimC_whnf_spec >>
  runs_reduce prepare_ok >>
  rename1 `CL_Cached_litMajorToCtorI _ _ _ _ _ i0 s1 = CL_Except_ok (i1,s2)` >>
  run_from `CL_Cached_litMajorToCtorI _ _ _ _ _ _ _ = _` CL_Cached_litMajorToCtorC_spec >>
  runs_reduce prepare_ok >>
  run_from `CL_Cached_majorToCtorI _ _ _ _ _ _ F _ _ _ = _` CL_Cached_majorToCtorC_spec >> simp []
QED

(* Lean: ConLeche.Cached.prepareMajorC_spec  Verify_Cached_DiscC3.lean:695 *)
Theorem CL_Cached_prepareMajorC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM
         (CL_Cached_prepareMajorI CL_CheckMode_verified (CL_mkFEnv env) eager f d recName isK rules i)
         (\(s:CL_Cached_CState). s = s0)
         (\(m:CL_Cached_MajorView) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_prepareMajor_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
                 env
                 d
                 recName
                 isK
                 rules
                 i)
              (CL_Cached_MajorView_expr m) /\
            CL_Cached_MajorView_OK env m /\
            CL_Expr_WScoped d (CL_Cached_MajorView_expr m)))
Proof
  simp [CL_Triple_CheckCM_run, Once CL_Cached_prepareMajorI_def, CL_prepareMajor_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >> Cases_on `isK` >> gvs [] >-
   (run_from `CL_Cached_majorToCtorI _ _ _ _ _ _ T _ _ _ = _` CL_Cached_majorToCtorC_spec >>
    runs_reduce prepare_ok >> IF_CASES_TAC >> simp [disc3_lit_ctor, CL_Cached_Runs_pure]) >>
  Cases_on `CL_Expr_isStrLit i` >> gvs (mtc_pure @ view_ctor) >-
   (`CL_Cached_MajorView_OK env (CL_Cached_MajorView_stuck i)` by simp (mtc_pure @ view_ctor) >>
    `CL_Cached_Runs (CL_FueledM_pure i) i` by simp [CL_Cached_Runs_pure] >>
    runs_reduce prepare_ok >>
    mp_tac (Q.INST [`ve` |-> `CL_Cached_MajorView_stuck i`,`v` |-> `m`] disc3_prepare_tail) >>
    simp (mtc_pure @ view_ctor)) >>
  st_bind >> rename1 `CL_Cached_majorToCtorI _ _ _ _ _ _ F _ i s0 = CL_Except_ok (ve,s1)` >>
  run_from `CL_Cached_majorToCtorI _ _ _ _ _ _ F _ _ _ = _` CL_Cached_majorToCtorC_spec >>
  runs_reduce prepare_ok >>
  mp_tac (Q.INST [`v` |-> `m`, `s0` |-> `s1`] disc3_prepare_tail) >>
  simp []
QED
