Theory CL3_Verify_Cached_DiscC2_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Core
  CLT3_Kernel_Error CLT3_Kernel_FEnv CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_Env CLT_Verify_EnvWF CLT_Verify_Shift CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CL_T3FEnvOk CL_T3TeleS CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC2_1 CL3_Verify_Cached_DiscC2_2
  CL3_Verify_Mono_3 CL_Verify_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem disc_prop_inputs_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeIO_mono, CL_whnf_mono]
QED

Theorem disc_prop_tail_ok[local]:
  CL_FueledM_ok
    (case w of
       CL_Expr_sort u => CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)
     | _ => CL_FueledM_pure F)
Proof
  Cases_on `w` >> simp [CL_FueledM_ok_pure] >>
  rename1 `CL_Level_isEquiv u CL_Level_zero` >>
  Cases_on `CL_Level_isEquiv u CL_Level_zero` >>
  simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem disc_prop_tail_spec[local]:
  CL_Cached_CSOK mode eager env s0 /\
  (case w of
     CL_Expr_sort u =>
       CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
       CL_StateT_bind (CL_Cached_isEquivLM u z) (\r. CL_liftFueled (CL_Str "level comparison") r))
   | _ => CL_StateT_pure F) s0 = CL_Except_ok (v,s') ==>
  CL_Cached_CSOK mode eager env s' /\
  CL_Cached_Runs
    (case w of
       CL_Expr_sort u => CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)
     | _ => CL_FueledM_pure F) v
Proof
  Cases_on `w` >> simp [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  simp [CL_StateT_bind_ok, CL_StateT_pure_apply] >> rpt strip_tac >>
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_isEquivLM_spec,
             SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_liftFueled_spec]
QED

Theorem disc_runs_bind_at[local]:
  !a x f v. CL_FueledM_ok x /\ (!b. CL_FueledM_ok (f b)) /\
    CL_Cached_Runs x a /\ CL_Cached_Runs (f a) v ==>
    CL_Cached_Runs (CL_FueledM_bind x f) v
Proof
  rpt strip_tac >> irule CL_Cached_Runs_bind >> metis_tac []
QED

(* Lean: ConLeche.Cached.isPropTypeC_spec  Verify_Cached_DiscC2.lean:82 *)
Theorem CL_Cached_isPropTypeC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (TT:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d TT ==>
       CL_Triple_CheckCM (CL_Cached_isPropTypeI mode (CL_mkFEnv env) eager f d TT)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_isPropType_FueledM (CL_fueledFns mode eager env) d TT) v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt strip_tac >>
  pop_assum mp_tac >>
  simp [Once CL_Cached_isPropTypeI_def, Once CL_StateT_bind_ok] >>
  disch_then (qx_choosel_then [`tt`, `s1`] strip_assume_tac) >>
  `CL_Cached_CSOK mode eager env s1 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d TT) tt /\
   CL_Expr_WScoped d tt` by
    metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_SSimC_inferIO_spec] >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choosel_then [`w`, `s2`] strip_assume_tac) >>
  `CL_Cached_CSOK mode eager env s2 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d tt) w` by
    metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_SSimC_whnf_spec] >>
  drule_all disc_prop_tail_spec >> strip_tac >>
  asm_simp_tac (srw_ss()) [CL_isPropType_FueledM_def] >>
  match_mp_tac (Q.ISPEC `tt:CL_Expr` disc_runs_bind_at) >>
  simp [disc_prop_inputs_ok] >>
  conj_tac >- (gen_tac >> irule CL_FueledM_ok_bind >> simp [disc_prop_inputs_ok, disc_prop_tail_ok]) >>
  match_mp_tac (Q.ISPEC `w:CL_Expr` disc_runs_bind_at) >>
  simp [disc_prop_inputs_ok, disc_prop_tail_ok]
QED

Theorem disc_prop_ok[local]:
  CL_FueledM_ok (CL_isPropType_FueledM (CL_fueledFns mode eager env) d e)
Proof
  rw [CL_isPropType_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [disc_prop_inputs_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [disc_prop_inputs_ok, disc_prop_tail_ok]
QED

Theorem disc_fields_tail_ok[local]:
  CL_FueledM_ok ul /\ CL_FueledM_ok m ==>
  CL_FueledM_ok (if b then m else CL_FueledM_bind ul (\c. if c then m else CL_FueledM_pure F))
Proof
  Cases_on `b` >> simp [] >> strip_tac >>
  irule CL_FueledM_ok_bind >> asm_simp_tac (srw_ss()) [] >>
  Cases >> asm_simp_tac (srw_ss()) [CL_FueledM_ok_pure]
QED

Theorem disc_fields_ok[local]:
  (!d e. CL_FueledM_ok (ul d e)) ==>
  !n d e. CL_FueledM_ok (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul n d e)
Proof
  strip_tac >> Induct >> simp [CL_unitLikeFields_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_unitLikeFields_FueledM_def, CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [disc_prop_ok] >>
  gen_tac >> irule disc_fields_tail_ok >> simp []
QED

Theorem disc_fields_inst_run[local]:
  CL_Cached_CSOK mode eager env s /\
  CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar d dom) 0) k s = CL_Except_ok (v,s') ==>
  ?s1. CL_Cached_CSOK mode eager env s1 /\
       k (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) s1 = CL_Except_ok (v,s')
Proof
  simp [CL_StateT_bind_ok] >>
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_inst1M_spec]
QED

(* Lean: ConLeche.Cached.unitLikeFieldsC_spec  Verify_Cached_DiscC2.lean:93 *)
Theorem CL_Cached_unitLikeFieldsC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(ulf:num) (ul':num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (ul' a0 a1)) ==>
       (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
          CL_Cached_CSOK mode eager env s0 ==>
          CL_Expr_WScoped d e ==>
          CL_Triple_CheckCM (CL_Cached_unitLikeLoopI mode (CL_mkFEnv env) eager f ulf d e)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (ul' d e) v)) ==>
       (!(n:num) (d:num) (t:CL_Expr) (s0:CL_Cached_CState).
          CL_Cached_CSOK mode eager env s0 ==>
          CL_Expr_WScoped d t ==>
          CL_Triple_CheckCM (CL_Cached_unitLikeFieldsI mode (CL_mkFEnv env) eager f ulf n d t)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul' n d t) v)))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> disch_tac >> Induct >-
    (ONCE_REWRITE_TAC [CL_Cached_unitLikeFieldsI_def] >>
     simp [CL_unitLikeFields_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq]) >>
  rpt gen_tac >>
  namedCases_on `t` ["i", "idx ty", "u", "nm us", "fnn arg", "ty bod", "dom body", "ty rhs bod", "lit", "nm idx obj"] >>
  ONCE_REWRITE_TAC [CL_Cached_unitLikeFieldsI_def] >>
  simp [CL_unitLikeFields_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Expr_WScoped_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  gvs [] >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >> simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choosel_then [`p`, `s1`] strip_assume_tac) >>
  `CL_Cached_CSOK mode eager env s1 /\
   CL_Cached_Runs (CL_isPropType_FueledM (CL_fueledFns mode eager env) d dom) p` by
    metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_isPropTypeC_spec] >>
  `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)` by
    metis_tac [CL_Expr_WScoped_instantiate1] >>
  `!s. CL_Cached_CSOK mode eager env s ==>
       CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar d dom) 0)
         (\e. CL_Cached_unitLikeFieldsI mode (CL_mkFEnv env) eager f ulf n (d + 1) e)
         s = CL_Except_ok (v,s') ==>
       CL_Cached_CSOK mode eager env s' /\
       CL_Cached_Runs (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul' n (d + 1)
         (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)) v` by
    (rpt strip_tac >> drule_all disc_fields_inst_run >> strip_tac >> metis_tac []) >>
  `CL_FueledM_ok (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul' n (d + 1)
     (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0))` by (irule disc_fields_ok >> simp []) >>
  sg `CL_Cached_CSOK mode eager env s' /\
      CL_Cached_Runs
        (if p then CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul' n (d + 1)
           (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)
         else CL_FueledM_bind (ul' d dom) (\c. if c then
           CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul' n (d + 1)
             (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) else CL_FueledM_pure F)) v`
  >- (Cases_on `p` >> fs [] >- metis_tac [] >>
      qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >> simp [Once CL_StateT_bind_ok] >>
      disch_then (qx_choosel_then [`b`, `s2`] strip_assume_tac) >>
      `CL_Cached_CSOK mode eager env s2 /\ CL_Cached_Runs (ul' d dom) b` by metis_tac [] >>
      `CL_Cached_CSOK mode eager env s' /\
       CL_Cached_Runs (if b then CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul' n (d + 1)
           (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) else CL_FueledM_pure F) v` by
        (Cases_on `b` >> fs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >> metis_tac []) >>
      asm_simp_tac (srw_ss()) [] >> match_mp_tac (Q.ISPEC `b:bool` disc_runs_bind_at) >> simp [] >>
      Cases >> simp [CL_FueledM_ok_pure]) >>
  asm_simp_tac (srw_ss()) [] >> match_mp_tac (Q.ISPEC `p:bool` disc_runs_bind_at) >> simp [disc_prop_ok] >>
  gen_tac >> irule disc_fields_tail_ok >> simp []
QED
