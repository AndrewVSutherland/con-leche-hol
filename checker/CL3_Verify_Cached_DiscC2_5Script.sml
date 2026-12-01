Theory CL3_Verify_Cached_DiscC2_5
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
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Deep_1
  CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7
  CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11 CL3_Verify_Deep_12
  CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16 CL3_Verify_Deep_17
  CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC2_1 CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3
  CL3_Verify_Cached_DiscC2_4 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.unitLikeStructC_spec  Verify_Cached_DiscC2.lean:129 *)
Theorem CL_Cached_unitLikeStructC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(ulf:num) (ul':num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (ul' a0 a1)) ==>
       (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
          CL_Cached_CSOK mode eager env s0 ==>
          CL_Expr_WScoped d e ==>
          CL_Triple_CheckCM (CL_Cached_unitLikeLoopI mode (CL_mkFEnv env) eager f ulf d e)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (ul' d e) v)) ==>
       (!(d:num) (w:CL_Expr) (s0:CL_Cached_CState).
          CL_Cached_CSOK mode eager env s0 ==>
          CL_Expr_WScoped d w ==>
          CL_Triple_CheckCM (CL_Cached_unitLikeStructI mode (CL_mkFEnv env) eager f ulf d w)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK mode eager env s' /\
               CL_Cached_Runs (CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env) ul' env d w) v)))
Proof
  simp [Once CL_Cached_unitLikeStructI_def, CL_Cached_unitLikeShapeF_mkFEnv,
        CL_unitLikeStruct_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_unitLikeShape env w` >-
    simp [CL_Triple_CheckCM_run, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  PairCases_on `x` >> gvs [] >>
  `CL_Expr_WScoped d x0` by metis_tac [CL_unitLikeShape_WScoped] >>
  irule CL_Cached_unitLikeFieldsC_spec >> simp []
QED

Theorem disc2_fueled_calls_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)
Proof
  rw [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnf_mono, CL_inferTypeIO_mono, CL_isDefEqCore_mono]
QED

Theorem disc2_isProp_ok[local]:
  CL_FueledM_ok (CL_isPropType_FueledM (CL_fueledFns mode eager env) d e)
Proof
  simp [CL_isPropType_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [disc2_fueled_calls_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [disc2_fueled_calls_ok] >>
  gen_tac >> CASE_TAC >> simp [CL_FueledM_ok_def, CL_liftFueled_atF, CL_FueledM_pure_def]
QED

Theorem disc2_fields_ok[local]:
  (!d e. CL_FueledM_ok (ul d e)) ==>
  !n d e. CL_FueledM_ok (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul n d e)
Proof
  strip_tac >> Induct >> simp [CL_unitLikeFields_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_unitLikeFields_FueledM_def, CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [disc2_isProp_ok] >>
  gen_tac >> IF_CASES_TAC >> simp [] >>
  irule CL_FueledM_ok_bind >> simp [] >>
  gen_tac >> IF_CASES_TAC >> simp [CL_FueledM_ok_pure]
QED

Theorem disc2_struct_ok[local]:
  (!d e. CL_FueledM_ok (ul d e)) ==>
  CL_FueledM_ok (CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env) ul env d w)
Proof
  strip_tac >> simp [CL_unitLikeStruct_FueledM_def] >>
  CASE_TAC >> simp [CL_FueledM_ok_pure] >>
  PairCases_on `x` >> simp [disc2_fields_ok]
QED

Theorem disc2_loop_ok[local]:
  !n d e. CL_FueledM_ok (CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) env n d e)
Proof
  Induct >> simp [CL_unitLikeLoop_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >> simp [disc2_fueled_calls_ok] >>
  gen_tac >> CASE_TAC >> simp [disc2_struct_ok]
QED

Theorem disc2_runs_bind[local]:
  CL_FueledM_ok x /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  rw [CL_FueledM_ok_def, CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >> metis_tac [MAX_LE, LESS_EQ_REFL]
QED

Theorem disc2_runs_bind_state[local]:
  (?a. CL_FueledM_ok x /\ CL_FueledM_ok (k a) /\ CL_Cached_Runs x a /\
       CL_Cached_CSOK mode eager env s /\ CL_Cached_Runs (k a) b) ==>
  CL_Cached_CSOK mode eager env s /\ CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  strip_tac >> simp [] >> metis_tac [disc2_runs_bind]
QED

Theorem disc2_whnf_run[local]:
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d e /\
  CL_Cached_whnfI mode (CL_mkFEnv env) eager f d e s = CL_Except_ok (w,s') ==>
  CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d e) w /\
  CL_Expr_WScoped d w
Proof
  strip_tac >> drule CL_Cached_SSimC_whnf_spec >> simp [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem disc2_inst_run[local]:
  CL_Cached_CSOK mode eager env s /\ CL_Cached_inst1M body v k s = CL_Except_ok (w,s') ==>
  CL_Cached_CSOK mode eager env s' /\ w = CL_Expr_instantiate1 body v k
Proof
  strip_tac >> drule CL_Cached_inst1M_spec >> simp [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem disc2_open_scope[local]:
  CL_Expr_WScoped d (CL_Expr_forallE dom body) ==>
  CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0)
Proof
  simp [CL_Cached_wscoped_forallE_eq, CL_Cached_wscoped_open]
QED

(* Lean: ConLeche.Cached.unitLikeLoopC_spec  Verify_Cached_DiscC2.lean:148 *)
Theorem CL_Cached_unitLikeLoopC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (TT:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d TT ==>
       CL_Triple_CheckCM (CL_Cached_unitLikeLoopI mode (CL_mkFEnv env) eager f fuel d TT)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) env fuel d TT) v))
Proof
  ntac 4 gen_tac >> ntac 2 disch_tac >> Induct_on `fuel` >-
    simp [CL_Triple_CheckCM_run, Once CL_Cached_unitLikeLoopI_def,
          CL_unitLikeLoop_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  simp [CL_Triple_CheckCM_run, Once CL_Cached_unitLikeLoopI_def,
        Once CL_unitLikeLoop_FueledM_def, CL_StateT_bind_ok] >>
  rpt gen_tac >> ntac 2 disch_tac >> rpt gen_tac >>
  disch_then (qx_choose_then `w` (qx_choose_then `sw` strip_assume_tac)) >>
  drule_all_then strip_assume_tac disc2_whnf_run >>
  `!d w s0. CL_Cached_CSOK mode eager env s0 ==> CL_Expr_WScoped d w ==>
     CL_Triple_CheckCM (CL_Cached_unitLikeStructI mode (CL_mkFEnv env) eager f fuel d w)
       (\s. s = s0) (\v s'. CL_Cached_CSOK mode eager env s' /\
        CL_Cached_Runs (CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env)
          (CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) env fuel) env d w) v)` by
    (rpt strip_tac >> irule CL_Cached_unitLikeStructC_spec >>
     simp [disc2_loop_ok, CL_Triple_CheckCM_run]) >>
  match_mp_tac disc2_runs_bind_state >> qexists_tac `w` >> simp [disc2_fueled_calls_ok] >>
  Cases_on `w` >> gvs [Once CL_StateT_bind_ok, CL_Triple_CheckCM_run,
                      disc2_struct_ok, disc2_loop_ok] >>
  TRY (drule_all_then strip_assume_tac disc2_inst_run >> gvs [] >>
       drule_then assume_tac disc2_open_scope) >>
  TRY (qpat_assum `!d w s0. _ ==> _ ==> !v s'. CL_Cached_unitLikeStructI _ _ _ _ _ _ _ _ = _ ==> _`
    (drule_all_then strip_assume_tac)) >>
  TRY (qpat_assum `!d w s0. _ ==> _ ==> !v s'. CL_Cached_unitLikeLoopI _ _ _ _ _ _ _ _ = _ ==> _`
    (drule_all_then strip_assume_tac)) >>
  simp []
QED

Theorem disc2_inferIO_run[local]:
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d e /\
  CL_Cached_inferI mode (CL_mkFEnv env) eager f T d e s = CL_Except_ok (w,s') ==>
  CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d e) w /\
  CL_Expr_WScoped d w
Proof
  strip_tac >> drule CL_Cached_SSimC_inferIO_spec >> simp [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem disc2_defeq_run[local]:
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d a /\ CL_Expr_WScoped d b /\
  CL_Cached_defeqI mode (CL_mkFEnv env) eager f d a b s = CL_Except_ok (w,s') ==>
  CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d a b) w
Proof
  strip_tac >> drule CL_Cached_SSimC_defeq_spec >> simp [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem disc2_loop_run[local]:
  CL_Cached_SSimC mode eager env f /\ CL_EnvWF env /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d e /\
  CL_Cached_unitLikeLoopI mode (CL_mkFEnv env) eager f fuel d e s = CL_Except_ok (w,s') ==>
  CL_Cached_CSOK mode eager env s' /\
  CL_Cached_Runs (CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) env fuel d e) w
Proof
  strip_tac >> drule_all CL_Cached_unitLikeLoopC_spec >> simp [CL_Triple_CheckCM_run] >> metis_tac []
QED

fun disc2_solve tac = tac >> NO_TAC;

val disc2_ok_tac = rpt (FIRST [CHANGED_TAC (simp [disc2_fueled_calls_ok, disc2_loop_ok, CL_FueledM_ok_pure]),
                             match_mp_tac CL_FueledM_ok_bind, conj_tac, gen_tac, IF_CASES_TAC]);

Theorem disc2_runs_bind_exists[local]:
  (?a. CL_FueledM_ok x /\ CL_FueledM_ok (k a) /\
       CL_Cached_Runs x a /\ CL_Cached_Runs (k a) b) ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  metis_tac [disc2_runs_bind]
QED

fun disc2_at a = match_mp_tac disc2_runs_bind_exists >> qexists_tac a >>
  simp [] >> rpt conj_tac >> TRY (disc2_solve disc2_ok_tac);

(* Lean: ConLeche.Cached.structUnitCertC_spec  Verify_Cached_DiscC2.lean:166 *)
Theorem CL_Cached_structUnitCertC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_structUnitCertI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_structUnitCert_FueledM (CL_fueledFns mode eager env) env d a b) v))
Proof
  simp [CL_Triple_CheckCM_run, Once CL_Cached_structUnitCertI_def,
             CL_structUnitCert_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `ta` (qx_choose_then `sa` (CONJUNCTS_THEN2 assume_tac mp_tac))) >>
  drule_all_then strip_assume_tac disc2_inferIO_run >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `wta` (qx_choose_then `swa` (CONJUNCTS_THEN2 assume_tac mp_tac))) >>
  drule_all_then strip_assume_tac disc2_whnf_run >>
  Cases_on `CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a` >>
  simp [CL_StateT_pure_apply]
  >~ [`~v /\ _ ==> _`] >-
    (strip_tac >> gvs [] >> disc2_at `ta` >>
     disc2_at `wta` >> simp [CL_Cached_Runs_pure]) >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `r` (qx_choose_then `sr` (CONJUNCTS_THEN2 assume_tac mp_tac))) >>
  drule_all_then strip_assume_tac disc2_loop_run >>
  Cases_on `r` >> simp [CL_StateT_pure_apply] >-
    (simp [Once CL_StateT_bind_ok] >>
     disch_then (qx_choose_then `tb` (qx_choose_then `sb` (CONJUNCTS_THEN2 assume_tac mp_tac))) >>
     drule_all_then strip_assume_tac disc2_inferIO_run >>
     simp [Once CL_StateT_bind_ok] >>
     disch_then (qx_choose_then `wtb` (qx_choose_then `swb` (CONJUNCTS_THEN2 assume_tac mp_tac))) >>
     drule_all_then strip_assume_tac disc2_whnf_run >>
     Cases_on `CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b` >>
     simp [CL_StateT_pure_apply] >> strip_tac >>
     TRY (drule_all_then strip_assume_tac disc2_defeq_run) >> gvs [] >>
     disc2_at `ta` >> disc2_at `wta` >>
     disc2_at `T` >>
     disc2_at `tb` >> disc2_at `wtb` >>
     simp [CL_Cached_Runs_pure]) >>
  strip_tac >> gvs [] >> disc2_at `ta` >> disc2_at `wta` >> disc2_at `F` >> simp [CL_Cached_Runs_pure]
QED

(* Lean: ConLeche.Cached.projNodesC_spec  Verify_Cached_DiscC2.lean:182 *)
Theorem CL_Cached_projNodesC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (TT:CL_Name) (b:CL_Expr) (l:num list) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Triple_CheckCM (CL_Cached_projNodesI TT b l) (\(s:CL_Cached_CState). s = s0)
      (\(rs:CL_Expr list) (s':CL_Cached_CState).
         CL_Cached_CSOK mode eager env s' /\ rs = CL_Cached_projsOf TT b l)
Proof
  ntac 5 gen_tac >>
  `!l s. CL_Cached_projNodesI TT b l s = CL_Except_ok (CL_Cached_projsOf TT b l,s)` by
    (Induct >> simp [CL_Cached_projNodesI_def, CL_Cached_projsOf_def,
                     CL_StateT_bind_apply, CL_StateT_pure_apply, CL_Except_bind_simps]) >>
  simp [CL_Triple_CheckCM_run]
QED
