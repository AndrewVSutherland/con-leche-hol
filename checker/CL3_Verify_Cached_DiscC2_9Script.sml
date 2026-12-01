Theory CL3_Verify_Cached_DiscC2_9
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
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_CoreDefs_1
  CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC2_1
  CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3 CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5
  CL3_Verify_Cached_DiscC2_6 CL3_Verify_Cached_DiscC2_7 CL3_Verify_Cached_DiscC2_8
  CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* FueledM carries monotonicity in Lean; successful bind composition
   needs it explicitly in HOL. *)
Theorem disc9_core_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d a) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d a) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeIO_mono, CL_whnf_mono, CL_isDefEqCore_mono]
QED

val TOP_CASE_TAC = BasicProvers.TOP_CASE_TAC;

val disc9_struct_ok =
  REPEAT (FIRST [CHANGED_TAC (fs [disc9_core_ok, CL_FueledM_ok_pure]),
                 irule CL_FueledM_ok_bind, conj_tac, gen_tac,
                 COND_CASES_TAC, TOP_CASE_TAC]);

Theorem disc9_defEqList_ok:
  !xs ys. CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d xs ys)
Proof
  Induct >> Cases_on `ys` >> simp [Once CL_defEqList_FueledM_def] >> disc9_struct_ok
QED

Theorem disc9_lift_ok:
  CL_FueledM_ok (CL_liftFueled_FueledM msg opt)
Proof
  simp [CL_FueledM_ok_def, CL_liftFueled_atF]
QED

Theorem disc9_etaWith_ok:
  CL_FueledM_ok (CL_structEtaCertWith_FueledM (CL_fueledFns mode eager env) env d a b t)
Proof
  simp [CL_structEtaCertWith_FueledM_def] >>
  REPEAT (FIRST [CHANGED_TAC (fs [disc9_defEqList_ok, disc9_lift_ok, CL_FueledM_ok_pure]),
                 irule CL_FueledM_ok_bind, conj_tac, gen_tac,
                 COND_CASES_TAC, TOP_CASE_TAC]) >>
  simp [disc9_defEqList_ok, CL_FueledM_ok_pure]
QED

val disc9_ok =
  REPEAT (FIRST [CHANGED_TAC (fs [disc9_core_ok, CL_FueledM_ok_pure, disc9_etaWith_ok]),
                 irule CL_FueledM_ok_bind, conj_tac, gen_tac,
                 COND_CASES_TAC, TOP_CASE_TAC]);

val disc9_run_simps = [CL_Triple_CheckCM_run, CL_StateT_bind_pure,
  CL_Cached_etaCtorShapeC_eq, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq];

(* Specialize each simulation spec at its actual intermediate run. *)
fun disc9_apply th (g as (asl,c)) =
  let
    fun consume th =
      if boolSyntax.is_imp (concl th) then
        let val (p,_) = boolSyntax.dest_imp (concl th)
            val fact = List.find (aconv p) asl
        in case fact of
             SOME t => consume (MP th (ASSUME t))
           | NONE => raise Fail ("Missing assumption: " ^ term_to_string p)
        end
      else th
  in strip_assume_tac (th consume) g end;

fun disc9_spec th args out =
  qpat_assum `CL_Cached_SSimC _ _ _ _` (fn ih =>
    disc9_apply (fn consume =>
      MATCH_MP th ih |> consume |> Q.SPECL args |> consume |>
      SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] |> Q.SPECL out |> consume));

fun disc9_join ok witness =
  irule CL_Cached_Runs_bind >> rpt conj_tac >> TRY (qexists_tac witness) >> simp [CL_Cached_Runs_pure] >>
  rpt conj_tac >> TRY (ok >> NO_TAC);

(* Lean: ConLeche.Cached.structEtaFullC_spec  Verify_Cached_DiscC2.lean:329 *)
Theorem CL_Cached_structEtaFullC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_structEtaFullI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_structEtaFull_FueledM (CL_fueledFns mode eager env) env d a b) v))
Proof
  rpt strip_tac >>
  fs [Once CL_Cached_structEtaFullI_def, CL_structEtaFull_FueledM_def,
      CL_Triple_CheckCM_run, CL_StateT_bind_pure, CL_Cached_etaCtorShapeC_eq] >>
  rpt gen_tac >> Cases_on `CL_etaCtorShape env a` >> gvs disc9_run_simps >>
  simp [CL_StateT_bind_ok] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  gvs [] >>
  rename1 `CL_Cached_inferI _ _ _ _ T _ b _ = CL_Except_ok (tb,sb)` >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ tb sb = CL_Except_ok (wtb,sw)` >>
  rename1 `CL_Cached_structEtaCertWithI _ _ _ _ _ a b wtb sw = CL_Except_ok (v,sf)` >>
  disc9_spec CL_Cached_SSimC_inferIO_spec [`s0`,`d`,`b`] [`tb`,`sb`] >>
  disc9_spec CL_Cached_SSimC_whnf_spec [`sb`,`d`,`tb`] [`wtb`,`sw`] >>
  disc9_spec CL_Cached_structEtaCertWithC_spec [`d`,`a`,`b`,`wtb`,`sw`] [`v`,`sf`] >>
  simp [] >> disc9_join disc9_ok `tb` >> disc9_join disc9_ok `wtb`
QED

(* Lean: ConLeche.Cached.structEtaExpandC_spec  Verify_Cached_DiscC2.lean:339 *)
Theorem CL_Cached_structEtaExpandC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Expr_WScoped d t ==>
       CL_Triple_CheckCM (CL_Cached_structEtaExpandI mode (CL_mkFEnv env) eager f k d a b t)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_structEtaExpand_FueledM (CL_fueledFns mode eager env) env k d a b t) v))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `k` >-
    simp [Once CL_Cached_structEtaExpandI_def, Once CL_structEtaExpand_FueledM_def,
          CL_Cached_structEtaFullC_spec] >>
  rpt gen_tac >> Cases_on `t` >>
  simp ([Once CL_Cached_structEtaExpandI_def, Once CL_structEtaExpand_FueledM_def] @ disc9_run_simps) >>
  simp [CL_StateT_bind_ok] >> rpt strip_tac >> gvs [] >>
  rename1 `CL_Cached_inst1M body (CL_Expr_fvar d dom) 0 s0 = CL_Except_ok (body1,s1)` >>
  qpat_assum `CL_Cached_CSOK mode eager env s0` (fn hs =>
    disc9_apply (fn consume =>
      MATCH_MP CL_Cached_inst1M_spec hs |> Q.SPECL [`body`, `CL_Expr_fvar d dom`, `0`] |>
      SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] |> Q.SPECL [`body1`,`s1`] |> consume)) >>
  gvs [CL_Cached_wscoped_forallE_eq, CL_Triple_CheckCM_run] >>
  first_x_assum (qspecl_then [`d + 1`, `CL_Expr_app a (CL_Expr_fvar d dom)`,
    `CL_Expr_app b (CL_Expr_fvar d dom)`, `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`, `s1`] mp_tac) >>
  simp [CL_Cached_wscoped_app_eq, CL_Cached_wscoped_fvar_eq,
        CL_Cached_wscoped_succ, CL_Cached_wscoped_open]
QED

Theorem disc9_etaFull_ok:
  CL_FueledM_ok (CL_structEtaFull_FueledM (CL_fueledFns mode eager env) env d a b)
Proof
  simp [CL_structEtaFull_FueledM_def] >> disc9_ok
QED

Theorem disc9_etaExpand_ok:
  !k d a b t. CL_FueledM_ok (CL_structEtaExpand_FueledM (CL_fueledFns mode eager env) env k d a b t)
Proof
  Induct >> simp [Once CL_structEtaExpand_FueledM_def, disc9_etaFull_ok] >>
  rpt gen_tac >> Cases_on `t` >>
  fs [Once CL_structEtaExpand_FueledM_def, CL_FueledM_ok_pure]
QED

val disc9_ok_eta =
  REPEAT (FIRST [CHANGED_TAC (fs [disc9_core_ok, CL_FueledM_ok_pure,
                          disc9_etaFull_ok, disc9_etaExpand_ok]),
                 irule CL_FueledM_ok_bind, conj_tac, gen_tac,
                 COND_CASES_TAC, TOP_CASE_TAC]);

Theorem disc9_etaCert_ok:
  CL_FueledM_ok (CL_structEtaCert_FueledM (CL_fueledFns mode eager env) env d a b)
Proof
  simp [CL_structEtaCert_FueledM_def] >> disc9_ok_eta
QED

(* Lean: ConLeche.Cached.structEtaCertC_spec  Verify_Cached_DiscC2.lean:363 *)
Theorem CL_Cached_structEtaCertC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_structEtaCertI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_structEtaCert_FueledM (CL_fueledFns mode eager env) env d a b) v))
Proof
  rpt strip_tac >>
  fs ([Once CL_Cached_structEtaCertI_def, CL_structEtaCert_FueledM_def,
       CL_Cached_etaCtorPartialC_eq] @ disc9_run_simps) >>
  Cases_on `CL_etaCtorShape env a` >> simp [] >-
    (rpt (gen_tac ORELSE disch_tac) >>
     rename1 `CL_Cached_structEtaFullI _ _ _ _ _ a b s0 = CL_Except_ok (v,sf)` >>
     disc9_spec CL_Cached_structEtaFullC_spec [`d`,`a`,`b`,`s0`] [`v`,`sf`] >> simp []) >>
  Cases_on `CL_etaCtorPartial env a` >> Cases_on `CL_Expr_ioNeutral b` >>
  simp (disc9_run_simps @ [CL_StateT_bind_ok]) >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> gvs [] >>
  rename1 `CL_Cached_inferI _ _ _ _ T _ a s0 = CL_Except_ok (ta,sa)` >>
  rename1 `CL_Cached_inferI _ _ _ _ T _ b sa = CL_Except_ok (tb,sb)` >>
  rename1 `CL_Cached_defeqI _ _ _ _ _ tb ta sb = CL_Except_ok (r,sr)` >>
  disc9_spec CL_Cached_SSimC_inferIO_spec [`s0`,`d`,`a`] [`ta`,`sa`] >>
  disc9_spec CL_Cached_SSimC_inferIO_spec [`sa`,`d`,`b`] [`tb`,`sb`] >>
  disc9_spec CL_Cached_SSimC_defeq_spec [`sb`,`d`,`tb`,`ta`] [`r`,`sr`] >>
  Cases_on `r` >> gvs disc9_run_simps >-
    (rename1 `CL_Cached_structEtaExpandI _ _ _ _ k _ a b ta sr = CL_Except_ok (v,sf)` >>
     disc9_spec CL_Cached_structEtaExpandC_spec [`k`,`d`,`a`,`b`,`ta`,`sr`] [`v`,`sf`] >>
     simp [] >> disc9_join disc9_ok_eta `ta` >> disc9_join disc9_ok_eta `tb` >>
     disc9_join disc9_ok_eta `T`) >>
  disc9_join disc9_ok_eta `ta` >> disc9_join disc9_ok_eta `tb` >> disc9_join disc9_ok_eta `F`
QED

fun disc9_mono_step extra =
  REPEAT (FIRST [CHANGED_TAC (fs (extra @ [disc9_core_ok, CL_FueledM_ok_pure, disc9_lift_ok])),
                 irule CL_FueledM_ok_bind, conj_tac, gen_tac,
                 COND_CASES_TAC, TOP_CASE_TAC]);

Theorem disc9_proofIrrel_ok:
  CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b)
Proof
  simp [CL_proofIrrel_FueledM_def] >> disc9_mono_step []
QED

Theorem disc9_isProp_ok:
  CL_FueledM_ok (CL_isPropType_FueledM (CL_fueledFns mode eager env) d t)
Proof
  simp [CL_isPropType_FueledM_def] >> disc9_mono_step []
QED

Theorem disc9_unitFields_ok:
  (!d t. CL_FueledM_ok (ul d t)) ==>
  !n d t. CL_FueledM_ok (CL_unitLikeFields_FueledM (CL_fueledFns mode eager env) ul n d t)
Proof
  disch_tac >> Induct >> simp [Once CL_unitLikeFields_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `t` >> simp [Once CL_unitLikeFields_FueledM_def] >>
  disc9_mono_step [disc9_isProp_ok]
QED

Theorem disc9_unitStruct_ok:
  (!d t. CL_FueledM_ok (ul d t)) ==>
  CL_FueledM_ok (CL_unitLikeStruct_FueledM (CL_fueledFns mode eager env) ul env d t)
Proof
  strip_tac >> simp [CL_unitLikeStruct_FueledM_def] >> TOP_CASE_TAC >>
  TRY TOP_CASE_TAC >> fs [CL_FueledM_ok_pure, disc9_unitFields_ok]
QED

Theorem disc9_unitLoop_ok:
  !n d t. CL_FueledM_ok (CL_unitLikeLoop_FueledM (CL_fueledFns mode eager env) env n d t)
Proof
  Induct >> simp [Once CL_unitLikeLoop_FueledM_def] >>
  disc9_mono_step [disc9_unitStruct_ok]
QED

Theorem disc9_unitCert_ok:
  CL_FueledM_ok (CL_structUnitCert_FueledM (CL_fueledFns mode eager env) env d a b)
Proof
  simp [CL_structUnitCert_FueledM_def] >> disc9_mono_step [disc9_unitLoop_ok]
QED

val disc9_ok_stuck = disc9_mono_step [disc9_etaCert_ok, disc9_unitCert_ok,
                                    disc9_proofIrrel_ok, CL_Cached_Runs_pure];

(* Lean: ConLeche.Cached.stuckIrrelC_spec  Verify_Cached_DiscC2.lean:373 *)
Theorem CL_Cached_stuckIrrelC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_stuckIrrelI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_stuckIrrel_FueledM (CL_fueledFns mode eager env) env d a b) v))
Proof
  rpt strip_tac >>
  fs [Once CL_Cached_stuckIrrelI_def, CL_stuckIrrel_FueledM_def, CL_Triple_CheckCM_run] >>
  rpt gen_tac >> simp [Once CL_StateT_bind_ok] >>
  disch_then strip_assume_tac >>
  rename1 `CL_Cached_structEtaCertI _ _ _ _ _ a b s0 = CL_Except_ok (r,sr)` >>
  disc9_spec CL_Cached_structEtaCertC_spec [`d`,`a`,`b`,`s0`] [`r`,`sr`] >>
  Cases_on `r` >> gvs disc9_run_simps >-
    (disc9_join disc9_ok_stuck `T`) >>
  qpat_x_assum `CL_StateT_bind _ _ sr = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >> disch_then strip_assume_tac >>
  rename1 `CL_Cached_structEtaCertI _ _ _ _ _ b a sr = CL_Except_ok (r,su)` >>
  disc9_spec CL_Cached_structEtaCertC_spec [`d`,`b`,`a`,`sr`] [`r`,`su`] >>
  Cases_on `r` >> gvs disc9_run_simps >-
    (disc9_join disc9_ok_stuck `F` >>
     disc9_join disc9_ok_stuck `T`) >>
  qpat_x_assum `CL_StateT_bind _ _ su = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >> disch_then strip_assume_tac >>
  rename1 `CL_Cached_structUnitCertI _ _ _ _ _ a b su = CL_Except_ok (r,ss)` >>
  disc9_spec CL_Cached_structUnitCertC_spec [`d`,`a`,`b`,`su`] [`r`,`ss`] >>
  Cases_on `r` >> gvs disc9_run_simps >-
    (disc9_join disc9_ok_stuck `F` >>
     disc9_join disc9_ok_stuck `F` >>
     disc9_join disc9_ok_stuck `T`) >>
  rename1 `CL_Cached_proofIrrelI _ _ _ _ _ a b ss = CL_Except_ok (v,sf)` >>
  disc9_spec CL_Cached_proofIrrelC_spec [`d`,`a`,`b`,`ss`] [`v`,`sf`] >>
  simp [] >>
  disc9_join disc9_ok_stuck `F` >>
  disc9_join disc9_ok_stuck `F` >>
  disc9_join disc9_ok_stuck `F`
QED
