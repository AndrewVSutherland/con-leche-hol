Theory CL3_Verify_Cached_GenRecC_26
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_RecCheck CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
  CL3_Verify_Cached_GenRecC_25 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem streamRulesShape_fuel_ok[local]:
  !rs cs rec. CL_FueledM_ok (CL_streamRulesShape_FueledM rec rs cs)
Proof
  Induct >> Cases_on `cs` >>
  simp [CL_streamRulesShape_FueledM_def, CL_FueledM_ok_pure,
        CL_FueledM_ok_throw] >> rw [] >>
  irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_throw]
QED

fun stream_post spec run =
  let val (v,s) = pairSyntax.dest_pair (rand (rhs (concl run)))
      val th = SPECL [v,s] (PURE_REWRITE_RULE [CL_Triple_CheckCM_run] spec)
  in BETA_RULE (MP th run) end;

fun stream_env_from_goal asl =
  let val wf = ASSUME (valOf (List.find (fn t => is_comb t andalso aconv (rator t) ``CL_EnvWF``) asl))
  in (rand (concl wf), wf) end;

fun stream_use_run spec run (asl,w) =
  let val (_,args) = strip_comb (lhs (concl run))
      val st = List.last args
      val (env,wf) = stream_env_from_goal asl
      val cs = ASSUME (list_mk_comb (``CL_Cached_CSOK``,
        [``CL_CheckMode_verified``, ``F``, env, st]))
  in (MAP_EVERY assume_tac (CONJUNCTS (stream_post (spec env wf args cs) run))) (asl,w)
  end;

(* Lean's FueledM subtype guarantees these monotonicity facts implicitly. *)
Theorem stream_fueled_ops_ok[local]:
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)) /\
  (!mode env d a b. CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b))
Proof
  rw [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

Theorem stream_fueled_cond_ok[local]:
  CL_FueledM_ok x /\ CL_FueledM_ok y ==> CL_FueledM_ok (if b then x else y)
Proof
  Cases_on `b` >> simp []
QED

Theorem stream_fueled_unwrap_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM oopt e)
Proof
  Cases_on `oopt` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure,
                          CL_FueledM_ok_throw]
QED

fun stream_fuel_tac ths =
  rpt (FIRST [CHANGED_TAC (asm_simp_tac (srw_ss())
                  (stream_fueled_ops_ok :: stream_fueled_unwrap_ok ::
                   CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: ths)),
              MATCH_MP_TAC CL_FueledM_ok_bind,
              MATCH_MP_TAC stream_fueled_cond_ok, GEN_TAC, CONJ_TAC]);

Theorem stream_recDomsAt_fuel_ok[local]:
  !k mode env rec sfvs gfvs j.
    CL_FueledM_ok (CL_recDomsAt_FueledM (CL_fueledOpsM mode) env rec sfvs gfvs j k)
Proof
  Induct >> simp [Once CL_recDomsAt_FueledM_def, CL_FueledM_ok_pure] >>
  stream_fuel_tac []
QED

Theorem stream_recTyOpened_fuel_ok[local]:
  CL_FueledM_ok (CL_recTyOpened_FueledM (CL_fueledOpsM mode) env rec n ss gg)
Proof
  namedCases_on `ss` ["", "sp"] >> namedCases_on `gg` ["", "gp"] >>
  TRY (PairCases_on `sp`) >> TRY (PairCases_on `gp`) >>
  simp [CL_recTyOpened_FueledM_def, CL_FueledM_ok_throw] >>
  stream_fuel_tac [stream_recDomsAt_fuel_ok]
QED

Theorem stream_recTyCheck_fuel_ok[local]:
  CL_FueledM_ok (CL_recTyCheck_FueledM (CL_fueledOpsM mode) fe rec lps n s g)
Proof
  simp [CL_recTyCheck_FueledM_def] >> stream_fuel_tac [stream_recTyOpened_fuel_ok]
QED

Theorem stream_ruleAgree_fuel_ok[local]:
  CL_FueledM_ok (CL_ruleAgree_FueledM (CL_fueledOpsM mode) fe rec ctor lps s g)
Proof
  simp [CL_ruleAgree_FueledM_def] >> stream_fuel_tac []
QED

Theorem stream_ruleBinds_fuel_ok[local]:
  CL_FueledM_ok (CL_ruleBinds_FueledM rec rP r)
Proof
  simp [CL_FueledM_ok_def, CL_ruleBinds_datF]
QED

Theorem stream_rulesCheck_fuel_ok[local]:
  !rs gs mode fe rec lps rP.
    CL_FueledM_ok (CL_streamRulesCheck_FueledM (CL_fueledOpsM mode) fe rec lps rP rs gs)
Proof
  Induct >> Cases_on `gs` >> simp [Once CL_streamRulesCheck_FueledM_def] >>
  stream_fuel_tac [stream_ruleBinds_fuel_ok, stream_ruleAgree_fuel_ok]
QED

Theorem stream_recCheck_fuel_ok[local]:
  CL_FueledM_ok (CL_streamRecCheck_FueledM (CL_fueledOpsM mode) fe rc g)
Proof
  simp [CL_streamRecCheck_FueledM_def, CL_streamRecCompare_FueledM_def] >>
  stream_fuel_tac [streamRulesShape_fuel_ok, stream_recTyCheck_fuel_ok, stream_rulesCheck_fuel_ok]
QED

Theorem stream_recsCheck_fuel_ok[local]:
  !recs out mode fe.
    CL_FueledM_ok (CL_streamRecsCheck_FueledM (CL_fueledOpsM mode) fe recs out)
Proof
  Induct >> Cases_on `out` >> simp [Once CL_streamRecsCheck_FueledM_def] >>
  stream_fuel_tac [stream_recCheck_fuel_ok]
QED

(* Lean: ConLeche.Cached.streamRecCheckS_spec  Verify_Cached_GenRecC.lean:911 *)
Theorem CL_Cached_streamRecCheckS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_streamRecCheck_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            rc
            g)
         (\(st:CL_Cached_CState). st = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_streamRecCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) rc g)
              v))
Proof
  simp [CL_Triple_CheckCM_def, CL_streamRecCheck_CheckCM_def,
        CL_StateT_bind_ok] >>
  rpt strip_tac >> gvs [] >>
  Cases_on `CL_streamNestedOk rc.cvR.type rc.mI rc.rP
              (CL_generatedFire (FST (SND g)) rc.rP)` >>
  gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  qpat_assum `CL_streamRulesShape_CheckCM _ _ _ _ = _`
    (stream_use_run (fn env => fn _ => fn args => fn cs =>
      MP (SPECL ([``CL_CheckMode_verified``,env] @ args)
        CL_Cached_streamRulesShapeS_spec) cs)) >>
  qpat_assum `CL_streamRecCompare_CheckCM _ _ _ _ _ = _`
    (stream_use_run (fn _ => fn wf => fn args => fn cs =>
      MP (SPECL (List.drop (args,2)) (MATCH_MP CL_Cached_streamRecCompareS_spec wf)) cs)) >>
  gvs [CL_streamRecCheck_FueledM_def, CL_Cached_Runs_def,
       CL_FueledM_bind_def, CL_Except_bind_ok, CL_streamRulesShape_datF] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.streamRecsCheckS_spec  Verify_Cached_GenRecC.lean:923 *)
Theorem CL_Cached_streamRecsCheckS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_streamRecsCheck_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            recs
            out)
         (\(st:CL_Cached_CState). st = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_streamRecsCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) recs out)
              v))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `recs` >>
  Cases_on `out` >>
  simp [CL_Triple_CheckCM_run, Once CL_streamRecsCheck_CheckCM_def,
        Once CL_streamRecsCheck_FueledM_def, CL_StateT_throw_apply,
        CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_StateT_bind_ok] >>
  rpt strip_tac >> gvs [] >>
  qpat_assum `CL_streamRecCheck_CheckCM _ _ _ _ _ = _`
    (stream_use_run (fn _ => fn wf => fn args => fn cs =>
      MP (SPECL (List.drop (args,2)) (MATCH_MP CL_Cached_streamRecCheckS_spec wf)) cs)) >>
  qpat_assum `CL_streamRecsCheck_CheckCM _ _ _ _ _ = _` (fn run =>
    first_assum (fn ih => stream_use_run (fn _ => fn _ => fn args => fn cs =>
      MP (SPECL (List.drop (args,3)) ih) cs) run)) >>
  simp [] >>
  irule CL_Cached_Runs_bind >>
  simp [stream_recCheck_fuel_ok, stream_recsCheck_fuel_ok] >>
  qexists_tac `()` >> simp []
QED
