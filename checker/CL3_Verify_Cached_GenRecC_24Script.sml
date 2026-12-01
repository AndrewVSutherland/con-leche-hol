Theory CL3_Verify_Cached_GenRecC_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Cached_CheckerC CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase CLT_Verify_EnvWF
  CLT_Verify_Shift CLT3_Cached_StateC CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CLT_Kernel_ExprOps CLT3_Kernel_ExprOps
  CLT_Kernel_Level CLT3_Kernel_Inductives_RecCheck CL_Kernel_Expr_2 CLT3_Kernel_Inductives_BlockShape
  CL_Kernel_Name_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_BridgeCS3_1
  CL3_Verify_Cached_BridgeCS3_2 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10
  CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
  CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16
  CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19
  CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22
  CL3_Verify_Cached_GenRecC_23 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genrec24_runs_pure[local]:
  CL_Cached_Runs (CL_FueledM_pure a) a
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_pure_def]
QED

Theorem genrec24_runs_bind[local]:
  CL_Cached_Runs m a ==>
  CL_FueledM_ok m /\ CL_FueledM_ok (f a) /\ CL_Cached_Runs (f a) b ==>
  CL_Cached_Runs (CL_FueledM_bind m f) b
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def,
        CL_Except_bind_ok] >> rpt strip_tac >>
  rename1 `m fm = CL_Except_ok a` >>
  rename1 `f a fnn = CL_Except_ok b` >>
  qexists_tac `MAX fm fnn` >> qexists_tac `a` >>
  conj_tac
  >- (qpat_x_assum `!ff ff' v. _ ==> m ff' = _`
        (qspecl_then [`fm`, `MAX fm fnn`, `a`] mp_tac) >> simp [MAX_LE])
  >> qpat_x_assum `!ff ff' v. _ ==> f a ff' = _`
       (qspecl_then [`fnn`, `MAX fm fnn`, `b`] mp_tac) >> simp [MAX_LE]
QED

Theorem genrec24_ops_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d e e')
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

Theorem genrec24_throw_bind[local]:
  (CL_StateT_bind (CL_StateT_throw e) f = CL_StateT_throw e) /\
  (CL_FueledM_bind (CL_FueledM_throw e) g = CL_FueledM_throw e) /\
  (CL_FueledM_bind (CL_FueledM_pure a) g = g a)
Proof
  simp [FUN_EQ_THM, CL_StateT_bind_apply, CL_StateT_throw_apply,
        CL_FueledM_bind_def, CL_FueledM_throw_def, CL_FueledM_pure_def,
        CL_Except_bind_def]
QED

Theorem genrec24_guard[local]:
  (if p then m else CL_StateT_throw e) s = CL_Except_ok v <=>
  p /\ m s = CL_Except_ok v
Proof
  Cases_on `p` >> simp [CL_StateT_throw_apply]
QED

fun genrec24_mono extra = rpt (FIRST
  [ CHANGED_TAC (simp ([genrec24_ops_ok, CL_FueledM_ok_throw, CL_FueledM_ok_pure] @ extra)),
    irule CL_FueledM_ok_bind >> conj_tac,
    gen_tac,
    IF_CASES_TAC ]);
val genrec24_ok_tac = genrec24_mono [];


Theorem genrec24_doms_ok[local]:
  !k j env rec sfvs gfvs mode.
    CL_FueledM_ok (CL_recDomsAt_FueledM (CL_fueledOpsM mode) env rec sfvs gfvs j k)
Proof
  Induct >> simp [CL_recDomsAt_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on `oEL j sfvs` >> Cases_on `oEL j gfvs` >>
  simp [CL_unwrapOr_FueledM_def, genrec24_throw_bind] >> genrec24_ok_tac
QED

val genrec24_st = [CL_StateT_bind_ok, CL_StateT_pure_apply,
                    CL_StateT_throw_apply, genrec24_throw_bind, genrec24_guard];

val genrec24_intro = rpt (gen_tac ORELSE disch_then strip_assume_tac);

fun genrec24_bind ok = first_assum (fn th =>
  irule (MATCH_MP genrec24_runs_bind th) >>
  simp (genrec24_ops_ok :: CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: ok));

fun genrec24_finish ok = rpt (FIRST
  [ CHANGED_TAC (simp (genrec24_runs_pure :: ok)),
    conj_tac, genrec24_bind ok, CHANGED_TAC (genrec24_mono ok) ]);

(* Lean: ConLeche.Cached.recDomsAtS_spec  Verify_Cached_GenRecC.lean:744 *)
Theorem CL_Cached_recDomsAtS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rec:CL_Name) (sfvs:CL_Expr list) (gfvs:CL_Expr list).
       (!(i:num) (x:CL_Expr). oEL i sfvs = SOME x ==> CL_Expr_WScoped i (CL_Expr_fvarTypeD x)) ==>
       (!(i:num) (x:CL_Expr). oEL i gfvs = SOME x ==> CL_Expr_WScoped i (CL_Expr_fvarTypeD x)) ==>
       (!(k:num) (j:num) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_recDomsAt_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               (CL_mkFEnv env).env
               rec
               sfvs
               gfvs
               j
               k)
            (\(st:CL_Cached_CState). st = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_recDomsAt_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env).env rec sfvs
                    gfvs
                    j
                    k)
                 v)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> disch_tac >>
  Induct_on `k` >-
    simp (CL_Triple_CheckCM_run :: CL_recDomsAt_CheckCM_def ::
          CL_recDomsAt_FueledM_def :: genrec24_runs_pure :: genrec24_st) >>
  rpt gen_tac >> disch_tac >>
  Cases_on `oEL j sfvs` >> Cases_on `oEL j gfvs` >>
  simp ([CL_Triple_CheckCM_run, Once CL_recDomsAt_CheckCM_def, Once CL_recDomsAt_FueledM_def,
         CL_unwrapOr_def, CL_unwrapOr_FueledM_def, genrec24_throw_bind] @ genrec24_st) >>
  genrec24_intro >>
  qpat_x_assum `!i x. oEL i _ = SOME x ==> _` (fn th =>
    imp_res_tac th >> qpat_assum `!i x. oEL i _ = SOME x ==> _` imp_res_tac >> assume_tac th) >>
  drule_all (SIMP_RULE std_ss [CL_Triple_CheckCM_run] CL_Cached_defeqS_specF) >>
  strip_tac >>
  qpat_x_assum `!j st. _ ==> CL_Triple_CheckCM _ _ _`
    (drule_all o SIMP_RULE std_ss [CL_Triple_CheckCM_run]) >>
  strip_tac >> simp [] >> genrec24_bind [genrec24_doms_ok]
QED

Theorem genrec24_opened_ok[local]:
  CL_FueledM_ok (CL_recTyOpened_FueledM (CL_fueledOpsM mode) env rec n os og)
Proof
  namedCases_on `os` ["", "ps"] >> namedCases_on `og` ["", "pg"] >>
  TRY (PairCases_on `ps`) >> TRY (PairCases_on `pg`) >>
  simp [CL_recTyOpened_FueledM_def, CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [genrec24_doms_ok] >> genrec24_ok_tac
QED

(* BridgeCS3 uses the trusted T3 selector; the statements here use T2's. *)
Theorem genrec24_fvarTypeD_eq[local]:
  CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x = CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x
Proof
  Cases_on `x` >> simp [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
                        CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

Theorem genrec24_open_scope[local]:
  CL_openPisAtFvars n e 0 = SOME (fvs, body) /\ CL_Expr_WScoped 0 e ==>
  CL_Expr_WScoped n body /\
  (!i x. oEL i fvs = SOME x ==> CL_Expr_WScoped i (CL_Expr_fvarTypeD x))
Proof
  strip_tac >> conj_tac
  >- (drule CL_openPisAtFvars_WScoped >> simp [])
  >> ONCE_REWRITE_TAC [genrec24_fvarTypeD_eq]
  >> ACCEPT_TAC (SIMP_RULE std_ss [ADD_CLAUSES]
       (MATCH_MP (MATCH_MP CL_Cached_openers_fvarTypeD_WScoped
          (ASSUME ``CL_openPisAtFvars n e 0 = SOME (fvs,body)``))
          (ASSUME ``CL_Expr_WScoped 0 e``)))
QED

fun genrec24_run th = SIMP_RULE std_ss [CL_Triple_CheckCM_run] th;

(* Lean: ConLeche.Cached.recTyOpenedS_spec  Verify_Cached_GenRecC.lean:764 *)
Theorem CL_Cached_recTyOpenedS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rec:CL_Name) (n:num) (s:CL_Expr) (g:CL_Expr).
       CL_Expr_WScoped 0 s ==>
       CL_Expr_WScoped 0 g ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_recTyOpened_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               (CL_mkFEnv env).env
               rec
               n
               (CL_openPisAtFvars n s 0)
               (CL_openPisAtFvars n g 0))
            (\(st:CL_Cached_CState). st = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_recTyOpened_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env).env rec n
                    (CL_openPisAtFvars n s 0)
                    (CL_openPisAtFvars n g 0))
                 v)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  namedCases_on `CL_openPisAtFvars n s 0` ["", "ps"] >>
  namedCases_on `CL_openPisAtFvars n g 0` ["", "pg"] >>
  TRY (PairCases_on `ps`) >> TRY (PairCases_on `pg`) >>
  simp ([CL_Triple_CheckCM_run, CL_recTyOpened_CheckCM_def, CL_recTyOpened_FueledM_def] @ genrec24_st) >>
  genrec24_intro >>
  `CL_Expr_WScoped n pg1 /\
   (!i x. oEL i pg0 = SOME x ==> CL_Expr_WScoped i (CL_Expr_fvarTypeD x))` by
    (irule genrec24_open_scope >> metis_tac []) >>
  `CL_Expr_WScoped n ps1 /\
   (!i x. oEL i ps0 = SOME x ==> CL_Expr_WScoped i (CL_Expr_fvarTypeD x))` by
    (irule genrec24_open_scope >> metis_tac []) >>
  gvs [] >>
  qpat_assum `CL_EnvWF env` (fn h =>
    mp_tac (Q.SPECL [`rec`,`ps0`,`pg0`] (MATCH_MP CL_Cached_recDomsAtS_spec h))) >>
  simp [CL_Triple_CheckCM_run] >> disch_then (drule_all_then strip_assume_tac) >>
  drule_all_then strip_assume_tac (genrec24_run CL_Cached_defeqS_specF) >>
  genrec24_finish [genrec24_doms_ok]
QED

(* Lean: ConLeche.Cached.recTyCheckS_spec  Verify_Cached_GenRecC.lean:796 *)
Theorem CL_Cached_recTyCheckS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rec:CL_Name) (lps:CL_Name list) (n:num) (s:CL_Expr) (g:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_recTyCheck_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) (CL_mkFEnv env)
            rec
            lps
            n
            s
            g)
         (\(st:CL_Cached_CState). st = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_recTyCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) rec lps n s g)
              v))
Proof
  simp ([CL_Triple_CheckCM_run, CL_recTyCheck_CheckCM_def, CL_recTyCheck_FueledM_def] @ genrec24_st) >>
  genrec24_intro >>
  imp_res_tac CL_Cached_wscoped_zero_of_hasFvar_false >>
  drule_all (genrec24_run CL_Cached_inferS_specF) >> strip_tac >>
  drule_all (genrec24_run CL_Cached_sortS_specF) >> strip_tac >>
  qpat_assum `CL_EnvWF env` (fn h =>
    drule_all_then strip_assume_tac (genrec24_run
      (Q.SPECL [`rec`,`n`,`s`,`g`] (MATCH_MP CL_Cached_recTyOpenedS_spec h)))) >>
  genrec24_finish [genrec24_opened_ok]
QED

Theorem genrec24_tycheck_ok[local]:
  CL_FueledM_ok (CL_recTyCheck_FueledM (CL_fueledOpsM mode) fe rec lps n s g)
Proof
  simp [CL_recTyCheck_FueledM_def, genrec24_throw_bind] >>
  genrec24_mono [genrec24_opened_ok]
QED

(* Lean: ConLeche.Cached.ruleAgreeS_spec  Verify_Cached_GenRecC.lean:807 *)
Theorem CL_Cached_ruleAgreeS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rec:CL_Name) (ctor:CL_Name) (lps:CL_Name list) (s:CL_Expr) (g:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_ruleAgree_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) (CL_mkFEnv env)
            rec
            ctor
            lps
            s
            g)
         (\(st:CL_Cached_CState). st = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_ruleAgree_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) rec ctor lps s g)
              v))
Proof
  simp ([CL_Triple_CheckCM_run, CL_ruleAgree_CheckCM_def, CL_ruleAgree_FueledM_def] @ genrec24_st) >>
  genrec24_intro >>
  imp_res_tac CL_Cached_wscoped_zero_of_hasFvar_false >>
  drule_all (genrec24_run CL_Cached_inferS_specF) >> strip_tac >>
  drule_all (genrec24_run CL_Cached_inferS_specF) >> strip_tac >>
  drule_all (genrec24_run CL_Cached_defeqS_specF) >> strip_tac >>
  drule_all (genrec24_run CL_Cached_defeqS_specF) >> strip_tac >>
  genrec24_finish []
QED

(* Lean: ConLeche.Cached.ruleBindsS_spec  Verify_Cached_GenRecC.lean:817 *)
Theorem CL_Cached_ruleBindsS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (rec:CL_Name) (rP:num) (r:CL_RecRule) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode F env s0 ==>
    CL_Triple_CheckCM (CL_ruleBinds rec rP r) (\(st:CL_Cached_CState). st = s0)
      (\(v:unit) (s':CL_Cached_CState).
         CL_Cached_CSOK mode F env s' /\ CL_Cached_Runs (CL_ruleBinds_FueledM rec rP r) v)
Proof
  simp [CL_Triple_CheckCM_run, CL_ruleBinds_def, CL_ruleBinds_FueledM_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp (genrec24_runs_pure :: genrec24_st)
QED

Theorem genrec24_ruleagree_ok[local]:
  CL_FueledM_ok (CL_ruleAgree_FueledM (CL_fueledOpsM mode) fe rec ctor lps s g)
Proof
  simp [CL_ruleAgree_FueledM_def, genrec24_throw_bind] >> genrec24_ok_tac
QED

Theorem genrec24_rulebinds_ok[local]:
  CL_FueledM_ok (CL_ruleBinds_FueledM rec rP r)
Proof
  simp [CL_ruleBinds_FueledM_def] >> genrec24_ok_tac
QED

Theorem genrec24_rules_ok[local]:
  !rs gs mode fe rec lps rP.
    CL_FueledM_ok (CL_streamRulesCheck_FueledM (CL_fueledOpsM mode) fe rec lps rP rs gs)
Proof
  Induct >> Cases_on `gs` >>
  simp [CL_streamRulesCheck_FueledM_def, CL_FueledM_ok_throw, CL_FueledM_ok_pure] >>
  genrec24_mono [genrec24_rulebinds_ok, genrec24_ruleagree_ok]
QED

(* Lean: ConLeche.Cached.streamRulesCheckS_spec  Verify_Cached_GenRecC.lean:825 *)
Theorem CL_Cached_streamRulesCheckS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rec:CL_Name) (lps:CL_Name list) (rP:num) (rs:CL_RecRule list) (gs:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_streamRulesCheck_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            rec
            lps
            rP
            rs
            gs)
         (\(st:CL_Cached_CState). st = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_streamRulesCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) rec lps rP
                 rs
                 gs)
              v))
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >> Induct_on `rs` >>
  Cases_on `gs` >>
  simp ([CL_Triple_CheckCM_run, Once CL_streamRulesCheck_CheckCM_def,
         Once CL_streamRulesCheck_FueledM_def, genrec24_runs_pure] @ genrec24_st) >>
  genrec24_intro >>
  drule_all (genrec24_run CL_Cached_ruleBindsS_spec) >> strip_tac >>
  Cases_on `h'.rhs = h` >> gvs genrec24_st >> genrec24_intro >>
  TRY (drule_all_then strip_assume_tac (genrec24_run CL_Cached_ruleAgreeS_spec)) >>
  qpat_x_assum `!gs st. _ ==> CL_Triple_CheckCM _ _ _`
    (drule_all_then strip_assume_tac o genrec24_run) >>
  genrec24_finish [genrec24_rules_ok, genrec24_rulebinds_ok, genrec24_ruleagree_ok]
QED

(* Lean: ConLeche.Cached.streamRecCompareS_spec  Verify_Cached_GenRecC.lean:852 *)
Theorem CL_Cached_streamRecCompareS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_streamRecCompare_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            rc
            g)
         (\(st:CL_Cached_CState). st = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_streamRecCompare_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) rc g)
              v))
Proof
  simp ([CL_Triple_CheckCM_run, CL_streamRecCompare_CheckCM_def,
         CL_streamRecCompare_FueledM_def] @ genrec24_st) >>
  gen_tac >> strip_tac >> rpt gen_tac >> IF_CASES_TAC >> simp genrec24_st >> genrec24_intro >>
  TRY (drule_all (genrec24_run CL_Cached_recTyCheckS_spec) >> strip_tac) >>
  drule_all (genrec24_run CL_Cached_streamRulesCheckS_spec) >> strip_tac >>
  genrec24_finish [genrec24_tycheck_ok, genrec24_rules_ok]
QED

(* Lean: ConLeche.Cached.streamRulesShapeS_spec  Verify_Cached_GenRecC.lean:863 *)
Theorem CL_Cached_streamRulesShapeS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (rec:CL_Name) (rs:CL_RecRule list) (cs:(CL_ConstantVal # num) list) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode F env s0 ==>
    CL_Triple_CheckCM (CL_streamRulesShape_CheckCM rec rs cs) (\(st:CL_Cached_CState). st = s0)
      (\(v:unit) (s':CL_Cached_CState).
         CL_Cached_CSOK mode F env s' /\ CL_Cached_Runs (CL_streamRulesShape_FueledM rec rs cs) v)
Proof
  ntac 3 gen_tac >> Induct_on `rs` >> Cases_on `cs` >>
  simp ([CL_Triple_CheckCM_run, Once CL_streamRulesShape_CheckCM_def,
         Once CL_streamRulesShape_FueledM_def, genrec24_runs_pure] @ genrec24_st) >>
  genrec24_intro >> simp [] >>
  qpat_x_assum `!cs st. _ ==> CL_Triple_CheckCM _ _ _`
    (drule_all_then ACCEPT_TAC o genrec24_run)
QED
