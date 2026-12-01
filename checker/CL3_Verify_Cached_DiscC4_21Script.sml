Theory CL3_Verify_Cached_DiscC4_21
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Shift_1 CLT_Verify_Shift CLT_Kernel_Env CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Kernel_Level
  CL_Verify_InferLemmas_1 CLT3_Kernel_Error CLT3_Kernel_Env CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17
  CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21
  CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25
  CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29
  CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33
  CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5
  CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10
  CL3_Verify_Cached_DiscC4_11 CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13
  CL3_Verify_Cached_DiscC4_14 CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16
  CL3_Verify_Cached_DiscC4_17 CL3_Verify_Cached_DiscC4_18 CL3_Verify_Cached_DiscC4_19
  CL3_Verify_Cached_DiscC4_20 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_fvar_ty  Verify_Cached_DiscC4.lean:839 *)
Theorem CL_Cached_wscoped_fvar_ty:
  !(d:num) (idx:num) (ty:CL_Expr). CL_Expr_WScoped d (CL_Expr_fvar idx ty) ==> CL_Expr_WScoped d ty
Proof
  rw [CL_Expr_WScoped_def] >>
  metis_tac [CL_Expr_WScoped_mono, LESS_IMP_LESS_OR_EQ]
QED

(* Lean: ConLeche.Cached.EnvWF.constTy_closed  Verify_Cached_DiscC4.lean:847 *)
Theorem CL_Cached_EnvWF_constTy_closed:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==> ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal ci).type)
Proof
  rpt strip_tac >>
  `CL_ConstWF env ci` by metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  fs [CL_ConstWF_def]
QED

(* Lean: ConLeche.Cached.wscoped_typeAt  Verify_Cached_DiscC4.lean:852 *)
Theorem CL_Cached_wscoped_typeAt:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(TT:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME entry ==>
       (!(us:CL_Level list) (d:num) (targs:CL_Expr list).
          LENGTH targs = entry.numParams ==>
          (!(pe:CL_Expr).
             CL_Cached_AllWS d targs ==>
             CL_Expr_WScoped d pe ==>
             CL_Expr_WScoped d (CL_ProjEntry_typeAt entry us targs pe))))
Proof
  rw [CL_Cached_AllWS_def] >>
  metis_tac [CL_projEntry_typeAt_WScoped]
QED

(* Lean: ConLeche.Cached.Runs.inferBody_app  Verify_Cached_DiscC4.lean:859 *)
Theorem CL_Cached_Runs_inferBody_app:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (g:CL_Expr) (a:CL_Expr) (tf:CL_Expr) (v:CL_Expr).
    CL_Cached_Runs ((CL_fueledFns mode eager env).infer d (CL_Expr_getAppFn (CL_Expr_app g a))) tf ==>
    CL_Cached_Runs
      (CL_inferSpine_FueledM (CL_fueledFns mode eager env) d tf [] (CL_Expr_getAppArgs (CL_Expr_app g a)))
      v ==>
    CL_Cached_Runs (CL_inferBody_FueledM (CL_fueledFns mode eager env) env d (CL_Expr_app g a)) v
Proof
  rpt strip_tac >>
  `CL_Cached_Runs
     (CL_FueledM_bind
       ((CL_fueledFns mode eager env).infer d (CL_Expr_getAppFn (CL_Expr_app g a)))
       (\ty. CL_inferSpine_FueledM (CL_fueledFns mode eager env) d ty []
               (CL_Expr_getAppArgs (CL_Expr_app g a)))) v` by
    (irule CL_Cached_Runs_bind >> rpt conj_tac
     >- (simp [CL_FueledM_ok_def, CL_inferSpine_atF] >>
         metis_tac [CL_inferSpine_mono])
     >- (simp [CL_FueledM_ok_def, CL_fueledFns_def] >>
         metis_tac [CL_inferTypeCore_mono])
     >> qexists_tac `tf` >> simp []) >>
  fs [CL_Cached_Runs_def] >>
  metis_tac [CL_inferSpine_sound_body]
QED
