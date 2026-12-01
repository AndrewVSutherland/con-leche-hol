Theory CL3_Verify_Cached_SimCS_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Core CLT3_Cached_CheckerC
  CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CLT3_Cached_CoreC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_KnotC_1 CL3_Verify_Cached_KnotC_2 CL3_Verify_Cached_KnotC_3
  CL3_Verify_Cached_KnotC_4 CL3_Verify_Cached_KnotC_5 CL3_Verify_Cached_KnotC_6 CL3_Verify_Cached_KnotC_7
  CL3_Verify_Cached_KnotC_8 CL3_Verify_Cached_KnotC_9 CL3_Verify_Cached_KnotC_10 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  val spec = Q.SPECL [`F`, `env`] CL_Cached_ssimC
  val sim = CONJUNCTS
    (REWRITE_RULE [CL_Cached_SSimC_def]
      (SPEC ``CL_checkFuel`` (UNDISCH spec)))
in
  fun cached_runner index args op_def =
    rw [op_def, CL_fueledOpsM_def, CL_Triple_CheckCM_run,
        CL_Cached_Runs_def] >>
    mp_tac (Q.SPECL args (el index sim)) >>
    simp [CL_Cached_RelEC_def, CL_Cached_RelC_def, CL_Cached_RelVC_def,
          CL_Cached_SimC_def, CL_fueledFns_def] >>
    strip_tac >> first_x_assum drule >> simp []
end

(* Lean: ConLeche.Cached.opI_spec  Verify_Cached_SimCS.lean:55 *)
Theorem CL_Cached_opI_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM (CL_Cached_opI CL_CheckMode_verified (CL_mkFEnv env) d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType env d e) v /\
            CL_Expr_WScoped d v))
Proof
  cached_runner 3 [`s0`, `d`, `e`, `e`] CL_Cached_opI_def
QED

(* Lean: ConLeche.Cached.opW_spec  Verify_Cached_SimCS.lean:63 *)
Theorem CL_Cached_opW_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM (CL_Cached_opW CL_CheckMode_verified (CL_mkFEnv env) d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).whnf env d e) v /\
            CL_Expr_WScoped d v))
Proof
  cached_runner 2 [`s0`, `d`, `e`, `e`] CL_Cached_opW_def
QED

(* Lean: ConLeche.Cached.opB_spec  Verify_Cached_SimCS.lean:71 *)
Theorem CL_Cached_opB_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_opB CL_CheckMode_verified (CL_mkFEnv env) d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env d a b) v))
Proof
  cached_runner 4 [`s0`, `d`, `a`, `b`, `a`, `b`] CL_Cached_opB_def
QED

(* Lean: ConLeche.Cached.opS_spec  Verify_Cached_SimCS.lean:78 *)
Theorem CL_Cached_opS_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM (CL_Cached_opS CL_CheckMode_verified (CL_mkFEnv env) d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(u:CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).ensureSort env d e) u))
Proof
  rw [CL_Cached_opS_def, CL_fueledOpsM_def, CL_Triple_CheckCM_run,
      CL_Cached_Runs_def] >>
  mp_tac (Q.SPECL [`d`, `e`, `s0`]
    (MATCH_MP (Q.SPECL [`CL_CheckMode_verified`, `F`, `env`, `CL_checkFuel`]
      CL_Cached_ensureSortC_spec)
      (SPEC ``CL_checkFuel`` (UNDISCH (Q.SPECL [`F`, `env`] CL_Cached_ssimC))))) >>
  simp [CL_Triple_CheckCM_run, CL_Cached_Runs_def, CL_ensureSort_atF,
        CL_ensureSort_def]
QED

(* Lean: ConLeche.Cached.inferS_spec  Verify_Cached_SimCS.lean:93 *)
Theorem CL_Cached_inferS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).inferType env d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType env d e) v /\
            CL_Expr_WScoped d v))
Proof
  simp [CL_Cached_sharedOpsC_def] >> metis_tac [CL_Cached_opI_spec]
QED

(* Lean: ConLeche.Cached.whnfS_spec  Verify_Cached_SimCS.lean:100 *)
Theorem CL_Cached_whnfS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).whnf env d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).whnf env d e) v /\
            CL_Expr_WScoped d v))
Proof
  simp [CL_Cached_sharedOpsC_def] >> metis_tac [CL_Cached_opW_spec]
QED

(* Lean: ConLeche.Cached.defeqS_spec  Verify_Cached_SimCS.lean:107 *)
Theorem CL_Cached_defeqS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).isDefEq env d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env d a b) v))
Proof
  simp [CL_Cached_sharedOpsC_def] >> metis_tac [CL_Cached_opB_spec]
QED

(* Lean: ConLeche.Cached.sortS_spec  Verify_Cached_SimCS.lean:114 *)
Theorem CL_Cached_sortS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).ensureSort env d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).ensureSort env d e) v))
Proof
  simp [CL_Cached_sharedOpsC_def] >> metis_tac [CL_Cached_opS_spec]
QED
