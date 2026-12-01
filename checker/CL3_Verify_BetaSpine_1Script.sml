Theory CL3_Verify_BetaSpine_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CL3_Kernel_Core_1 CL3_Kernel_Core_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.appStep  Verify_BetaSpine.lean:55 *)
Definition CL_appStep_CheckM_def:
  (CL_appStep_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_lam _ body)
    (a:CL_Expr) =
    k (CL_Expr_instantiate1 body a 0) /\
  (CL_appStep_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (f':CL_Expr)
    (a:CL_Expr) =
    CL_Except_bind (CL_iotaRec_CheckM mode r env depth (CL_Expr_app f' a)) (\(r1:CL_Expr option).
    case r1 of SOME (e'':CL_Expr) => k e'' | NONE => CL_Except_ok (CL_Expr_app f' a))
End

Definition CL_appStep_FueledM_def:
  (CL_appStep_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_lam _ body)
    (a:CL_Expr) =
    k (CL_Expr_instantiate1 body a 0) /\
  (CL_appStep_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (f':CL_Expr)
    (a:CL_Expr) =
    CL_FueledM_bind (CL_iotaRec_FueledM mode r env depth (CL_Expr_app f' a))
      (\(r1:CL_Expr option).
         case r1 of SOME (e'':CL_Expr) => k e'' | NONE => CL_FueledM_pure (CL_Expr_app f' a))
End

(* Lean: ConLeche.whnfCoreBody_app  Verify_BetaSpine.lean:66 *)
Theorem CL_whnfCoreBody_app_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (c:bool) (depth:num) (f:CL_Expr) (a:CL_Expr).
    CL_whnfCoreBody_CheckM mode r env c depth (CL_Expr_app f a) =
      CL_Except_bind (r.whnfCore c depth f) (\(w:CL_Expr).
      CL_appStep_CheckM mode r env depth (r.whnfCore c depth) w a)
Proof
  rpt gen_tac >> simp [CL_whnfCoreBody_CheckM_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >>
  Cases >> simp [CL_appStep_CheckM_def]
QED
