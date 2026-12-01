Theory CL3_Verify_BetaSpine_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7
  CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfCoreStepM  Verify_BetaSpine.lean:290 *)
Definition CL_whnfCoreStepM_CheckM_def:
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_sort u) =
    CL_Except_ok (CL_Expr_sort u) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_fvar idx ty) =
    CL_Except_ok (CL_Expr_fvar idx ty) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_forallE ty body) =
    CL_Except_ok (CL_Expr_forallE ty body) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_lam ty body) =
    CL_Except_ok (CL_Expr_lam ty body) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_const n us) =
    CL_Except_ok (CL_Expr_const n us) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_lit l) =
    CL_Except_ok (CL_Expr_lit l) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_app f a) =
    CL_Except_bind (r.whnfCore cheap depth (CL_Expr_getAppFn (CL_Expr_app f a))) (\(v:CL_Expr).
    CL_whnfApp_CheckM mode r env depth k v (CL_Expr_getAppArgs (CL_Expr_app f a))) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_proj sn i pe) =
    (let xdo_jp = (\(c:CL_Expr).
              CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i c) (\(r1:CL_Expr option).
              case r1 of SOME (m':CL_Expr) => k m' | NONE => CL_Except_ok (CL_Expr_proj sn i pe))) in
     if cheap then
       CL_Except_bind (r.whnfCore T depth pe) (\(c:CL_Expr). xdo_jp c)
     else
       CL_Except_bind (r.whnf depth pe) (\(c:CL_Expr). xdo_jp c)) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_letE _ v b) =
    k (CL_Expr_instantiate1 b v 0) /\
  (CL_whnfCoreStepM_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_Expr_bvar _) =
    CL_Except_error (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment"))
End

(* Lean: ConLeche.whnfCoreStepW  Verify_BetaSpine.lean:311 *)
Definition CL_whnfCoreStepW_CheckM_def:
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_sort u) =
    CL_Except_ok (CL_WhnfStep_done (CL_Expr_sort u)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    CL_Except_ok (CL_WhnfStep_done (CL_Expr_fvar idx ty)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_Except_ok (CL_WhnfStep_done (CL_Expr_forallE ty body)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_Except_ok (CL_WhnfStep_done (CL_Expr_lam ty body)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_const n us) =
    CL_Except_ok (CL_WhnfStep_done (CL_Expr_const n us)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lit l) =
    CL_Except_ok (CL_WhnfStep_done (CL_Expr_lit l)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_app f a) =
    CL_Except_bind (r.whnfCore cheap depth (CL_Expr_getAppFn (CL_Expr_app f a))) (\(v:CL_Expr).
    CL_whnfAppW_CheckM mode r env depth v (CL_Expr_getAppArgs (CL_Expr_app f a))) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    (let xdo_jp = (\(c:CL_Expr).
              CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i c) (\(r1:CL_Expr option).
              case r1 of
                SOME (m':CL_Expr) => CL_Except_ok (CL_WhnfStep_cont m')
              | NONE => CL_Except_ok (CL_WhnfStep_done (CL_Expr_proj sn i pe)))) in
     if cheap then
       CL_Except_bind (r.whnfCore T depth pe) (\(c:CL_Expr). xdo_jp c)
     else
       CL_Except_bind (r.whnf depth pe) (\(c:CL_Expr). xdo_jp c)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_letE _ v b) =
    CL_Except_ok (CL_WhnfStep_cont (CL_Expr_instantiate1 b v 0)) /\
  (CL_whnfCoreStepW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_Except_error (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment"))
End

Definition CL_whnfCoreStepW_FueledM_def:
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_sort u) =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_sort u)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_fvar idx ty)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_forallE ty body)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_lam ty body)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_const n us) =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_const n us)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lit l) =
    CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_lit l)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_app f a) =
    CL_FueledM_bind (r.whnfCore cheap depth (CL_Expr_getAppFn (CL_Expr_app f a)))
      (\(v:CL_Expr). CL_whnfAppW_FueledM mode r env depth v (CL_Expr_getAppArgs (CL_Expr_app f a))) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    (let xdo_jp = (\(c:CL_Expr).
              CL_FueledM_bind (CL_reduceProjCore_FueledM mode r env depth sn i c)
                (\(r1:CL_Expr option).
                   case r1 of
                     SOME (m':CL_Expr) => CL_FueledM_pure (CL_WhnfStep_cont m')
                   | NONE => CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_proj sn i pe)))) in
     if cheap then
       CL_FueledM_bind (r.whnfCore T depth pe) (\(c:CL_Expr). xdo_jp c)
     else
       CL_FueledM_bind (r.whnf depth pe) (\(c:CL_Expr). xdo_jp c)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_letE _ v b) =
    CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_instantiate1 b v 0)) /\
  (CL_whnfCoreStepW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_FueledM_throw (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment"))
End
