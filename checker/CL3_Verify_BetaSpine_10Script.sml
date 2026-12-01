Theory CL3_Verify_BetaSpine_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Name
  CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfAppW_nil  Verify_BetaSpine.lean:237 *)
Theorem CL_whnfAppW_nil_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (v:CL_Expr).
    CL_whnfAppW_CheckM mode r env depth v [] = CL_Except_ok (CL_WhnfStep_done v)
Proof
  simp [Once CL_whnfAppW_CheckM_def]
QED

Theorem CL_whnfAppW_nil_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (v:CL_Expr).
       CL_whnfAppW_FueledM mode r env depth v [] = CL_FueledM_pure (CL_WhnfStep_done v))
Proof
  simp [Once CL_whnfAppW_FueledM_def]
QED

(* Lean: ConLeche.whnfAppW_lam  Verify_BetaSpine.lean:241 *)
Theorem CL_whnfAppW_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (ty:CL_Expr) (body:CL_Expr) (a:CL_Expr) (rest:CL_Expr list).
    CL_whnfAppW_CheckM mode r env depth (CL_Expr_lam ty body) (a :: rest) =
      CL_betaPeelW_CheckM mode r env depth body [a] rest
Proof
  simp [Once CL_whnfAppW_CheckM_def]
QED

Theorem CL_whnfAppW_lam_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (ty:CL_Expr) (body:CL_Expr) (a:CL_Expr) (rest:CL_Expr list).
       CL_whnfAppW_FueledM mode r env depth (CL_Expr_lam ty body) (a :: rest) =
         CL_betaPeelW_FueledM mode r env depth body [a] rest)
Proof
  simp [Once CL_whnfAppW_FueledM_def]
QED

(* Lean: ConLeche.whnfAppW_ne_lam  Verify_BetaSpine.lean:247 *)
Theorem CL_whnfAppW_ne_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (v:CL_Expr).
    (!(ty:CL_Expr) (body:CL_Expr). v <> CL_Expr_lam ty body) ==>
    (!(a:CL_Expr) (rest:CL_Expr list).
       CL_whnfAppW_CheckM mode r env depth v (a :: rest) =
         CL_Except_bind (CL_iotaRec_CheckM mode r env depth (CL_Expr_app v a)) (\(r1:CL_Expr option).
         case r1 of
           SOME (e'':CL_Expr) => CL_Except_ok (CL_WhnfStep_cont (CL_Expr_mkAppN e'' rest))
         | NONE => CL_whnfAppW_CheckM mode r env depth (CL_Expr_app v a) rest))
Proof
  rpt strip_tac >> Cases_on `v` >> simp [Once CL_whnfAppW_CheckM_def] >> metis_tac []
QED

Theorem CL_whnfAppW_ne_lam_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (v:CL_Expr).
       (!(ty:CL_Expr) (body:CL_Expr). v <> CL_Expr_lam ty body) ==>
       (!(a:CL_Expr) (rest:CL_Expr list).
          CL_whnfAppW_FueledM mode r env depth v (a :: rest) =
            CL_FueledM_bind (CL_iotaRec_FueledM mode r env depth (CL_Expr_app v a))
              (\(r1:CL_Expr option).
                 case r1 of
                   SOME (e'':CL_Expr) => CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e'' rest))
                 | NONE => CL_whnfAppW_FueledM mode r env depth (CL_Expr_app v a) rest)))
Proof
  rpt strip_tac >> Cases_on `v` >> simp [Once CL_whnfAppW_FueledM_def] >> metis_tac []
QED
