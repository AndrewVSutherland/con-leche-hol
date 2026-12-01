Theory CL3_Verify_BetaSpine_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_ExprOps
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfApp_nil  Verify_BetaSpine.lean:133 *)
Theorem CL_whnfApp_nil_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (v:CL_Expr).
    CL_whnfApp_CheckM mode r env depth k v [] = CL_Except_ok v
Proof
  simp [Once CL_whnfApp_CheckM_def]
QED

Theorem CL_whnfApp_nil_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
       (!(v:CL_Expr). CL_whnfApp_FueledM mode r env depth k v [] = CL_FueledM_pure v))
Proof
  simp [Once CL_whnfApp_FueledM_def]
QED

(* Lean: ConLeche.whnfApp_lam  Verify_BetaSpine.lean:138 *)
Theorem CL_whnfApp_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (ty:CL_Expr) (body:CL_Expr) (a:CL_Expr) (rest:CL_Expr list).
    CL_whnfApp_CheckM mode r env depth k (CL_Expr_lam ty body) (a :: rest) =
      CL_whnfAppLam_CheckM mode r env depth k body a rest
Proof
  simp [Once CL_whnfApp_CheckM_def, CL_whnfAppLam_CheckM_def]
QED

Theorem CL_whnfApp_lam_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
       (!(ty:CL_Expr) (body:CL_Expr) (a:CL_Expr) (rest:CL_Expr list).
          CL_whnfApp_FueledM mode r env depth k (CL_Expr_lam ty body) (a :: rest) =
            CL_whnfAppLam_FueledM mode r env depth k body a rest))
Proof
  simp [Once CL_whnfApp_FueledM_def, CL_whnfAppLam_FueledM_def]
QED

(* Lean: ConLeche.whnfApp_ne_lam  Verify_BetaSpine.lean:146 *)
Theorem CL_whnfApp_ne_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (v:CL_Expr).
    (!(ty:CL_Expr) (body:CL_Expr). v <> CL_Expr_lam ty body) ==>
    (!(a:CL_Expr) (rest:CL_Expr list).
       CL_whnfApp_CheckM mode r env depth k v (a :: rest) =
         CL_whnfAppIota_CheckM mode r env depth k v a rest)
Proof
  rpt strip_tac >> Cases_on `v` >>
  gvs [Once CL_whnfApp_CheckM_def, CL_whnfAppIota_CheckM_def]
QED

Theorem CL_whnfApp_ne_lam_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
       (!(v:CL_Expr).
          (!(ty:CL_Expr) (body:CL_Expr). v <> CL_Expr_lam ty body) ==>
          (!(a:CL_Expr) (rest:CL_Expr list).
             CL_whnfApp_FueledM mode r env depth k v (a :: rest) =
               CL_whnfAppIota_FueledM mode r env depth k v a rest)))
Proof
  rpt strip_tac >> Cases_on `v` >>
  gvs [Once CL_whnfApp_FueledM_def, CL_whnfAppIota_FueledM_def]
QED
