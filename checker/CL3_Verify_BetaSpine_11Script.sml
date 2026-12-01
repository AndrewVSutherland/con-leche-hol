Theory CL3_Verify_BetaSpine_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env
  CLT_Kernel_Name CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeelW_nil  Verify_BetaSpine.lean:259 *)
Theorem CL_betaPeelW_nil_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (t:CL_Expr) (acc:CL_Expr list).
    CL_betaPeelW_CheckM mode r env depth t acc [] =
      CL_Except_ok (CL_WhnfStep_cont (CL_Expr_instantiateList t acc 0))
Proof
  simp [Once CL_betaPeelW_CheckM_def]
QED

(* Lean: ConLeche.betaPeelW_lam  Verify_BetaSpine.lean:264 *)
Theorem CL_betaPeelW_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (ty:CL_Expr) (body:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
    CL_betaPeelW_CheckM mode r env depth (CL_Expr_lam ty body) acc (a :: rest) =
      CL_betaPeelW_CheckM mode r env depth body (a :: acc) rest
Proof
  simp [Once CL_betaPeelW_CheckM_def]
QED

(* Lean: ConLeche.betaPeelW_ne_lam  Verify_BetaSpine.lean:270 *)
Theorem CL_betaPeelW_ne_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (t:CL_Expr).
    (!(ty:CL_Expr) (body:CL_Expr). t <> CL_Expr_lam ty body) ==>
    (!(acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
       CL_betaPeelW_CheckM mode r env depth t acc (a :: rest) =
         CL_Except_ok (CL_WhnfStep_cont (CL_Expr_mkAppN (CL_Expr_instantiateList t acc 0) (a :: rest))))
Proof
  rpt gen_tac >> Cases_on `t` >> simp [Once CL_betaPeelW_CheckM_def]
QED
