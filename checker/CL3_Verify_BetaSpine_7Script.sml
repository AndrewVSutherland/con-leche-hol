Theory CL3_Verify_BetaSpine_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env
  CLT3_Kernel_Core CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeel_ne_lam  Verify_BetaSpine.lean:156 *)
Theorem CL_betaPeel_ne_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (t:CL_Expr).
    (!(ty:CL_Expr) (body:CL_Expr). t <> CL_Expr_lam ty body) ==>
    (!(acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
       CL_betaPeel_CheckM mode r env depth k t acc (a :: rest) =
         k (CL_Expr_mkAppN (CL_Expr_instantiateList t acc 0) (a :: rest)))
Proof
  rpt gen_tac >> Cases_on `t` >> simp [Once CL_betaPeel_CheckM_def]
QED

(* Lean: ConLeche.betaPeel_nil  Verify_BetaSpine.lean:168 *)
Theorem CL_betaPeel_nil_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (t:CL_Expr) (acc:CL_Expr list).
    CL_betaPeel_CheckM mode r env depth k t acc [] = k (CL_Expr_instantiateList t acc 0)
Proof
  simp [Once CL_betaPeel_CheckM_def]
QED

(* Lean: ConLeche.betaPeelLam  Verify_BetaSpine.lean:173 *)
Definition CL_betaPeelLam_CheckM_def:
  (CL_betaPeelLam_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (body:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_betaPeel_CheckM mode r env depth k body (a :: acc) rest
End

Definition CL_betaPeelLam_FueledM_def:
  (CL_betaPeelLam_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (body:CL_Expr)
    (acc:CL_Expr list)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_betaPeel_FueledM mode r env depth k body (a :: acc) rest
End

(* Lean: ConLeche.betaPeel_lam  Verify_BetaSpine.lean:180 *)
Theorem CL_betaPeel_lam_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (ty:CL_Expr) (body:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
    CL_betaPeel_CheckM mode r env depth k (CL_Expr_lam ty body) acc (a :: rest) =
      CL_betaPeelLam_CheckM mode r env depth k body acc a rest
Proof
  simp [Once CL_betaPeel_CheckM_def, CL_betaPeelLam_CheckM_def]
QED

(* Lean: ConLeche.WhnfStep.run  Verify_BetaSpine.lean:197 *)
Definition CL_WhnfStep_run_CheckM_def:
  (CL_WhnfStep_run_CheckM : (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_WhnfStep -> (CL_CheckError, CL_Expr) CL_Except)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_WhnfStep_done v) =
    CL_Except_ok v /\
  (CL_WhnfStep_run_CheckM : (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_WhnfStep -> (CL_CheckError, CL_Expr) CL_Except)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (CL_WhnfStep_cont e) =
    k e
End
