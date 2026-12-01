Theory CL3_Verify_Fueled_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_CoreDefs
  CLT_Kernel_Basis_Names CLT_Kernel_PropWhen CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_PairM_1 CL3_Verify_PairM_2
  CL3_Verify_PairM_3 CL3_Verify_PairM_4 CL3_Verify_PairM_5 CL3_Verify_PairM_6 CL3_Verify_PairM_7
  CL3_Verify_PairM_8 CL3_Verify_PairM_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.FueledM.atF_bind  Verify_Fueled.lean:57 *)
Theorem CL_FueledM_atF_bind:
  !(x:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok x ==>
    (!(f:'alpha -> num -> (CL_CheckError, 'beta) CL_Except).
       (!(a0:'alpha). CL_FueledM_ok (f a0)) ==>
       (!(FF:num). CL_FueledM_bind x f FF = CL_Except_bind (x FF) (\(a:'alpha). f a FF)))
Proof
  simp [CL_FueledM_bind_def]
QED

(* Lean: ConLeche.FueledM.atF_ite  Verify_Fueled.lean:67 *)
Theorem CL_FueledM_atF_ite:
  !(c:bool) (x:num -> (CL_CheckError, 'alpha) CL_Except).
    CL_FueledM_ok x ==>
    (!(y:num -> (CL_CheckError, 'alpha) CL_Except).
       CL_FueledM_ok y ==> (!(FF:num). (if c then x else y) FF = (if c then x FF else y FF)))
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.fueledFns  Verify_Fueled.lean:74 *)
Definition CL_fueledFns_def:
  (CL_fueledFns : CL_CheckMode -> bool -> CL_Env -> CL_CoreFns_FueledM) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env) =
    <| whnfCore := (\(c:bool) (d:num) (e:CL_Expr) (FF:num). CL_whnfCore mode eager env FF d e c) ;
       whnf := (\(d:num) (e:CL_Expr) (FF:num). CL_whnf mode eager env FF d e) ;
       infer := (\(d:num) (e:CL_Expr) (FF:num). CL_inferTypeCore mode eager env FF d e) ;
       defeq := (\(d:num) (a:CL_Expr) (b:CL_Expr) (FF:num). CL_isDefEqCore mode eager env FF d a b) ;
       defeqE := (\(d:num) (a:CL_Expr) (b:CL_Expr) (FF:num). (CL_pureFns mode eager env FF).defeqE d a b) ;
       inferIO := (\(d:num) (e:CL_Expr) (FF:num). CL_inferTypeIO mode eager env FF d e) |>
End

(* Lean: ConLeche.liftFueled_atF  Verify_Fueled.lean:92 *)
Theorem CL_liftFueled_atF:
  !(what:CL_String) (oo:'alpha option) (FF:num).
    CL_liftFueled_FueledM what oo FF = CL_liftFueled_CheckM what oo
Proof
  Cases_on `oo` >> simp [CL_liftFueled_FueledM_def, CL_liftFueled_CheckM_def,
    CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

Theorem cl_atF_cond:
  (if c then f else g) x = if c then f x else g x
Proof
  Cases_on `c` >> simp []
QED

Theorem cl_atF_option:
  (case o1 of NONE => f | SOME a => g a) x =
  (case o1 of NONE => f x | SOME a => g a x)
Proof
  Cases_on `o1` >> simp []
QED

Theorem cl_atF_fns:
  ((CL_fueledFns mode eager env).whnfCore c d e FF = (CL_pureFns mode eager env FF).whnfCore c d e) /\
  ((CL_fueledFns mode eager env).whnf d e FF = (CL_pureFns mode eager env FF).whnf d e) /\
  ((CL_fueledFns mode eager env).infer d e FF = (CL_pureFns mode eager env FF).infer d e) /\
  ((CL_fueledFns mode eager env).inferIO d e FF = (CL_pureFns mode eager env FF).inferIO d e) /\
  ((CL_fueledFns mode eager env).defeq d a b FF = (CL_pureFns mode eager env FF).defeq d a b) /\
  ((CL_fueledFns mode eager env).defeqE d a b FF = (CL_pureFns mode eager env FF).defeqE d a b)
Proof
  simp [CL_fueledFns_def, CL_whnfCore_def, CL_whnf_def, CL_inferTypeCore_def,
    CL_inferTypeIO_def, CL_isDefEqCore_def]
QED

Theorem cl_atF_expr:
  (CL_Expr_CASE e bvar fvar sort const app lam forallE letE lit proj) x =
  CL_Expr_CASE e (\n. bvar n x) (\n a. fvar n a x) (\u. sort u x)
    (\n us. const n us x) (\a b. app a b x) (\a b. lam a b x)
    (\a b. forallE a b x) (\a b c. letE a b c x) (\l. lit l x) (\n j a. proj n j a x)
Proof
  Cases_on `e` >> simp []
QED

val atF_simps = [cl_atF_fns, cl_atF_expr,
  CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
  cl_atF_cond, cl_atF_option];

(* Lean: ConLeche.iotaCertsFull_atF  Verify_Fueled.lean:96 *)
Theorem CL_iotaCertsFull_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (ty:CL_Expr) (args:CL_Expr list).
    CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d ty args FF =
      CL_iotaCertsFull_CheckM (CL_pureFns mode eager env FF) env d ty args
Proof
  rpt gen_tac >> qid_spec_tac `ty` >> Induct_on `args` >>
  Cases_on `ty` >> simp (atF_simps @ [CL_iotaCertsFull_FueledM_def, CL_iotaCertsFull_CheckM_def])
QED

(* Lean: ConLeche.defEqList_atF  Verify_Fueled.lean:126 *)
Theorem CL_defEqList_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (ass:CL_Expr list) (bs:CL_Expr list).
    CL_defEqList_FueledM (CL_fueledFns mode eager env) env d ass bs FF =
      CL_defEqList_CheckM (CL_pureFns mode eager env FF) env d ass bs
Proof
  rpt gen_tac >> qid_spec_tac `bs` >> Induct_on `ass` >>
  Cases_on `bs` >> simp (atF_simps @ [CL_defEqList_FueledM_def, CL_defEqList_CheckM_def])
QED

(* Lean: ConLeche.defeqArg_atF  Verify_Fueled.lean:150 *)
Theorem CL_defeqArg_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (ta:CL_Expr) (ty:CL_Expr) (FF:num).
    CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta ty FF =
      CL_defeqArg_CheckM (CL_pureFns mode eager env FF) d a ta ty
Proof
  simp (atF_simps @ [CL_defeqArg_FueledM_def, CL_defeqArg_CheckM_def])
QED

(* Lean: ConLeche.defeqSpine_atF  Verify_Fueled.lean:155 *)
Theorem CL_defeqSpine_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_defeqSpine_FueledM (CL_fueledFns mode eager env) env d a b FF =
      CL_defeqSpine_CheckM (CL_pureFns mode eager env FF) env d a b
Proof
  simp (atF_simps @ [CL_defeqSpine_FueledM_def, CL_defeqSpine_CheckM_def, CL_defEqList_atF])
QED

(* Lean: ConLeche.iotaIndexOk_atF  Verify_Fueled.lean:166 *)
Theorem CL_iotaIndexOk_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (mI:num) (rP:num) (cnP:num) (tyCtor:CL_Expr) (margs:CL_Expr list) (idx:CL_Expr list).
    CL_iotaIndexOk_FueledM (CL_fueledFns mode eager env) env d mI rP cnP tyCtor margs idx FF =
      CL_iotaIndexOk_CheckM (CL_pureFns mode eager env FF) env d mI rP cnP tyCtor margs idx
Proof
  simp (atF_simps @ [CL_iotaIndexOk_FueledM_def, CL_iotaIndexOk_CheckM_def, CL_defEqList_atF])
QED

(* Lean: ConLeche.reduceNat_atF  Verify_Fueled.lean:194 *)
Theorem CL_reduceNat_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_reduceNat_FueledM (CL_fueledFns mode eager env) env d e FF =
      CL_reduceNat_CheckM (CL_pureFns mode eager env FF) env d e
Proof
  rpt gen_tac >>
  Cases_on `e` >> simp (atF_simps @ [CL_reduceNat_FueledM_def, CL_reduceNat_CheckM_def]) >>
  rename1 `CL_reduceNat_FueledM _ _ _ (CL_Expr_app f a) _ = _` >>
  Cases_on `f` >> simp (atF_simps @ [CL_reduceNat_FueledM_def, CL_reduceNat_CheckM_def]) >>
  TRY (rename1 `CL_reduceNat_FueledM _ _ _ (CL_Expr_app (CL_Expr_app g b) a) _ = _` >>
       Cases_on `g` >> simp (atF_simps @ [CL_reduceNat_FueledM_def, CL_reduceNat_CheckM_def])) >>
  rename1 `CL_Expr_const n us` >> Cases_on `us` >>
  simp (atF_simps @ [CL_reduceNat_FueledM_def, CL_reduceNat_CheckM_def])
QED

(* Lean: ConLeche.ensureSort_atF  Verify_Fueled.lean:200 *)
Theorem CL_ensureSort_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_ensureSort_FueledM (CL_fueledFns mode eager env) env d e FF =
      CL_ensureSort_CheckM (CL_pureFns mode eager env FF) env d e
Proof
  simp (atF_simps @ [CL_ensureSort_FueledM_def, CL_ensureSort_CheckM_def])
QED

(* Lean: ConLeche.checkGuardRows_atF  Verify_Fueled.lean:206 *)
Theorem CL_checkGuardRows_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (guardSort:CL_Level) (FF:num) (rows:(num # CL_Expr) list).
    CL_checkGuardRows_FueledM (CL_fueledFns mode eager env).inferIO (CL_fueledFns mode eager env).whnf guardSort rows
      FF =
      CL_checkGuardRows_CheckM (CL_pureFns mode eager env FF).inferIO (CL_pureFns mode eager env FF).whnf
        guardSort
        rows
Proof
  rpt gen_tac >> Induct_on `rows` >>
  simp (atF_simps @ [CL_checkGuardRows_FueledM_def, CL_checkGuardRows_CheckM_def]) >>
  rpt strip_tac >> PairCases_on `h` >>
  simp (atF_simps @ [CL_checkGuardRows_FueledM_def, CL_checkGuardRows_CheckM_def])
QED

(* Lean: ConLeche.formerSortLoop_atF  Verify_Fueled.lean:223 *)
Theorem CL_formerSortLoop_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (n:num) (e:CL_Expr).
    CL_formerSortLoop_FueledM (CL_fueledFns mode eager env).whnf d n e FF =
      CL_formerSortLoop_CheckM (CL_pureFns mode eager env FF).whnf d n e
Proof
  rpt gen_tac >> qid_spec_tac `e` >> qid_spec_tac `d` >> Induct_on `n` >>
  simp (atF_simps @ [CL_formerSortLoop_FueledM_def, CL_formerSortLoop_CheckM_def])
QED

(* Lean: ConLeche.formerNeverZeroAt_atF  Verify_Fueled.lean:239 *)
Theorem CL_formerNeverZeroAt_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list) (FF:num).
    CL_formerNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cvT caps us FF =
      CL_formerNeverZeroAt_CheckM (CL_pureFns mode eager env FF).whnf cvT caps us
Proof
  simp (atF_simps @ [CL_formerNeverZeroAt_FueledM_def,
    CL_formerNeverZeroAt_CheckM_def, CL_formerSortLoop_atF])
QED

(* Lean: ConLeche.iotaCase3At_atF  Verify_Fueled.lean:249 *)
Theorem CL_iotaCase3At_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (isK:bool) (induct:CL_Name) (us:CL_Level list) (FF:num).
    CL_iotaCase3At_FueledM (CL_fueledFns mode eager env).whnf (CL_Env_findQ env) isK induct us FF =
      CL_iotaCase3At_CheckM (CL_pureFns mode eager env FF).whnf (CL_Env_findQ env) isK induct us
Proof
  rpt gen_tac >>
  Cases_on `CL_ctorFamily (CL_Env_findQ env) induct` >>
  simp (atF_simps @ [CL_iotaCase3At_FueledM_def, CL_iotaCase3At_CheckM_def]) >>
  PairCases_on `x` >>
  simp (atF_simps @ [CL_iotaCase3At_FueledM_def, CL_iotaCase3At_CheckM_def, CL_formerNeverZeroAt_atF])
QED
