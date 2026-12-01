Theory CL3_Verify_Fueled_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT3_Kernel_Name
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Kernel_CoreDefs_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fueledFields_atF[local]:
  ((CL_fueledFns mode eager env).whnfCore c d e ff =
   (CL_pureFns mode eager env ff).whnfCore c d e) /\
  ((CL_fueledFns mode eager env).whnf d e ff =
   (CL_pureFns mode eager env ff).whnf d e) /\
  ((CL_fueledFns mode eager env).infer d e ff =
   (CL_pureFns mode eager env ff).infer d e) /\
  ((CL_fueledFns mode eager env).defeq d a b ff =
   (CL_pureFns mode eager env ff).defeq d a b) /\
  ((CL_fueledFns mode eager env).defeqE d a b ff =
   (CL_pureFns mode eager env ff).defeqE d a b) /\
  ((CL_fueledFns mode eager env).inferIO d e ff =
   (CL_pureFns mode eager env ff).inferIO d e)
Proof
  simp [CL_fueledFns_def, CL_whnfCore_def, CL_whnf_def, CL_inferTypeCore_def,
        CL_isDefEqCore_def, CL_inferTypeIO_def]
QED

(* Push fixed-fuel application through the branch structure, then
   rewrite each already-translated callee at that same fuel. *)
val case_at_f = map (fn ty => DatatypeSimps.mk_case_rator_thm_tyinfo
                                    (valOf (TypeBase.fetch ty)))
  [``:'a option``, ``:bool``, ``:CL_Expr``, ``:CL_DeltaStep``,
   ``:CL_LazyRes``, ``:CL_Literal``, ``:'a list``, ``:num``];

fun at_f defs extra = simp (defs @ extra @ case_at_f @
  [COND_RATOR, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
   fueledFields_atF, CL_liftFueled_atF, CL_defEqList_atF, CL_reduceNat_atF,
   CL_ensureSort_atF, CL_checkProjGuard_atF, CL_propIrrel_atF, CL_etaCert_atF,
   CL_stuckIrrel_atF, CL_defeqSpine_atF, CL_defeqArg_atF, CL_reduceProjCore_atF,
   CL_quickDefEq_atF, CL_defeqOffset_atF]);

(* Lean: ConLeche.tryUnfoldProjApp_atF  Verify_Fueled.lean:611 *)
Theorem CL_tryUnfoldProjApp_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_tryUnfoldProjApp_FueledM (CL_fueledFns mode eager env) d e FF =
      CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env FF) d e
Proof
  at_f [CL_tryUnfoldProjApp_FueledM_def, CL_tryUnfoldProjApp_CheckM_def] []
QED

(* Lean: ConLeche.deltaQuick_atF  Verify_Fueled.lean:617 *)
Theorem CL_deltaQuick_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_deltaQuick_FueledM mi (CL_fueledFns mode eager env) d a b FF =
      CL_deltaQuick_CheckM mi (CL_pureFns mode eager env FF) d a b
Proof
  at_f [CL_deltaQuick_FueledM_def, CL_deltaQuick_CheckM_def] []
QED

(* Lean: ConLeche.lazyDeltaStep_atF  Verify_Fueled.lean:623 *)
Theorem CL_lazyDeltaStep_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_lazyDeltaStep_FueledM mi (CL_fueledFns mode eager env) env d a b FF =
      CL_lazyDeltaStep_CheckM mi (CL_pureFns mode eager env FF) env d a b
Proof
  at_f [CL_lazyDeltaStep_FueledM_def, CL_lazyDeltaStep_CheckM_def]
    [CL_deltaQuick_atF, CL_tryUnfoldProjApp_atF]
QED

(* Lean: ConLeche.lazyDeltaReduction_atF  Verify_Fueled.lean:629 *)
Theorem CL_lazyDeltaReduction_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (ei:bool) (env:CL_Env) (d:num) (FF:num) (n:num) (a:CL_Expr) (b:CL_Expr).
    CL_lazyDeltaReduction_FueledM mi ei (CL_fueledFns mode eager env) env d n a b FF =
      CL_lazyDeltaReduction_CheckM mi ei (CL_pureFns mode eager env FF) env d n a b
Proof
  rpt gen_tac >> qid_spec_tac `b` >> qid_spec_tac `a` >> Induct_on `n` >>
  at_f [CL_lazyDeltaReduction_FueledM_def, CL_lazyDeltaReduction_CheckM_def]
    [CL_lazyDeltaStep_atF] >> fs []
QED

(* Lean: ConLeche.lazyDeltaProjReduction_atF  Verify_Fueled.lean:638 *)
Theorem CL_lazyDeltaProjReduction_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (sn:CL_Name) (i:num) (FF:num) (n:num) (a:CL_Expr) (b:CL_Expr).
    CL_lazyDeltaProjReduction_FueledM mi (CL_fueledFns mode eager env) env d sn i n a b FF =
      CL_lazyDeltaProjReduction_CheckM mi (CL_pureFns mode eager env FF) env d sn i n a b
Proof
  rpt gen_tac >> qid_spec_tac `b` >> qid_spec_tac `a` >> Induct_on `n` >>
  at_f [CL_lazyDeltaProjReduction_FueledM_def, CL_lazyDeltaProjReduction_CheckM_def]
    [CL_lazyDeltaStep_atF] >> fs []
QED

(* Lean: ConLeche.defeqProjPair_atF  Verify_Fueled.lean:647 *)
Theorem CL_defeqProjPair_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_defeqProjPair_FueledM mi (CL_fueledFns mode eager env) env d a b FF =
      CL_defeqProjPair_CheckM mi (CL_pureFns mode eager env FF) env d a b
Proof
  rpt gen_tac >> Cases_on `a` >> Cases_on `b` >>
  at_f [CL_defeqProjPair_FueledM_def, CL_defeqProjPair_CheckM_def]
    [CL_lazyDeltaProjReduction_atF]
QED

(* Lean: ConLeche.defeqStuck_atF  Verify_Fueled.lean:653 *)
Theorem CL_defeqStuck_atF:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_defeqStuck_FueledM mi (CL_fueledFns mode eager env) env d a b FF =
      CL_defeqStuck_CheckM mi (CL_pureFns mode eager env FF) env d a b
Proof
  rpt gen_tac >> Cases_on `a` >> Cases_on `b` >>
  at_f [CL_defeqStuck_FueledM_def, CL_defeqStuck_CheckM_def]
    []
QED

(* Only the fixed-fuel result of the continuation is needed here. *)
Theorem whnfStep_atF_pointwise[local]:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
    (!e. k e FF = kF e) ==>
    !e. CL_whnfStep_FueledM (CL_fueledFns mode eager env) env d k e FF =
        CL_whnfStep_CheckM (CL_pureFns mode eager env FF) env d kF e
Proof
  rpt strip_tac >>
  at_f [CL_whnfStep_FueledM_def, CL_whnfStep_CheckM_def] [] >> fs []
QED

(* Lean: ConLeche.whnfStep_atF  Verify_Fueled.lean:725 *)
Theorem CL_whnfStep_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    (!(kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(e:CL_Expr). k e FF = kF e) ==>
       (!(e:CL_Expr).
          CL_whnfStep_FueledM (CL_fueledFns mode eager env) env d k e FF =
            CL_whnfStep_CheckM (CL_pureFns mode eager env FF) env d kF e))
Proof
  metis_tac [whnfStep_atF_pointwise]
QED

(* Lean: ConLeche.whnfLoop_atF  Verify_Fueled.lean:732 *)
Theorem CL_whnfLoop_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (n:num) (e:CL_Expr).
    CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n e FF =
      CL_whnfLoop_CheckM (CL_pureFns mode eager env FF) env d n e
Proof
  rpt gen_tac >> qid_spec_tac `e` >> Induct_on `n` >>
  simp [CL_whnfLoop_FueledM_def, CL_whnfLoop_CheckM_def, CL_FueledM_throw_def] >>
  metis_tac [whnfStep_atF_pointwise]
QED

(* Lean: ConLeche.whnfBody_atF  Verify_Fueled.lean:739 *)
Theorem CL_whnfBody_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_whnfBody_FueledM (CL_fueledFns mode eager env) env d e FF =
      CL_whnfBody_CheckM (CL_pureFns mode eager env FF) env d e
Proof
  at_f [CL_whnfBody_FueledM_def, CL_whnfBody_CheckM_def] [CL_whnfLoop_atF]
QED

(* Lean: ConLeche.inferBody_atF  Verify_Fueled.lean:744 *)
Theorem CL_inferBody_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_inferBody_FueledM (CL_fueledFns mode eager env) env d e FF =
      CL_inferBody_CheckM (CL_pureFns mode eager env FF) env d e
Proof
  rpt gen_tac >> Cases_on `e` >> at_f [CL_inferBody_FueledM_def, CL_inferBody_CheckM_def] [] >>
  rename1 `CL_Expr_lit lit` >> Cases_on `lit` >>
  at_f [CL_inferBody_FueledM_def, CL_inferBody_CheckM_def] []
QED

Theorem ensureSort_ioView[local]:
  (CL_ensureSort_FueledM (CL_CoreFns_ioView_FueledM rf) env d e =
   CL_ensureSort_FueledM rf env d e) /\
  (CL_ensureSort_CheckM (CL_CoreFns_ioView_CheckM rc) env d e =
   CL_ensureSort_CheckM rc env d e)
Proof
  simp [CL_ensureSort_CheckM_def, CL_ensureSort_FueledM_def,
        CL_CoreFns_ioView_CheckM_def, CL_CoreFns_ioView_FueledM_def]
QED

(* Lean: ConLeche.inferBodyIO_atF  Verify_Fueled.lean:750 *)
Theorem CL_inferBodyIO_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num).
    CL_inferBodyIO_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env d e FF =
      CL_inferBodyIO_CheckM (CL_CoreFns_ioView_CheckM (CL_pureFns mode eager env FF)) env d e
Proof
  rpt gen_tac >> Cases_on `e` >>
  at_f [CL_inferBodyIO_FueledM_def, CL_inferBodyIO_CheckM_def]
    [ensureSort_ioView, CL_CoreFns_ioView_CheckM_def, CL_CoreFns_ioView_FueledM_def] >>
  rename1 `CL_Expr_lit lit` >> Cases_on `lit` >>
  at_f [CL_inferBodyIO_FueledM_def, CL_inferBodyIO_CheckM_def] []
QED

(* Lean: ConLeche.defeqLazy_atF  Verify_Fueled.lean:761 *)
Theorem CL_defeqLazy_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_defeqLazy_FueledM mode eager (CL_fueledFns mode eager env) env d a b FF =
      CL_defeqLazy_CheckM mode eager (CL_pureFns mode eager env FF) env d a b
Proof
  at_f [CL_defeqLazy_FueledM_def, CL_defeqLazy_CheckM_def]
    [CL_lazyDeltaReduction_atF, CL_defeqProjPair_atF, CL_defeqStuck_atF]
QED

(* Lean: ConLeche.defeqBody_atF  Verify_Fueled.lean:767 *)
Theorem CL_defeqBody_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (FF:num).
    CL_defeqBody_FueledM mode eager (CL_fueledFns mode eager env) env d a b FF =
      CL_defeqBody_CheckM mode eager (CL_pureFns mode eager env FF) env d a b
Proof
  at_f [CL_defeqBody_FueledM_def, CL_defeqBody_CheckM_def] [CL_defeqLazy_atF]
QED
