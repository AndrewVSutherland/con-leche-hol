Theory CL3_Verify_Knot_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_CoreDefs CLT_Kernel_Name
  CLT3_Kernel_Core CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Kernel_CoreIO_1
  CL3_Verify_Knot_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferBodyIO_congr  Verify_Knot.lean:108 *)
Theorem CL_inferBodyIO_congr:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    r1.whnf = r2.whnf ==>
    r1.infer = r2.infer ==>
    r1.defeq = r2.defeq ==>
    (!(d:num) (e:CL_Expr). CL_inferBodyIO_CheckM r1 env d e = CL_inferBodyIO_CheckM r2 env d e)
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >> Cases_on `e` >>
  gvs [CL_inferBodyIO_CheckM_def, CL_ensureSort_CheckM_def] >>
  rename1 `CL_Expr_lit lit` >> Cases_on `lit` >> simp [CL_inferBodyIO_CheckM_def]
QED

(* Lean: ConLeche.inferTypeIO_on  Verify_Knot.lean:119 *)
Theorem CL_inferTypeIO_on:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_inferTypeIO mode eager env f d e = CL_inferTypeCoreIO mode eager env f d e
Proof
  qx_genl_tac [`mode`, `eager`, `env`] >> Induct_on `f` >>
  simp [CL_inferTypeIO_def, CL_inferTypeCoreIO_def, CL_pureFns_def,
        CL_pureFnsIO_def, CL_coreKnot_CheckM_def, CL_coreKnotIO_CheckM_def] >>
  rpt gen_tac >> irule CL_inferBodyIO_congr >>
  gvs [CL_CoreFns_ioView_CheckM_def, FUN_EQ_THM, CL_inferTypeIO_def,
       CL_inferTypeCoreIO_def, CL_pureFns_def, CL_pureFnsIO_def] >>
  Cases_on `f` >>
  simp [GSYM ADD1, CL_coreKnot_CheckM_def, CL_coreKnotIO_CheckM_def]
QED

(* Lean: ConLeche.whnfCore_def  Verify_Knot.lean:140 *)
Theorem CL_whnfCore_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr) (c:bool).
    (CL_pureFns mode eager env f).whnfCore c d e = CL_whnfCore mode eager env f d e c
Proof
  simp [CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def]
QED

(* Lean: ConLeche.whnf_def  Verify_Knot.lean:143 *)
Theorem CL_whnf_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    (CL_pureFns mode eager env f).whnf d e = CL_whnf mode eager env f d e
Proof
  simp [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def]
QED

(* Lean: ConLeche.infer_def  Verify_Knot.lean:146 *)
Theorem CL_infer_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    (CL_pureFns mode eager env f).infer d e = CL_inferTypeCore mode eager env f d e
Proof
  simp [CL_inferTypeCore_def]
QED

(* Lean: ConLeche.defeqE_def  Verify_Knot.lean:152 *)
Theorem CL_defeqE_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    (CL_pureFns mode eager env f).defeqE d a b = CL_isDefEqCore mode T env f d a b
Proof
  Cases_on `f` >>
  simp [CL_isDefEqCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.argEager  Verify_Knot.lean:159 *)
Definition CL_argEager_def:
  (CL_argEager : bool -> CL_Expr -> bool) (eager:bool) (a:CL_Expr) <=>
    if CL_Expr_isEagerReduce a then T else eager
End

(* Lean: ConLeche.defeqArg_def  Verify_Knot.lean:164 *)
Theorem CL_defeqArg_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (a:CL_Expr) (ta:CL_Expr) (ty:CL_Expr).
    CL_defeqArg_CheckM (CL_pureFns mode eager env f) d a ta ty =
      CL_isDefEqCore mode (CL_argEager eager a) env f d ta ty
Proof
  rw [CL_defeqArg_CheckM_def, CL_argEager_def, CL_defeqE_def, CL_isDefEqCore_def]
QED

(* Lean: ConLeche.whnfCore_zero  Verify_Knot.lean:174 *)
Theorem CL_whnfCore_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (c:bool).
    CL_whnfCore mode eager env 0 d e c =
      CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))
Proof
  simp [CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.whnf_zero  Verify_Knot.lean:178 *)
Theorem CL_whnf_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr).
    CL_whnf mode eager env 0 d e = CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))
Proof
  simp [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCore_zero  Verify_Knot.lean:181 *)
Theorem CL_inferTypeCore_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr).
    CL_inferTypeCore mode eager env 0 d e =
      CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))
Proof
  simp [CL_inferTypeCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.isDefEqCore_zero  Verify_Knot.lean:184 *)
Theorem CL_isDefEqCore_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_isDefEqCore mode eager env 0 d a b =
      CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
Proof
  simp [CL_isDefEqCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.ensureSort_def  Verify_Knot.lean:187 *)
Theorem CL_ensureSort_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_ensureSort_CheckM (CL_pureFns mode eager env f) env d e = CL_ensureSortCore mode eager env f d e
Proof
  simp [CL_ensureSortCore_def]
QED

(* Lean: ConLeche.iotaRecFueled  Verify_Knot.lean:194 *)
Definition CL_iotaRecFueled_def:
  (CL_iotaRecFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_iotaRec_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.iotaCertsFullFueled  Verify_Knot.lean:197 *)
Definition CL_iotaCertsFullFueled_def:
  (CL_iotaCertsFullFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_iotaCertsFull_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.iotaIndexOkFueled  Verify_Knot.lean:200 *)
Definition CL_iotaIndexOkFueled_def:
  (CL_iotaIndexOkFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> num -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_iotaIndexOk_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.defEqListFueled  Verify_Knot.lean:204 *)
Definition CL_defEqListFueled_def:
  (CL_defEqListFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defEqList_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.proofIrrelFueled  Verify_Knot.lean:208 *)
Definition CL_proofIrrelFueled_def:
  (CL_proofIrrelFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_proofIrrel_CheckM (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.propIrrelFueled  Verify_Knot.lean:212 *)
Definition CL_propIrrelFueled_def:
  (CL_propIrrelFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_propIrrel_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.stuckIrrelFueled  Verify_Knot.lean:216 *)
Definition CL_stuckIrrelFueled_def:
  (CL_stuckIrrelFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_stuckIrrel_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.structEtaCertFueled  Verify_Knot.lean:220 *)
Definition CL_structEtaCertFueled_def:
  (CL_structEtaCertFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_structEtaCert_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.structEtaCertWithFueled  Verify_Knot.lean:224 *)
Definition CL_structEtaCertWithFueled_def:
  (CL_structEtaCertWithFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_structEtaCertWith_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.structUnitCertFueled  Verify_Knot.lean:228 *)
Definition CL_structUnitCertFueled_def:
  (CL_structUnitCertFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_structUnitCert_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.structEtaFullFueled  Verify_Knot.lean:232 *)
Definition CL_structEtaFullFueled_def:
  (CL_structEtaFullFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_structEtaFull_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.structEtaExpandFueled  Verify_Knot.lean:235 *)
Definition CL_structEtaExpandFueled_def:
  (CL_structEtaExpandFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_structEtaExpand_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.isPropTypeFueled  Verify_Knot.lean:238 *)
Definition CL_isPropTypeFueled_def:
  (CL_isPropTypeFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_isPropType_CheckM (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.unitLikeLoopFueled  Verify_Knot.lean:241 *)
Definition CL_unitLikeLoopFueled_def:
  (CL_unitLikeLoopFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_unitLikeLoop_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.etaCertFueled  Verify_Knot.lean:244 *)
Definition CL_etaCertFueled_def:
  (CL_etaCertFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (d:num)
    (ty:CL_Expr)
    (body:CL_Expr)
    (b:CL_Expr) =
    CL_etaCert_CheckM mode (CL_pureFns mode eager env fuel) env d ty body b
End

(* Lean: ConLeche.majorToCtorFueled  Verify_Knot.lean:248 *)
Definition CL_majorToCtorFueled_def:
  (CL_majorToCtorFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_majorToCtor_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.litMajorToCtorFueled  Verify_Knot.lean:251 *)
Definition CL_litMajorToCtorFueled_def:
  (CL_litMajorToCtorFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_litMajorToCtor_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.prepareMajorFueled  Verify_Knot.lean:255 *)
Definition CL_prepareMajorFueled_def:
  (CL_prepareMajorFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_prepareMajor_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.projLitToCtorFueled  Verify_Knot.lean:258 *)
Definition CL_projLitToCtorFueled_def:
  (CL_projLitToCtorFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_projLitToCtor_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.reduceNatFueled  Verify_Knot.lean:261 *)
Definition CL_reduceNatFueled_def:
  (CL_reduceNatFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_reduceNat_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.defeqSpineFueled  Verify_Knot.lean:265 *)
Definition CL_defeqSpineFueled_def:
  (CL_defeqSpineFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqSpine_CheckM (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.reduceProjCoreFueled  Verify_Knot.lean:269 *)
Definition CL_reduceProjCoreFueled_def:
  (CL_reduceProjCoreFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Name -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_reduceProjCore_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.quickDefEqFueled  Verify_Knot.lean:273 *)
Definition CL_quickDefEqFueled_def:
  (CL_quickDefEqFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool option) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_quickDefEq_CheckM mode (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.defeqBindersFueled  Verify_Knot.lean:277 *)
Definition CL_defeqBindersFueled_def:
  (CL_defeqBindersFueled : CL_CheckMode -> bool -> CL_Env -> num -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqBinders_CheckM mode (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.defeqBindersInnerFueled  Verify_Knot.lean:281 *)
Definition CL_defeqBindersInnerFueled_def:
  (CL_defeqBindersInnerFueled : CL_CheckMode -> bool -> CL_Env -> num -> bool -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqBindersInner_CheckM mode (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.defeqOffsetFueled  Verify_Knot.lean:284 *)
Definition CL_defeqOffsetFueled_def:
  (CL_defeqOffsetFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool option) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqOffset_CheckM (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.tryUnfoldProjAppFueled  Verify_Knot.lean:288 *)
Definition CL_tryUnfoldProjAppFueled_def:
  (CL_tryUnfoldProjAppFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_tryUnfoldProjApp_CheckM (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.deltaQuickFueled  Verify_Knot.lean:292 *)
Definition CL_deltaQuickFueled_def:
  (CL_deltaQuickFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_deltaQuick_CheckM mode (CL_pureFns mode eager env fuel)
End

(* Lean: ConLeche.lazyDeltaStepFueled  Verify_Knot.lean:296 *)
Definition CL_lazyDeltaStepFueled_def:
  (CL_lazyDeltaStepFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_lazyDeltaStep_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.lazyDeltaReductionFueled  Verify_Knot.lean:300 *)
Definition CL_lazyDeltaReductionFueled_def:
  (CL_lazyDeltaReductionFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_lazyDeltaReduction_CheckM mode eager (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.lazyDeltaProjReductionFueled  Verify_Knot.lean:304 *)
Definition CL_lazyDeltaProjReductionFueled_def:
  (CL_lazyDeltaProjReductionFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_lazyDeltaProjReduction_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.defeqProjPairFueled  Verify_Knot.lean:309 *)
Definition CL_defeqProjPairFueled_def:
  (CL_defeqProjPairFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqProjPair_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.defeqStuckFueled  Verify_Knot.lean:313 *)
Definition CL_defeqStuckFueled_def:
  (CL_defeqStuckFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqStuck_CheckM mode (CL_pureFns mode eager env fuel) env
End

(* Lean: ConLeche.defeqLazyFueled  Verify_Knot.lean:317 *)
Definition CL_defeqLazyFueled_def:
  (CL_defeqLazyFueled : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num) =
    CL_defeqLazy_CheckM mode eager (CL_pureFns mode eager env fuel) env
End
