Theory CL3_Verify_Knot_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Core
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Env
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_CoreIO_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfLoopFuel_succ  Verify_Knot.lean:30 *)
Theorem CL_whnfLoopFuel_succ:
  ?(n:num). CL_whnfLoopFuel = n + 1
Proof
  qexists_tac `4611686018427387903` >> simp [CL_whnfLoopFuel_def]
QED

(* Lean: ConLeche.Expr.binderOf  Verify_Knot.lean:33 *)
Definition CL_Expr_binderOf_def:
  (CL_Expr_binderOf : bool -> CL_Expr -> CL_Expr -> CL_Expr) T (t:CL_Expr) (b:CL_Expr) = CL_Expr_lam t b /\
  (CL_Expr_binderOf : bool -> CL_Expr -> CL_Expr -> CL_Expr) F (t:CL_Expr) (b:CL_Expr) = CL_Expr_forallE t b
End

(* Lean: ConLeche.Expr.binderPair?_some  Verify_Knot.lean:39 *)
Theorem CL_Expr_binderPairQ_some:
  !(lam:bool) (B1:CL_Expr) (B2:CL_Expr) (t1:CL_Expr) (b1:CL_Expr) (t2:CL_Expr) (b2:CL_Expr).
    CL_Expr_binderPairQ lam B1 B2 = SOME (t1, (b1, (t2, b2))) ==>
    B1 = CL_Expr_binderOf lam t1 b1 /\ B2 = CL_Expr_binderOf lam t2 b2
Proof
  Cases_on `lam` >> Cases_on `B1` >> Cases_on `B2` >>
  simp [CL_Expr_binderPairQ_def, CL_Expr_binderOf_def]
QED

(* Lean: ConLeche.whnfCore_succ  Verify_Knot.lean:47 *)
Theorem CL_whnfCore_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr) (c:bool).
    CL_whnfCore mode eager env (f + 1) d e c =
      CL_whnfCoreBody_CheckM mode (CL_pureFns mode eager env f) env c d e
Proof
  simp [GSYM ADD1, CL_whnfCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.whnf_succ  Verify_Knot.lean:51 *)
Theorem CL_whnf_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_whnf mode eager env (f + 1) d e = CL_whnfBody_CheckM (CL_pureFns mode eager env f) env d e
Proof
  simp [GSYM ADD1, CL_whnf_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.inferTypeCore_succ  Verify_Knot.lean:54 *)
Theorem CL_inferTypeCore_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_inferTypeCore mode eager env (f + 1) d e = CL_inferBody_CheckM (CL_pureFns mode eager env f) env d e
Proof
  simp [GSYM ADD1, CL_inferTypeCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.isDefEqCore_succ  Verify_Knot.lean:57 *)
Theorem CL_isDefEqCore_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_isDefEqCore mode eager env (f + 1) d a b =
      CL_defeqBody_CheckM mode eager (CL_pureFns mode eager env f) env d a b
Proof
  simp [GSYM ADD1, CL_isDefEqCore_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.pureFnsIO_whnf  Verify_Knot.lean:68 *)
Theorem CL_pureFnsIO_whnf:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    (CL_pureFnsIO mode eager env f).whnf d e = CL_whnf mode eager env f d e
Proof
  rpt gen_tac >> Cases_on `f` >>
  simp [GSYM ADD1, CL_whnf_def, CL_pureFnsIO_def, CL_coreKnotIO_CheckM_def,
        CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.pureFnsIO_defeq  Verify_Knot.lean:72 *)
Theorem CL_pureFnsIO_defeq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    (CL_pureFnsIO mode eager env f).defeq d a b = CL_isDefEqCore mode eager env f d a b
Proof
  rpt gen_tac >> Cases_on `f` >>
  simp [GSYM ADD1, CL_isDefEqCore_def, CL_pureFnsIO_def, CL_coreKnotIO_CheckM_def,
        CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.ensureSortIO_def  Verify_Knot.lean:76 *)
Theorem CL_ensureSortIO_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_ensureSort_CheckM (CL_pureFnsIO mode eager env f) env d e = CL_ensureSortCore mode eager env f d e
Proof
  simp [CL_ensureSortCore_def, CL_ensureSort_CheckM_def, CL_pureFnsIO_whnf, CL_whnf_def]
QED

(* Lean: ConLeche.inferTypeCoreIO_succ  Verify_Knot.lean:80 *)
Theorem CL_inferTypeCoreIO_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_inferTypeCoreIO mode eager env (f + 1) d e =
      CL_inferBodyIO_CheckM (CL_pureFnsIO mode eager env f) env d e
Proof
  simp [GSYM ADD1, CL_inferTypeCoreIO_def, CL_pureFnsIO_def, CL_coreKnotIO_CheckM_def]
QED

(* Lean: ConLeche.inferIO_def  Verify_Knot.lean:84 *)
Theorem CL_inferIO_def:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    (CL_pureFnsIO mode eager env f).infer d e = CL_inferTypeCoreIO mode eager env f d e
Proof
  simp [CL_inferTypeCoreIO_def]
QED

(* Lean: ConLeche.inferTypeCoreIO_zero  Verify_Knot.lean:87 *)
Theorem CL_inferTypeCoreIO_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr).
    CL_inferTypeCoreIO mode eager env 0 d e =
      CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))
Proof
  simp [CL_inferTypeCoreIO_def, CL_pureFnsIO_def, CL_coreKnotIO_CheckM_def]
QED

(* Lean: ConLeche.inferTypeIO_succ  Verify_Knot.lean:97 *)
Theorem CL_inferTypeIO_succ:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (d:num) (e:CL_Expr).
    CL_inferTypeIO mode eager env (f + 1) d e =
      CL_inferBodyIO_CheckM (CL_CoreFns_ioView_CheckM (CL_pureFns mode eager env f)) env d e
Proof
  simp [GSYM ADD1, CL_inferTypeIO_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED

(* Lean: ConLeche.inferTypeIO_zero  Verify_Knot.lean:104 *)
Theorem CL_inferTypeIO_zero:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr).
    CL_inferTypeIO mode eager env 0 d e =
      CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))
Proof
  simp [CL_inferTypeIO_def, CL_pureFns_def, CL_coreKnot_CheckM_def]
QED
