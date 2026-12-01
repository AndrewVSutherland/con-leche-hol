Theory CL3_Kernel_TypeChecker_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Env
  CLT_Kernel_Expr CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_Kernel_Core_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.pureFns  Kernel_TypeChecker.lean:23 *)
Definition CL_pureFns_def:
  (CL_pureFns : CL_CheckMode -> bool -> CL_Env -> num -> CL_CoreFns_CheckM) (mode:CL_CheckMode) (eager:bool)
    (env:CL_Env) =
    CL_coreKnot_CheckM mode eager env (\x. x)
End

(* Lean: ConLeche.whnfCore  Kernel_TypeChecker.lean:27 *)
Definition CL_whnfCore_def:
  (CL_whnfCore : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> bool -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (e:CL_Expr)
    (cheap:bool) =
    (CL_pureFns mode eager env fuel).whnfCore cheap depth e
End

(* Lean: ConLeche.whnf  Kernel_TypeChecker.lean:33 *)
Definition CL_whnf_def:
  (CL_whnf : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (e:CL_Expr) =
    (CL_pureFns mode eager env fuel).whnf depth e
End

(* Lean: ConLeche.inferTypeCore  Kernel_TypeChecker.lean:37 *)
Definition CL_inferTypeCore_def:
  (CL_inferTypeCore : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (e:CL_Expr) =
    (CL_pureFns mode eager env fuel).infer depth e
End

(* Lean: ConLeche.inferTypeIO  Kernel_TypeChecker.lean:42 *)
Definition CL_inferTypeIO_def:
  (CL_inferTypeIO : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (e:CL_Expr) =
    (CL_pureFns mode eager env fuel).inferIO depth e
End

(* Lean: ConLeche.isDefEqCore  Kernel_TypeChecker.lean:48 *)
Definition CL_isDefEqCore_def:
  (CL_isDefEqCore : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    (CL_pureFns mode eager env fuel).defeq depth a b
End

(* Lean: ConLeche.ensureSortCore  Kernel_TypeChecker.lean:52 *)
Definition CL_ensureSortCore_def:
  (CL_ensureSortCore : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Level) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (e:CL_Expr) =
    CL_ensureSort_CheckM (CL_pureFns mode eager env fuel) env depth e
End
