Theory CLT3_Kernel_Core
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Basis_Names CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.WhnfStep  ConLeche/Kernel/Core.lean:1098-1107 *)
Datatype:
  CL_WhnfStep =
    CL_WhnfStep_done CL_Expr
  | CL_WhnfStep_cont CL_Expr
End

(* Lean: ConLeche.bindersFuel  ConLeche/Kernel/Core.lean:1446-1449 *)
Definition CL_bindersFuel_def:
  CL_bindersFuel = 4611686018427387904
End

(* Lean: ConLeche.liftFueled  ConLeche/Kernel/Core.lean:155-166 *)
Definition CL_liftFueled_def:
  (CL_liftFueled : CL_String -> 'alpha option -> CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except)
    what
    (SOME a) =
    CL_StateT_pure a /\
  (CL_liftFueled : CL_String -> 'alpha option -> CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except)
    what
    NONE =
    CL_StateT_throw (CL_CheckError_notImplemented (I (CL_Str "resource limit: fuel exhausted: ") ++ I what))
End

(* Lean: ConLeche.DeltaStep  ConLeche/Kernel/Core.lean:1558-1565 *)
Datatype:
  CL_DeltaStep =
    CL_DeltaStep_cont CL_Expr CL_Expr
  | CL_DeltaStep_eq
  | CL_DeltaStep_diff
  | CL_DeltaStep_unknown
End

(* Lean: ConLeche.Expr.headIsProj  ConLeche/Kernel/Core.lean:1542-1546 *)
Definition CL_Expr_headIsProj_def:
  CL_Expr_headIsProj e <=> case CL_Expr_getAppFn e of CL_Expr_proj _ _ _ => T | _ => F
End

(* Lean: ConLeche.defeqLoopFuel  ConLeche/Kernel/Core.lean:1644-1650 *)
Definition CL_defeqLoopFuel_def:
  CL_defeqLoopFuel = 4611686018427387904
End

(* Lean: ConLeche.unitLikeFuel  ConLeche/Kernel/Core.lean:447-450 *)
Definition CL_unitLikeFuel_def:
  CL_unitLikeFuel = 4611686018427387904
End

(* Lean: ConLeche.Expr.isLit  ConLeche/Kernel/Core.lean:1122-1125 *)
Definition CL_Expr_isLit_def:
  (CL_Expr_isLit (CL_Expr_lit _) <=> T) /\
  (CL_Expr_isLit _ <=> F)
End

(* Lean: ConLeche.Expr.isNatZero  ConLeche/Kernel/Core.lean:1515-1519 *)
Definition CL_Expr_isNatZero_def:
  (CL_Expr_isNatZero (CL_Expr_lit (CL_Literal_natVal 0)) <=> T) /\
  (CL_Expr_isNatZero (CL_Expr_const c []) <=> c = CL_natZeroName) /\
  (CL_Expr_isNatZero _ <=> F)
End

(* Lean: ConLeche.Expr.natPred?  ConLeche/Kernel/Core.lean:1521-1526 *)
Definition CL_Expr_natPredQ_def:
  CL_Expr_natPredQ (CL_Expr_lit (CL_Literal_natVal (SUC n))) = SOME (CL_Expr_lit (CL_Literal_natVal n)) /\
  CL_Expr_natPredQ (CL_Expr_app (CL_Expr_const c []) x) = (if c = CL_natSuccName then SOME x else NONE) /\
  CL_Expr_natPredQ _ = NONE
End

(* Lean: ConLeche.LazyRes  ConLeche/Kernel/Core.lean:1637-1642 *)
Datatype:
  CL_LazyRes =
    CL_LazyRes_verdict bool
  | CL_LazyRes_unknown CL_Expr CL_Expr
End

(* Lean: ConLeche.Expr.isStrLit  ConLeche/Kernel/Core.lean:789-793 *)
Definition CL_Expr_isStrLit_def:
  (CL_Expr_isStrLit (CL_Expr_lit (CL_Literal_strVal _)) <=> T) /\
  (CL_Expr_isStrLit _ <=> F)
End

(* Lean: ConLeche.whnfCoreLoopFuel  ConLeche/Kernel/Core.lean:1080-1096 *)
Definition CL_whnfCoreLoopFuel_def:
  CL_whnfCoreLoopFuel = 4611686018427387904
End

(* Lean: ConLeche.whnfLoopFuel  ConLeche/Kernel/Core.lean:1109-1120 *)
Definition CL_whnfLoopFuel_def:
  CL_whnfLoopFuel = 4611686018427387904
End

(* Lean: ConLeche.projIndexedStructLike  ConLeche/Kernel/Core.lean:70-95 *)
Definition CL_projIndexedStructLike_def:
  CL_projIndexedStructLike findQ TT sn i nArgs <=>
    TT = sn /\
    (case findQ TT of
       SOME (CL_ConstantInfo_indInfo _ caps) =>
           (case caps.ctors of
              [c] =>
                  caps.nparams < nArgs /\
                  (case findQ c of SOME (CL_ConstantInfo_ctorInfo _ _ nF _) => i < nF | _ => F)
            | _ => F)
     | _ => F)
End

(* Lean: ConLeche.projMissError  ConLeche/Kernel/Core.lean:97-110 *)
Definition CL_projMissError_def:
  CL_projMissError findQ hasTable TT sn i nArgs =
    if hasTable then
      CL_CheckError_invalid (CL_Str "projection index out of range")
    else if CL_projIndexedStructLike findQ TT sn i nArgs then
      CL_CheckError_notImplemented (CL_Str "projection on an indexed structure-like type")
    else
      CL_CheckError_invalid (CL_Str "invalid projection: not a structure-like type, or no such field")
End

(* Lean: ConLeche.unknownConstError  ConLeche/Kernel/Core.lean:50-68 *)
Definition CL_unknownConstError_def:
  CL_unknownConstError n =
    if n = CL_sorryAxName then
      CL_CheckError_notImplemented (CL_Str "use of the sorryAx axiom")
    else
      CL_CheckError_invalid (I (CL_Str "unknown constant ") ++ CL_Name_render n)
End

(* Lean: ConLeche.checkFuel  ConLeche/Kernel/Core.lean:1925-1944 *)
Definition CL_checkFuel_def:
  CL_checkFuel = 4611686018427387904
End
