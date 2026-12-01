Theory CLT3_Kernel_Inductives_IotaEq
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.IotaParts  ConLeche/Kernel/Inductives/IotaEq.lean:55-62 *)
Datatype:
  CL_IotaParts = <|
    fieldDoms : CL_Expr list ;
    idx : CL_Expr list ;
    us : CL_Level list ;
    params : CL_Expr list
  |>
End

(* Lean: ConLeche.Expr.piTele  ConLeche/Kernel/Inductives/IotaEq.lean:83-86 *)
Definition CL_Expr_piTele_def:
  CL_Expr_piTele (CL_Expr_forallE _ b) = (FST (CL_Expr_piTele b) + 1, SND (CL_Expr_piTele b)) /\
  CL_Expr_piTele e = (0, e)
End

(* Lean: ConLeche.iotaFrame  ConLeche/Kernel/Inductives/IotaEq.lean:45-53 *)
Definition CL_iotaFrame_def:
  CL_iotaFrame (cv:CL_ConstantVal) mI rP =
    case CL_Expr_stripPis rP cv.type of
      NONE => NONE
    | SOME xx =>
          (let (pre, rest) = xx in
           case CL_Expr_stripPis (mI - rP + 1) rest of
             NONE => NONE
           | SOME xx1 =>
                 (let (doms, body) = xx1 in
                  case CL_motiveLevelQ pre (mI - rP) body of
                    NONE => NONE
                  | SOME u => SOME (pre, (doms, (body, u)))))
End

(* Lean: ConLeche.minorsOf  ConLeche/Kernel/Inductives/IotaEq.lean:88-94 *)
Definition CL_minorsOf_def:
  CL_minorsOf pre mot =
    FILTER
      (\q.
         case CL_Expr_getAppFn (SND (CL_Expr_piTele (CL_List_getD pre q CL_instInhabitedExpr))) of
           CL_Expr_bvar m =>
               mot < q /\ m = FST (CL_Expr_piTele (CL_List_getD pre q CL_instInhabitedExpr)) + (q - 1 - mot)
         | _ => F)
      (COUNT_LIST (LENGTH pre))
End

(* Lean: ConLeche.iotaEqMk  ConLeche/Kernel/Inductives/IotaEq.lean:64-79 *)
Definition CL_iotaEqMk_def:
  CL_iotaEqMk (cv:CL_ConstantVal) rP nIdx pre body u (rl:CL_RecRule) (pt:CL_IotaParts) =
    let nF = rl.nfields in
    let xs = MAP (\i. CL_Expr_bvar (rP + nF - 1 - i)) (COUNT_LIST rP) in
    let fs = MAP (\j. CL_Expr_bvar (nF - 1 - j)) (COUNT_LIST nF) in
    let major = CL_Expr_mkAppN (CL_Expr_const rl.ctor pt.us)
            (MAP (\x. CL_Expr_liftLooseBVars nF 0 x) pt.params ++ fs) in
    let lhs = CL_Expr_mkAppN (CL_Expr_const cv.name (MAP CL_Level_param cv.levelParams))
            (xs ++ pt.idx ++ [major]) in
    let rhs = CL_Expr_mkAppN rl.rhs (xs ++ fs) in
    let ty = CL_Expr_instantiateLift (CL_Expr_liftLooseBVars nF (nIdx + 1) body) (major :: REVERSE pt.idx) 0 in
    FOLDR CL_Expr_forallE (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
      (pre ++ pt.fieldDoms)
End

(* Lean: ConLeche.iotaPartsOf  ConLeche/Kernel/Inductives/IotaEq.lean:96-115 *)
Definition CL_iotaPartsOf_def:
  CL_iotaPartsOf (cv:CL_ConstantVal) mI rP i (rl:CL_RecRule) =
    let nF = rl.nfields in
    let nIdx = mI - rP in
    case CL_iotaFrame cv mI rP of
      NONE => NONE
    | SOME xx =>
          (let (pre, (doms, (body, _))) = xx in
           case CL_Expr_getAppFn body of
             CL_Expr_bvar k =>
                 (case oEL i (CL_minorsOf pre (rP + nIdx - k)) of
                    NONE => NONE
                  | SOME q =>
                        (case CL_Expr_stripPis nF (CL_List_getD pre q CL_instInhabitedExpr) of
                           NONE => NONE
                         | SOME xx1 =>
                               (let (fd, inner) = xx1 in
                                case CL_Expr_getAppFn (CL_List_getD doms nIdx CL_instInhabitedExpr) of
                                  CL_Expr_const _ us =>
                                      (let args = CL_Expr_getAppArgs
                                               (CL_List_getD doms nIdx CL_instInhabitedExpr) in
                                       SOME
                                         (<| fieldDoms := MAPi (\j d. CL_Expr_liftLooseBVars (rP - q) j d) fd ; idx := MAP (\a. CL_Expr_liftLooseBVars (rP - q) nF (CL_Expr_dropVars (FST (CL_Expr_piTele inner)) a)) (TAKE nIdx (CL_Expr_getAppArgs (SND (CL_Expr_piTele inner)))) ; us := us ; params := MAP (CL_Expr_dropVars nIdx) (TAKE (LENGTH args - nIdx) args) |> : CL_IotaParts))
                                | _ => NONE)))
           | _ => NONE)
End

(* Lean: ConLeche.iotaEqOf  ConLeche/Kernel/Inductives/IotaEq.lean:117-122 *)
Definition CL_iotaEqOf_def:
  CL_iotaEqOf (cv:CL_ConstantVal) mI rP i (rl:CL_RecRule) =
    case CL_iotaFrame cv mI rP of
      NONE => NONE
    | SOME xx =>
          (let (pre, (_, (body, u))) = xx in
           case CL_iotaPartsOf cv mI rP i rl of
             NONE => NONE
           | SOME pt => SOME (CL_iotaEqMk cv rP (mI - rP) pre body u rl pt))
End
