Theory CLT3_Cached_IotaReadC
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CheckerC CLT3_Cached_ExprOpsC CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_IotaEq CLT3_Kernel_Inductives_IotaRead CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.iotaPartsAtC  ConLeche/Cached/IotaReadC.lean:23-32 *)
Definition CL_Cached_iotaPartsAtC_def:
  CL_Cached_iotaPartsAtC (cvj:CL_ConstantVal) cnP mI rP (rl:CL_RecRule) =
    let lvls = CL_RecRule_ctorLevels rl cvj.levelParams in
    let params = CL_RecRule_iotaParams rl rP cnP in
    case CL_Expr_stripPis cnP (CL_Expr_instLevelParams cvj.levelParams lvls cvj.type) of
      NONE => NONE
    | SOME xx =>
          (let (_, ctorBody) = xx in
           case CL_Expr_stripPis rl.nfields (CL_Expr_instantiateLiftC ctorBody (REVERSE params) 0) of
             NONE => NONE
           | SOME xx1 =>
                 (let (fieldDoms, concl) = xx1 in
                  let indices = DROP cnP (CL_Expr_getAppArgs concl) in
                  case if LENGTH params = cnP /\ rP <= mI /\ LENGTH indices = mI - rP then SOME () else NONE of
                    NONE => NONE
                  | SOME _ =>
                        SOME
                          (<| fieldDoms := fieldDoms ; idx := indices ; us := lvls ; params := params |> : CL_IotaParts)))
End

(* Lean: ConLeche.Cached.iotaPartsOfC  ConLeche/Cached/IotaReadC.lean:34-47 *)
Definition CL_Cached_iotaPartsOfC_def:
  CL_Cached_iotaPartsOfC (cv:CL_ConstantVal) mI rP i (rl:CL_RecRule) =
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
                                         (<| fieldDoms := MAPi (\j d. CL_Expr_liftLooseBVarsC (rP - q) d j) fd ; idx := MAP (\a. CL_Expr_liftLooseBVarsC (rP - q) (CL_Cached_Expr_dropVarsC (FST (CL_Expr_piTele inner)) a) nF) (TAKE nIdx (CL_Expr_getAppArgs (SND (CL_Expr_piTele inner)))) ; us := us ; params := MAP (CL_Cached_Expr_dropVarsC nIdx) (TAKE (LENGTH args - nIdx) args) |> : CL_IotaParts))
                                | _ => NONE)))
           | _ => NONE)
End

(* Lean: ConLeche.Cached.paramsAnnEqC  ConLeche/Cached/IotaReadC.lean:49-56 *)
Definition CL_Cached_paramsAnnEqC_def:
  CL_Cached_paramsAnnEqC findQ (cvj:CL_ConstantVal) cnP (cv:CL_ConstantVal) (rl:CL_RecRule) <=>
    case (CL_Expr_stripPis cnP cv.type, CL_Expr_stripPis cnP (CL_Expr_instLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)) of
      (SOME (rd, _), SOME (pd, _)) => CL_listRel (CL_annEq findQ) rd pd
    | (_, _) => F
End

(* Lean: ConLeche.Cached.iotaPartsRelC  ConLeche/Cached/IotaReadC.lean:58-64 *)
Definition CL_Cached_iotaPartsRelC_def:
  CL_Cached_iotaPartsRelC findQ (cvj:CL_ConstantVal) cnP (cv:CL_ConstantVal) (rl:CL_RecRule)
    (p':CL_IotaParts)
    (p:CL_IotaParts) <=>
    ((p'.idx = p.idx /\ p'.us = p.us) /\ p'.params = p.params) /\
    (CL_listRel CL_Expr_lvlEq p'.fieldDoms p.fieldDoms \/
     (rl.fire = CL_RecRuleFire_plain /\ CL_Cached_paramsAnnEqC findQ cvj cnP cv rl) /\
     CL_listRel (CL_annEq findQ) p'.fieldDoms p.fieldDoms)
End

(* Lean: ConLeche.Cached.ruleReadsBC  ConLeche/Cached/IotaReadC.lean:66-74 *)
Definition CL_Cached_ruleReadsBC_def:
  CL_Cached_ruleReadsBC findQ (cv:CL_ConstantVal) mI rP i (rl:CL_RecRule) <=>
    case (CL_Cached_iotaPartsOfC cv mI rP i rl, findQ rl.ctor) of
      (SOME (p':CL_IotaParts), SOME (CL_ConstantInfo_ctorInfo cvj cnP _ _)) =>
          (case CL_Cached_iotaPartsAtC cvj cnP mI rP rl of
             SOME (p:CL_IotaParts) => CL_Cached_iotaPartsRelC findQ cvj cnP cv rl p' p
           | NONE => F)
    | (_, _) => F
End

(* Lean: ConLeche.Cached.recReadsOkC  ConLeche/Cached/IotaReadC.lean:76-84 *)
Definition CL_Cached_recReadsOkC_def:
  CL_Cached_recReadsOkC findQ (CL_ConstantInfo_recInfo cv mI rP _ rules) =
    CL_List_forM_exc (CL_List_zipIdx rules 0)
      (\(x:CL_RecRule # num).
         let ((rl:CL_RecRule), i) = x in
         if CL_Cached_ruleReadsBC findQ cv mI rP i rl then
           CL_Except_ok ()
         else
           CL_Except_error
             (CL_CheckError_invalid
                (I (CL_Str "the recursor ") ++ CL_Name_render cv.name ++ I (CL_Str "'s minor premise for ") ++
                   CL_Name_render rl.ctor ++
                   I
                     (CL_Str
                        " does not state the constructor's fields, indices and parameters as the constructor's type does")))) /\
  CL_Cached_recReadsOkC findQ _ = CL_Except_ok ()
End

(* Lean: ConLeche.Cached.blockReadsOkC  ConLeche/Cached/IotaReadC.lean:86-89 *)
Definition CL_Cached_blockReadsOkC_def:
  CL_Cached_blockReadsOkC findQ (p:CL_BlockShape) =
    CL_List_forM_exc (CL_Cached_blockRecsC p p.recs) (CL_Cached_recReadsOkC findQ)
End
