Theory CL3_Kernel_Inductives_IotaRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Error CLT3_Kernel_ExprOps
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_IotaEq CLT3_Kernel_Inductives_IotaRead
  CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT3_Kernel_Env CL3_Kernel_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.iotaPartsAt  Kernel_Inductives_IotaRead.lean:70 *)
Definition CL_iotaPartsAt_def:
  (CL_iotaPartsAt : CL_ConstantVal -> num -> num -> num -> CL_RecRule -> CL_IotaParts option)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (mI:num)
    (rP:num)
    (rl:CL_RecRule) =
    let lvls = CL_RecRule_ctorLevels rl cvj.levelParams in
    let params = CL_RecRule_iotaParams rl rP cnP in
    case CL_Expr_stripPis cnP (CL_Expr_instantiateLevelParams cvj.levelParams lvls cvj.type) of
      NONE => NONE
    | SOME xx =>
          (let (_, (ctorBody:CL_Expr)) = xx in
           case CL_Expr_stripPis rl.nfields (CL_Expr_instantiateLift ctorBody (REVERSE params) 0) of
             NONE => NONE
           | SOME xx1 =>
                 (let ((fieldDoms:CL_Expr list), (concl:CL_Expr)) = xx1 in
                  let indices = DROP cnP (CL_Expr_getAppArgs concl) in
                  case if LENGTH params = cnP /\ rP <= mI /\ LENGTH indices = mI - rP then SOME () else NONE of
                    NONE => NONE
                  | SOME _ =>
                        SOME
                          (<| fieldDoms := fieldDoms ; idx := indices ; us := lvls ; params := params |> : CL_IotaParts)))
End

(* Lean: ConLeche.iotaEqAt  Kernel_Inductives_IotaRead.lean:84 *)
Definition CL_iotaEqAt_def:
  (CL_iotaEqAt : CL_ConstantVal -> num -> CL_ConstantVal -> num -> num -> CL_RecRule -> CL_Expr option)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (rl:CL_RecRule) =
    case CL_iotaFrame cv mI rP of
      NONE => NONE
    | SOME xx =>
          (let ((pre:CL_Expr list), (_, ((body:CL_Expr), (u:CL_Level)))) = xx in
           case CL_iotaPartsAt cvj cnP mI rP rl of
             NONE => NONE
           | SOME pt => SOME (CL_iotaEqMk cv rP (mI - rP) pre body u rl pt))
End

(* Lean: ConLeche.paramsAnnEq  Kernel_Inductives_IotaRead.lean:166 *)
Definition CL_paramsAnnEq_def:
  (CL_paramsAnnEq : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantVal -> num -> CL_ConstantVal -> CL_RecRule -> bool)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (cv:CL_ConstantVal)
    (rl:CL_RecRule) <=>
    case (CL_Expr_stripPis cnP cv.type, CL_Expr_stripPis cnP (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)) of
      (SOME ((rd:CL_Expr list), _), SOME ((pd:CL_Expr list), _)) => CL_listRel (CL_annEq findQ) rd pd
    | (_, _) => F
End

(* Lean: ConLeche.iotaPartsRel  Kernel_Inductives_IotaRead.lean:177 *)
Definition CL_iotaPartsRel_def:
  (CL_iotaPartsRel : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantVal -> num -> CL_ConstantVal -> CL_RecRule -> CL_IotaParts -> CL_IotaParts -> bool)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (cv:CL_ConstantVal)
    (rl:CL_RecRule)
    (p':CL_IotaParts)
    (p:CL_IotaParts) <=>
    ((p'.idx = p.idx /\ p'.us = p.us) /\ p'.params = p.params) /\
    (CL_listRel CL_Expr_lvlEq p'.fieldDoms p.fieldDoms \/
     (rl.fire = CL_RecRuleFire_plain /\ CL_paramsAnnEq findQ cvj cnP cv rl) /\
     CL_listRel (CL_annEq findQ) p'.fieldDoms p.fieldDoms)
End

(* Lean: ConLeche.ruleReadsB  Kernel_Inductives_IotaRead.lean:187 *)
Definition CL_ruleReadsB_def:
  (CL_ruleReadsB : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantVal -> num -> num -> num -> CL_RecRule -> bool)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (i:num)
    (rl:CL_RecRule) <=>
    case (CL_iotaPartsOf cv mI rP i rl, findQ rl.ctor) of
      (SOME (p':CL_IotaParts), SOME (CL_ConstantInfo_ctorInfo cvj cnP _ _)) =>
          (case CL_iotaPartsAt cvj cnP mI rP rl of
             SOME (p:CL_IotaParts) => CL_iotaPartsRel findQ cvj cnP cv rl p' p
           | NONE => F)
    | (_, _) => F
End

(* Lean: ConLeche.recReadsOk  Kernel_Inductives_IotaRead.lean:198 *)
Definition CL_recReadsOk_def:
  (CL_recReadsOk : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantInfo -> (CL_CheckError, unit) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (CL_ConstantInfo_recInfo cv mI rP _ rules) =
    CL_List_forM_exc (CL_List_zipIdx rules 0)
      (\(x:CL_RecRule # num).
         let ((rl:CL_RecRule), (i:num)) = x in
         if CL_ruleReadsB findQ cv mI rP i rl then
           CL_Except_ok ()
         else
           CL_Except_error
             (CL_CheckError_invalid
                (I (CL_Str "the recursor ") ++ CL_Name_render cv.name ++ I (CL_Str "'s minor premise for ") ++
                   CL_Name_render rl.ctor ++
                   I
                     (CL_Str
                        " does not state the constructor's fields, indices and parameters as the constructor's type does")))) /\
  (CL_recReadsOk : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantInfo -> (CL_CheckError, unit) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    _ =
    CL_Except_ok ()
End

(* Lean: ConLeche.blockReadsOk  Kernel_Inductives_IotaRead.lean:209 *)
Definition CL_blockReadsOk_def:
  (CL_blockReadsOk : (CL_Name -> CL_ConstantInfo option) -> CL_BlockShape -> (CL_CheckError, unit) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (p:CL_BlockShape) =
    CL_List_forM_exc (CL_blockRecs p p.recs) (CL_recReadsOk findQ)
End
