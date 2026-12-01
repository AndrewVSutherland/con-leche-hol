Theory CL3_Kernel_Inductives_RecCheck_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_FieldTele
  CLT_Kernel_Basis_Names CLT3_Kernel_Core CLT3_Kernel_Inductives_SumInstall CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.targetAbs  Kernel_Inductives_RecCheck.lean:66 *)
Definition CL_targetAbs_def:
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_bvar i) =
    CL_Expr_bvar i /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_fvar i ty) =
    CL_Expr_fvar i ty /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_sort u) =
    CL_Expr_sort u /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_lit l) =
    CL_Expr_lit l /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_const n us) =
    (if us = lvls then
       case CL_List_findIdxQ (\(x:CL_Name). x = n) names of
         SOME (t:num) => CL_List_getD holes t (CL_Expr_const n us)
       | NONE => CL_Expr_const n us
     else
       CL_Expr_const n us) /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_app a b) =
    CL_Expr_app (CL_targetAbs names lvls holes a) (CL_targetAbs names lvls holes b) /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_targetAbs names lvls holes ty) (CL_targetAbs names lvls holes body) /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_targetAbs names lvls holes ty) (CL_targetAbs names lvls holes body) /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_letE ty v body) =
    CL_Expr_letE (CL_targetAbs names lvls holes ty) (CL_targetAbs names lvls holes v)
      (CL_targetAbs names lvls holes body) /\
  (CL_targetAbs : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr -> CL_Expr) (names:CL_Name list)
    (lvls:CL_Level list)
    (holes:CL_Expr list)
    (CL_Expr_proj s i sub) =
    CL_Expr_proj s i (CL_targetAbs names lvls holes sub)
End

(* Lean: ConLeche.consBlockRecsBareF  Kernel_Inductives_RecCheck.lean:117 *)
Definition CL_consBlockRecsBareF_def:
  (CL_consBlockRecsBareF : CL_BlockShape -> num -> (CL_ConstantVal # num) list -> CL_FEnv -> CL_FEnv)
    (p:CL_BlockShape)
    _
    []
    (fe:CL_FEnv) =
    fe /\
  (CL_consBlockRecsBareF : CL_BlockShape -> num -> (CL_ConstantVal # num) list -> CL_FEnv -> CL_FEnv)
    (p:CL_BlockShape)
    (m:num)
    (((cvRa:CL_ConstantVal), _) :: (rest:(CL_ConstantVal # num) list))
    (fe:CL_FEnv) =
    CL_consBlockRecsBareF p (m + 1) rest
      (CL_FEnv_push fe
         (CL_ConstantInfo_recInfo cvRa (CL_BlockShape_majorIdxAt p m) (CL_BlockShape_rulePrefixAt p m) F []))
End

(* Lean: ConLeche.classFeR  Kernel_Inductives_RecCheck.lean:125 *)
Definition CL_classFeR_def:
  (CL_classFeR : CL_BlockShape -> CL_TargetMajor list -> CL_ConstantVal list -> num list -> CL_FEnv -> CL_FEnv)
    (p:CL_BlockShape)
    (Ms:CL_TargetMajor list)
    (cvGs:CL_ConstantVal list)
    (recCls:num list)
    (fe:CL_FEnv) =
    CL_consBlockRecsBareF p 0
      (MAP
         (\(x:CL_ConstantVal # num).
            let ((cv:CL_ConstantVal), (c:num)) = x in
            (cv, (CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx))
         (ZIP (cvGs, recCls)))
      fe
End

(* Lean: ConLeche.Expr.eraseFVarTys  Kernel_Inductives_RecCheck.lean:131 *)
Definition CL_Expr_eraseFVarTys_def:
  (CL_Expr_eraseFVarTys : CL_Expr -> CL_Expr) (e:CL_Expr) =
    CL_Expr_replaceFVars (\(i:num). SOME (CL_Expr_fvar i (CL_Expr_sort CL_Level_zero))) e
End

(* Lean: ConLeche.targetCanonParams  Kernel_Inductives_RecCheck.lean:159 *)
Definition CL_targetCanonParams_def:
  (CL_targetCanonParams : CL_Expr list -> CL_Expr -> CL_Expr) (pfvs:CL_Expr list) (e:CL_Expr) =
    CL_Expr_replaceFVars (\(i:num). oEL i pfvs) e
End

(* Lean: ConLeche.targetParamsDefEq  Kernel_Inductives_RecCheck.lean:164 *)
Definition CL_targetParamsDefEq_CheckM_def:
  (CL_targetParamsDefEq_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    []
    [] =
    CL_Except_ok T /\
  (CL_targetParamsDefEq_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    (if ((CL_Expr_bvarB a = 0 /\ CL_Expr_bvarB b = 0) /\ CL_Expr_fvarB a <= LENGTH pfvs) /\
        CL_Expr_fvarB b <= LENGTH pfvs then
       let a' = absM (CL_targetCanonParams pfvs a) in
       let b' = absM (CL_targetCanonParams pfvs b) in
       if a' = b' then
         CL_targetParamsDefEq_CheckM ops env d absM pfvs ass bs
       else
         CL_Except_bind (ops.inferType env d a') (\(xx:CL_Expr).
         CL_Except_bind (ops.inferType env d b') (\(xx1:CL_Expr).
         CL_Except_bind (ops.isDefEq env d a' b') (\(r:bool).
         if r then CL_targetParamsDefEq_CheckM ops env d absM pfvs ass bs else CL_Except_ok F)))
     else
       CL_Except_ok F) /\
  (CL_targetParamsDefEq_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    _
    _ =
    CL_Except_ok F
End

Definition CL_targetParamsDefEq_CheckCM_def:
  (CL_targetParamsDefEq_CheckCM : CL_CheckerOps -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    []
    [] =
    CL_StateT_pure T /\
  (CL_targetParamsDefEq_CheckCM : CL_CheckerOps -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    (if ((CL_Expr_bvarB a = 0 /\ CL_Expr_bvarB b = 0) /\ CL_Expr_fvarB a <= LENGTH pfvs) /\
        CL_Expr_fvarB b <= LENGTH pfvs then
       let a' = absM (CL_targetCanonParams pfvs a) in
       let b' = absM (CL_targetCanonParams pfvs b) in
       if a' = b' then
         CL_targetParamsDefEq_CheckCM ops env d absM pfvs ass bs
       else
         CL_StateT_bind (ops.inferType env d a') (\(xx:CL_Expr).
         CL_StateT_bind (ops.inferType env d b') (\(xx1:CL_Expr).
         CL_StateT_bind (ops.isDefEq env d a' b') (\(r:bool).
         if r then CL_targetParamsDefEq_CheckCM ops env d absM pfvs ass bs else CL_StateT_pure F)))
     else
       CL_StateT_pure F) /\
  (CL_targetParamsDefEq_CheckCM : CL_CheckerOps -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    _
    _ =
    CL_StateT_pure F
End

Definition CL_targetParamsDefEq_FueledM_def:
  (CL_targetParamsDefEq_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    []
    [] =
    CL_FueledM_pure T /\
  (CL_targetParamsDefEq_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    (if ((CL_Expr_bvarB a = 0 /\ CL_Expr_bvarB b = 0) /\ CL_Expr_fvarB a <= LENGTH pfvs) /\
        CL_Expr_fvarB b <= LENGTH pfvs then
       let a' = absM (CL_targetCanonParams pfvs a) in
       let b' = absM (CL_targetCanonParams pfvs b) in
       if a' = b' then
         CL_targetParamsDefEq_FueledM ops env d absM pfvs ass bs
       else
         CL_FueledM_bind (ops.inferType env d a')
           (\(xx:CL_Expr).
              CL_FueledM_bind (ops.inferType env d b')
                (\(xx1:CL_Expr).
                   CL_FueledM_bind (ops.isDefEq env d a' b')
                     (\(r:bool).
                        if r then
                          CL_targetParamsDefEq_FueledM ops env d absM pfvs ass bs
                        else
                          CL_FueledM_pure F)))
     else
       CL_FueledM_pure F) /\
  (CL_targetParamsDefEq_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> (CL_Expr -> CL_Expr) -> CL_Expr list -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    (absM:CL_Expr -> CL_Expr)
    (pfvs:CL_Expr list)
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.targetClassMatch  Kernel_Inductives_RecCheck.lean:185 *)
Definition CL_targetClassMatch_CheckM_def:
  (CL_targetClassMatch_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (lvls:CL_Level list)
    (eds:CL_Expr list) =
    if CL_Level_isEquivList us lvls = SOME T then
      CL_targetParamsDefEq_CheckM ops env (LENGTH pfvs + LENGTH formerTys)
        (CL_targetAbs (CL_BlockShape_memberNames p) (MAP CL_Level_param (CL_BlockShape_lps p))
           (CL_targetHoles formerTys (LENGTH pfvs)))
        pfvs
        ds
        eds
    else
      CL_Except_ok F
End

Definition CL_targetClassMatch_CheckCM_def:
  (CL_targetClassMatch_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (lvls:CL_Level list)
    (eds:CL_Expr list) =
    if CL_Level_isEquivList us lvls = SOME T then
      CL_targetParamsDefEq_CheckCM ops env (LENGTH pfvs + LENGTH formerTys)
        (CL_targetAbs (CL_BlockShape_memberNames p) (MAP CL_Level_param (CL_BlockShape_lps p))
           (CL_targetHoles formerTys (LENGTH pfvs)))
        pfvs
        ds
        eds
    else
      CL_StateT_pure F
End

Definition CL_targetClassMatch_FueledM_def:
  (CL_targetClassMatch_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (lvls:CL_Level list)
    (eds:CL_Expr list) =
    if CL_Level_isEquivList us lvls = SOME T then
      CL_targetParamsDefEq_FueledM ops env (LENGTH pfvs + LENGTH formerTys)
        (CL_targetAbs (CL_BlockShape_memberNames p) (MAP CL_Level_param (CL_BlockShape_lps p))
           (CL_targetHoles formerTys (LENGTH pfvs)))
        pfvs
        ds
        eds
    else
      CL_FueledM_pure F
End

(* Lean: ConLeche.targetMajorNfs  Kernel_Inductives_RecCheck.lean:196 *)
Definition CL_targetMajorNfs_CheckM_def:
  (CL_targetMajorNfs_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestCtorNf list -> (CL_CheckError, CL_NestCtorNf list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (ctors:(CL_ConstantVal # num) list)
    [] =
    CL_Except_ok [] /\
  (CL_targetMajorNfs_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestCtorNf list -> (CL_CheckError, CL_NestCtorNf list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (ctors:(CL_ConstantVal # num) list)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    CL_Except_bind (CL_targetMajorNfs_CheckM ops env p formerTys pfvs us ds ctors es) (\(rest:CL_NestCtorNf list).
    if EXISTS (\(x:CL_ConstantVal # num). (FST x).name = e.ctor) ctors then
      CL_Except_bind (CL_targetClassMatch_CheckM ops env p formerTys pfvs us ds e.lvls e.ds) (\(r:bool).
      if r then CL_Except_ok (e :: rest) else CL_Except_ok rest)
    else
      CL_Except_ok rest)
End

Definition CL_targetMajorNfs_CheckCM_def:
  (CL_targetMajorNfs_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestCtorNf list -> CL_Cached_CState -> (CL_CheckError, CL_NestCtorNf list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (ctors:(CL_ConstantVal # num) list)
    [] =
    CL_StateT_pure [] /\
  (CL_targetMajorNfs_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestCtorNf list -> CL_Cached_CState -> (CL_CheckError, CL_NestCtorNf list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (ctors:(CL_ConstantVal # num) list)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    CL_StateT_bind (CL_targetMajorNfs_CheckCM ops env p formerTys pfvs us ds ctors es) (\(rest:CL_NestCtorNf list).
    if EXISTS (\(x:CL_ConstantVal # num). (FST x).name = e.ctor) ctors then
      CL_StateT_bind (CL_targetClassMatch_CheckCM ops env p formerTys pfvs us ds e.lvls e.ds) (\(r:bool).
      if r then CL_StateT_pure (e :: rest) else CL_StateT_pure rest)
    else
      CL_StateT_pure rest)
End

Definition CL_targetMajorNfs_FueledM_def:
  (CL_targetMajorNfs_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestCtorNf list -> num -> (CL_CheckError, CL_NestCtorNf list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (ctors:(CL_ConstantVal # num) list)
    [] =
    CL_FueledM_pure [] /\
  (CL_targetMajorNfs_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Level list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestCtorNf list -> num -> (CL_CheckError, CL_NestCtorNf list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (pfvs:CL_Expr list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (ctors:(CL_ConstantVal # num) list)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    CL_FueledM_bind (CL_targetMajorNfs_FueledM ops env p formerTys pfvs us ds ctors es)
      (\(rest:CL_NestCtorNf list).
         if EXISTS (\(x:CL_ConstantVal # num). (FST x).name = e.ctor) ctors then
           CL_FueledM_bind (CL_targetClassMatch_FueledM ops env p formerTys pfvs us ds e.lvls e.ds)
             (\(r:bool). if r then CL_FueledM_pure (e :: rest) else CL_FueledM_pure rest)
         else
           CL_FueledM_pure rest)
End

(* Lean: ConLeche.targetOutsideInst  Kernel_Inductives_RecCheck.lean:216 *)
Definition CL_targetOutsideInst_CheckM_def:
  (CL_targetOutsideInst_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Level list -> CL_Expr list -> (CL_CheckError, num # CL_Level) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (II:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list) =
    case CL_FEnv_findQ fe II of
      SOME (CL_ConstantInfo_indInfo cvI capsI) =>
          CL_Except_bind (CL_familyTelescope_CheckM ops fe.env cvI capsI) (\(tyI:CL_Expr).
          case CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI) of
            SOME (ty:CL_Expr) =>
                (let ((ibs:CL_Expr list), (s:CL_Expr)) = CL_Expr_piBinders ty in
                 case s of
                   CL_Expr_sort s1 => CL_Except_ok (LENGTH ibs, s1)
                 | _ =>
                       CL_Except_error
                         (CL_CheckError_invalid
                            (CL_Str
                               "target rec: the major's type former is not a telescope ending in a sort (official: type expected)")))
          | _ =>
                CL_Except_error
                  (CL_CheckError_invalid
                     (CL_Str
                        "target rec: the major's type former does not bind its parameters (official: ill-formed inductive type)")))
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid (CL_Str "target rec: the recursor's major is not a stored inductive"))
End

Definition CL_targetOutsideInst_CheckCM_def:
  (CL_targetOutsideInst_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Level list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, (num # CL_Level) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (II:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list) =
    case CL_FEnv_findQ fe II of
      SOME (CL_ConstantInfo_indInfo cvI capsI) =>
          CL_StateT_bind (CL_familyTelescope_CheckCM ops fe.env cvI capsI) (\(tyI:CL_Expr).
          case CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI) of
            SOME (ty:CL_Expr) =>
                (let ((ibs:CL_Expr list), (s:CL_Expr)) = CL_Expr_piBinders ty in
                 case s of
                   CL_Expr_sort s1 => CL_StateT_pure (LENGTH ibs, s1)
                 | _ =>
                       CL_StateT_throw
                         (CL_CheckError_invalid
                            (CL_Str
                               "target rec: the major's type former is not a telescope ending in a sort (official: type expected)")))
          | _ =>
                CL_StateT_throw
                  (CL_CheckError_invalid
                     (CL_Str
                        "target rec: the major's type former does not bind its parameters (official: ill-formed inductive type)")))
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid (CL_Str "target rec: the recursor's major is not a stored inductive"))
End

Definition CL_targetOutsideInst_FueledM_def:
  (CL_targetOutsideInst_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Level list -> CL_Expr list -> num -> (CL_CheckError, num # CL_Level) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (II:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list) =
    case CL_FEnv_findQ fe II of
      SOME (CL_ConstantInfo_indInfo cvI capsI) =>
          CL_FueledM_bind (CL_familyTelescope_FueledM ops fe.env cvI capsI)
            (\(tyI:CL_Expr).
               case CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI) of
                 SOME (ty:CL_Expr) =>
                     (let ((ibs:CL_Expr list), (s:CL_Expr)) = CL_Expr_piBinders ty in
                      case s of
                        CL_Expr_sort s1 => CL_FueledM_pure (LENGTH ibs, s1)
                      | _ =>
                            CL_FueledM_throw
                              (CL_CheckError_invalid
                                 (CL_Str
                                    "target rec: the major's type former is not a telescope ending in a sort (official: type expected)")))
               | _ =>
                     CL_FueledM_throw
                       (CL_CheckError_invalid
                          (CL_Str
                             "target rec: the major's type former does not bind its parameters (official: ill-formed inductive type)")))
    | _ =>
          CL_FueledM_throw
            (CL_CheckError_invalid (CL_Str "target rec: the recursor's major is not a stored inductive"))
End

(* Lean: ConLeche.targetMajorOf  Kernel_Inductives_RecCheck.lean:235 *)
Definition CL_targetMajorOf_CheckM_def:
  (CL_targetMajorOf_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Expr -> (CL_CheckError, CL_TargetMajor) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    (fvs:CL_Expr list)
    (mty:CL_Expr) =
    let args = CL_Expr_getAppArgs mty in
    case CL_Expr_getAppFn mty of
      CL_Expr_const II us =>
          (case CL_List_findIdxQ (\(x:CL_Name). x = II) (CL_BlockShape_memberNames p) of
             SOME (t:num) =>
                 CL_Except_bind (CL_unwrapOr_CheckM (oEL t p.members)
                      (CL_CheckError_internal (CL_Str "target rec: member"))) (\(ms:CL_MemberShape).
                 let xdo_jp = (\(xr:unit).
                          CL_Except_ok
                            (<| ind := II ; lvls := us ; ds := TAKE p.nP fvs ; nPc := p.nP ; nIdx := ms.nIdx ; ctors := ms.ctors ; member := SOME t ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                 if us = MAP CL_Level_param (CL_BlockShape_lps p) /\ TAKE p.nP args = TAKE p.nP fvs then
                   xdo_jp ()
                 else
                   CL_Except_bind (CL_Except_error
                        (CL_CheckError_invalid
                           (CL_Str
                              "target rec: the recursor's major premise is not the member at its parameters and its index binders"))) (\(xr:unit).
                   xdo_jp xr))
           | NONE =>
                 (let xdo_jp = (\(xr:unit).
                           case CL_targetCtorsOf fe II of
                             SOME ((nPc:num), (ctors:(CL_ConstantVal # num) list)) =>
                                 (let ds = TAKE nPc args in
                                  let xdo_jp = (\(xr1:unit).
                                           let xdo_jp = (\(xr2:unit).
                                                    CL_Except_bind (CL_targetOutsideInst_CheckM ops fe II us ds) (\(xx:num # CL_Level).
                                                    let ((nIdx:num), (sI:CL_Level)) = xx in
                                                    CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison")
                                                         (CL_Level_isEquiv sI p.resSort)) (\(r:bool).
                                                    let xdo_jp = (\(xr3:unit).
                                                             CL_Except_ok
                                                               (<| ind := II ; lvls := us ; ds := ds ; nPc := nPc ; nIdx := nIdx ; ctors := ctors ; member := NONE ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                                                    if r then
                                                      xdo_jp ()
                                                    else
                                                      CL_Except_bind (CL_Except_error
                                                           (CL_CheckError_invalid
                                                              (CL_Str
                                                                 "target rec: the recursor's major lives in another universe than the block (Q1)"))) (\(xr3:unit).
                                                      xdo_jp xr3)))) in
                                           if EXISTS
                                                (\(x:CL_Expr).
                                                   CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 x)
                                                ds then
                                             xdo_jp ()
                                           else
                                             CL_Except_bind (CL_Except_error
                                                  (CL_CheckError_invalid
                                                     [CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 39;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 106;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 112;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 98;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 107;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 40;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 44;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 41])) (\(xr2:unit).
                                             xdo_jp xr2)) in
                                  if LENGTH ds = nPc /\
                                     EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) ds then
                                    xdo_jp ()
                                  else
                                    CL_Except_bind (CL_Except_error
                                         (CL_CheckError_invalid
                                            (CL_Str
                                               "target rec: the major's parameters mention more than the recursor's parameters"))) (\(xr1:unit).
                                    xdo_jp xr1))
                           | _ =>
                                 CL_Except_error
                                   (CL_CheckError_invalid
                                      (CL_Str "target rec: the recursor's major is not a stored inductive"))) in
                  if II = CL_quotName then
                    CL_Except_bind (CL_Except_error
                         (CL_CheckError_invalid
                            (CL_Str "target rec: the recursor's major is Quot, which is no inductive"))) (\(xr:unit).
                    xdo_jp xr)
                  else
                    xdo_jp ()))
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid
               (CL_Str "target rec: the recursor's major premise is not an inductive's application"))
End

Definition CL_targetMajorOf_CheckCM_def:
  (CL_targetMajorOf_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_TargetMajor # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    (fvs:CL_Expr list)
    (mty:CL_Expr) =
    let args = CL_Expr_getAppArgs mty in
    case CL_Expr_getAppFn mty of
      CL_Expr_const II us =>
          (case CL_List_findIdxQ (\(x:CL_Name). x = II) (CL_BlockShape_memberNames p) of
             SOME (t:num) =>
                 CL_StateT_bind (CL_unwrapOr (oEL t p.members) (CL_CheckError_internal (CL_Str "target rec: member"))) (\(ms:CL_MemberShape).
                 let xdo_jp = (\(xr:unit).
                          CL_StateT_pure
                            (<| ind := II ; lvls := us ; ds := TAKE p.nP fvs ; nPc := p.nP ; nIdx := ms.nIdx ; ctors := ms.ctors ; member := SOME t ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                 if us = MAP CL_Level_param (CL_BlockShape_lps p) /\ TAKE p.nP args = TAKE p.nP fvs then
                   xdo_jp ()
                 else
                   CL_StateT_bind (CL_StateT_throw
                        (CL_CheckError_invalid
                           (CL_Str
                              "target rec: the recursor's major premise is not the member at its parameters and its index binders"))) (\(xr:unit).
                   xdo_jp xr))
           | NONE =>
                 (let xdo_jp = (\(xr:unit).
                           case CL_targetCtorsOf fe II of
                             SOME ((nPc:num), (ctors:(CL_ConstantVal # num) list)) =>
                                 (let ds = TAKE nPc args in
                                  let xdo_jp = (\(xr1:unit).
                                           let xdo_jp = (\(xr2:unit).
                                                    CL_StateT_bind (CL_targetOutsideInst_CheckCM ops fe II us ds) (\(xx:num # CL_Level).
                                                    let ((nIdx:num), (sI:CL_Level)) = xx in
                                                    CL_StateT_bind (CL_liftFueled (CL_Str "level comparison")
                                                         (CL_Level_isEquiv sI p.resSort)) (\(r:bool).
                                                    let xdo_jp = (\(xr3:unit).
                                                             CL_StateT_pure
                                                               (<| ind := II ; lvls := us ; ds := ds ; nPc := nPc ; nIdx := nIdx ; ctors := ctors ; member := NONE ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                                                    if r then
                                                      xdo_jp ()
                                                    else
                                                      CL_StateT_bind (CL_StateT_throw
                                                           (CL_CheckError_invalid
                                                              (CL_Str
                                                                 "target rec: the recursor's major lives in another universe than the block (Q1)"))) (\(xr3:unit).
                                                      xdo_jp xr3)))) in
                                           if EXISTS
                                                (\(x:CL_Expr).
                                                   CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 x)
                                                ds then
                                             xdo_jp ()
                                           else
                                             CL_StateT_bind (CL_StateT_throw
                                                  (CL_CheckError_invalid
                                                     [CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 39;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 106;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 112;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 98;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 107;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 40;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 44;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 41])) (\(xr2:unit).
                                             xdo_jp xr2)) in
                                  if LENGTH ds = nPc /\
                                     EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) ds then
                                    xdo_jp ()
                                  else
                                    CL_StateT_bind (CL_StateT_throw
                                         (CL_CheckError_invalid
                                            (CL_Str
                                               "target rec: the major's parameters mention more than the recursor's parameters"))) (\(xr1:unit).
                                    xdo_jp xr1))
                           | _ =>
                                 CL_StateT_throw
                                   (CL_CheckError_invalid
                                      (CL_Str "target rec: the recursor's major is not a stored inductive"))) in
                  if II = CL_quotName then
                    CL_StateT_bind (CL_StateT_throw
                         (CL_CheckError_invalid
                            (CL_Str "target rec: the recursor's major is Quot, which is no inductive"))) (\(xr:unit).
                    xdo_jp xr)
                  else
                    xdo_jp ()))
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "target rec: the recursor's major premise is not an inductive's application"))
End

Definition CL_targetMajorOf_FueledM_def:
  (CL_targetMajorOf_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_Expr list -> CL_Expr -> num -> (CL_CheckError, CL_TargetMajor) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    (fvs:CL_Expr list)
    (mty:CL_Expr) =
    let args = CL_Expr_getAppArgs mty in
    case CL_Expr_getAppFn mty of
      CL_Expr_const II us =>
          (case CL_List_findIdxQ (\(x:CL_Name). x = II) (CL_BlockShape_memberNames p) of
             SOME (t:num) =>
                 CL_FueledM_bind
                   (CL_unwrapOr_FueledM (oEL t p.members)
                      (CL_CheckError_internal (CL_Str "target rec: member")))
                   (\(ms:CL_MemberShape).
                      let xdo_jp = (\(xr:unit).
                               CL_FueledM_pure
                                 (<| ind := II ; lvls := us ; ds := TAKE p.nP fvs ; nPc := p.nP ; nIdx := ms.nIdx ; ctors := ms.ctors ; member := SOME t ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                      if us = MAP CL_Level_param (CL_BlockShape_lps p) /\ TAKE p.nP args = TAKE p.nP fvs then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "target rec: the recursor's major premise is not the member at its parameters and its index binders")))
                          (\(xr:unit). xdo_jp xr))
           | NONE =>
                 (let xdo_jp = (\(xr:unit).
                           case CL_targetCtorsOf fe II of
                             SOME ((nPc:num), (ctors:(CL_ConstantVal # num) list)) =>
                                 (let ds = TAKE nPc args in
                                  let xdo_jp = (\(xr1:unit).
                                           let xdo_jp = (\(xr2:unit).
                                                    CL_FueledM_bind
                                                      (CL_targetOutsideInst_FueledM ops fe II us ds)
                                                      (\(xx:num # CL_Level).
                                                         let ((nIdx:num), (sI:CL_Level)) = xx in
                                                         CL_FueledM_bind
                                                           (CL_liftFueled_FueledM (CL_Str "level comparison")
                                                              (CL_Level_isEquiv sI p.resSort))
                                                           (\(r:bool).
                                                              let xdo_jp = (\(xr3:unit).
                                                                       CL_FueledM_pure
                                                                         (<| ind := II ; lvls := us ; ds := ds ; nPc := nPc ; nIdx := nIdx ; ctors := ctors ; member := NONE ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                                                              if r then
                                                                xdo_jp ()
                                                              else
                                                                CL_FueledM_bind
                                                                  (CL_FueledM_throw
                                                                     (CL_CheckError_invalid
                                                                        (CL_Str
                                                                           "target rec: the recursor's major lives in another universe than the block (Q1)")))
                                                                  (\(xr3:unit). xdo_jp xr3)))) in
                                           if EXISTS
                                                (\(x:CL_Expr).
                                                   CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 x)
                                                ds then
                                             xdo_jp ()
                                           else
                                             CL_FueledM_bind
                                               (CL_FueledM_throw
                                                  (CL_CheckError_invalid
                                                     [CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 39;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 106;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 112;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 98;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 107;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 40;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 44;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 41]))
                                               (\(xr2:unit). xdo_jp xr2)) in
                                  if LENGTH ds = nPc /\
                                     EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) ds then
                                    xdo_jp ()
                                  else
                                    CL_FueledM_bind
                                      (CL_FueledM_throw
                                         (CL_CheckError_invalid
                                            (CL_Str
                                               "target rec: the major's parameters mention more than the recursor's parameters")))
                                      (\(xr1:unit). xdo_jp xr1))
                           | _ =>
                                 CL_FueledM_throw
                                   (CL_CheckError_invalid
                                      (CL_Str "target rec: the recursor's major is not a stored inductive"))) in
                  if II = CL_quotName then
                    CL_FueledM_bind
                      (CL_FueledM_throw
                         (CL_CheckError_invalid
                            (CL_Str "target rec: the recursor's major is Quot, which is no inductive")))
                      (\(xr:unit). xdo_jp xr)
                  else
                    xdo_jp ()))
    | _ =>
          CL_FueledM_throw
            (CL_CheckError_invalid
               (CL_Str "target rec: the recursor's major premise is not an inductive's application"))
End

(* Lean: ConLeche.targetPinTys  Kernel_Inductives_RecCheck.lean:294 *)
Definition CL_targetPinTys_CheckM_def:
  (CL_targetPinTys_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    [] =
    CL_Except_ok () /\
  (CL_targetPinTys_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    ((x:CL_Expr) :: (xs:CL_Expr list)) =
    CL_Except_bind (ops.inferType env d x) (\(xx:CL_Expr). CL_targetPinTys_CheckM ops env d xs)
End

Definition CL_targetPinTys_CheckCM_def:
  (CL_targetPinTys_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    [] =
    CL_StateT_pure () /\
  (CL_targetPinTys_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    ((x:CL_Expr) :: (xs:CL_Expr list)) =
    CL_StateT_bind (ops.inferType env d x) (\(xx:CL_Expr). CL_targetPinTys_CheckCM ops env d xs)
End

Definition CL_targetPinTys_FueledM_def:
  (CL_targetPinTys_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    [] =
    CL_FueledM_pure () /\
  (CL_targetPinTys_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    ((x:CL_Expr) :: (xs:CL_Expr list)) =
    CL_FueledM_bind (ops.inferType env d x) (\(xx:CL_Expr). CL_targetPinTys_FueledM ops env d xs)
End

(* Lean: ConLeche.targetMajorPins  Kernel_Inductives_RecCheck.lean:313 *)
Definition CL_targetMajorPins_CheckM_def:
  (CL_targetMajorPins_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> num -> CL_TargetMajor -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rP:num)
    (M:CL_TargetMajor) =
    if IS_NONE M.member then
      CL_Except_bind (CL_targetPinTys_CheckM ops fe.env rP M.ds) (\(xr:unit).
      CL_familyKeyCheck_CheckM ops fe.env (CL_FEnv_findQ fe) rP M.ind M.lvls M.ds)
    else
      CL_Except_ok ()
End

Definition CL_targetMajorPins_CheckCM_def:
  (CL_targetMajorPins_CheckCM : CL_CheckerOps -> CL_FEnv -> num -> CL_TargetMajor -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rP:num)
    (M:CL_TargetMajor) =
    if IS_NONE M.member then
      CL_StateT_bind (CL_targetPinTys_CheckCM ops fe.env rP M.ds) (\(xr:unit).
      CL_familyKeyCheck_CheckCM ops fe.env (CL_FEnv_findQ fe) rP M.ind M.lvls M.ds)
    else
      CL_StateT_pure ()
End

Definition CL_targetMajorPins_FueledM_def:
  (CL_targetMajorPins_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> num -> CL_TargetMajor -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rP:num)
    (M:CL_TargetMajor) =
    if IS_NONE M.member then
      CL_FueledM_bind (CL_targetPinTys_FueledM ops fe.env rP M.ds)
        (\(xr:unit). CL_familyKeyCheck_FueledM ops fe.env (CL_FEnv_findQ fe) rP M.ind M.lvls M.ds)
    else
      CL_FueledM_pure ()
End

(* Lean: ConLeche.targetCtorAt  Kernel_Inductives_RecCheck.lean:374 *)
Definition CL_targetCtorAt_def:
  (CL_targetCtorAt : CL_TargetMajor -> CL_ConstantVal -> CL_Expr) (M:CL_TargetMajor) (c:CL_ConstantVal) =
    case M.member of SOME _ => c.type | NONE => CL_Expr_instantiateLevelParams c.levelParams M.lvls c.type
End

(* Lean: ConLeche.targetK53  Kernel_Inductives_RecCheck.lean:382 *)
Definition CL_targetK53_CheckM_def:
  (CL_targetK53_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (majDom:CL_Expr)
    (f:CL_Expr) =
    case CL_Expr_stripPis (LENGTH tele) f of
      NONE => CL_Except_ok F
    | SOME ((teleW:CL_Expr list), (leafW:CL_Expr)) =>
          (if MAP CL_Expr_eraseFVarTys teleW <> MAP CL_Expr_eraseFVarTys tele then
             CL_Except_ok F
           else
             case (CL_Expr_getAppFn leafW, CL_Expr_getAppFn majDom) of
               (CL_Expr_const I' us', CL_Expr_const II _) =>
                   (if ((I' = II /\ LENGTH (CL_Expr_getAppArgs leafW) = LENGTH (CL_Expr_getAppArgs majDom)) /\
                        MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs leafW)) =
                          MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs majDom))) /\
                       CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0
                         (CL_Expr_mkAppN (CL_Expr_const I' us') (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))) then
                      CL_targetClassMatch_CheckM ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
                        (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))
                    else
                      CL_Except_ok F)
             | (_, _) => CL_Except_ok F)
End

Definition CL_targetK53_CheckCM_def:
  (CL_targetK53_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (majDom:CL_Expr)
    (f:CL_Expr) =
    case CL_Expr_stripPis (LENGTH tele) f of
      NONE => CL_StateT_pure F
    | SOME ((teleW:CL_Expr list), (leafW:CL_Expr)) =>
          (if MAP CL_Expr_eraseFVarTys teleW <> MAP CL_Expr_eraseFVarTys tele then
             CL_StateT_pure F
           else
             case (CL_Expr_getAppFn leafW, CL_Expr_getAppFn majDom) of
               (CL_Expr_const I' us', CL_Expr_const II _) =>
                   (if ((I' = II /\ LENGTH (CL_Expr_getAppArgs leafW) = LENGTH (CL_Expr_getAppArgs majDom)) /\
                        MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs leafW)) =
                          MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs majDom))) /\
                       CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0
                         (CL_Expr_mkAppN (CL_Expr_const I' us') (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))) then
                      CL_targetClassMatch_CheckCM ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
                        (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))
                    else
                      CL_StateT_pure F)
             | (_, _) => CL_StateT_pure F)
End

Definition CL_targetK53_FueledM_def:
  (CL_targetK53_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (majDom:CL_Expr)
    (f:CL_Expr) =
    case CL_Expr_stripPis (LENGTH tele) f of
      NONE => CL_FueledM_pure F
    | SOME ((teleW:CL_Expr list), (leafW:CL_Expr)) =>
          (if MAP CL_Expr_eraseFVarTys teleW <> MAP CL_Expr_eraseFVarTys tele then
             CL_FueledM_pure F
           else
             case (CL_Expr_getAppFn leafW, CL_Expr_getAppFn majDom) of
               (CL_Expr_const I' us', CL_Expr_const II _) =>
                   (if ((I' = II /\ LENGTH (CL_Expr_getAppArgs leafW) = LENGTH (CL_Expr_getAppArgs majDom)) /\
                        MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs leafW)) =
                          MAP CL_Expr_eraseFVarTys (DROP Mc.nPc (CL_Expr_getAppArgs majDom))) /\
                       CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0
                         (CL_Expr_mkAppN (CL_Expr_const I' us') (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))) then
                      CL_targetClassMatch_FueledM ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
                        (TAKE Mc.nPc (CL_Expr_getAppArgs leafW))
                    else
                      CL_FueledM_pure F)
             | (_, _) => CL_FueledM_pure F)
End

(* Lean: ConLeche.targetPiDomsWith  Kernel_Inductives_RecCheck.lean:410 *)
Definition CL_targetPiDomsWith_def:
  (CL_targetPiDomsWith : CL_Expr list -> CL_Expr -> CL_Expr list option) [] _ = SOME [] /\
  (CL_targetPiDomsWith : CL_Expr list -> CL_Expr -> CL_Expr list option) ((x:CL_Expr) :: (xs:CL_Expr list))
    (CL_Expr_forallE d b) =
    OPTION_MAP (\(x1:CL_Expr list). d :: x1) (CL_targetPiDomsWith xs (CL_Expr_instantiate1 b x 0)) /\
  (CL_targetPiDomsWith : CL_Expr list -> CL_Expr -> CL_Expr list option) (_ :: _) _ = NONE
End

(* Lean: ConLeche.tgtRs  Kernel_Inductives_RecCheck.lean:419 *)
Definition CL_tgtRs_def:
  (CL_tgtRs : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) =
    MAP
      (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
         (FST t, (SND (SND t), ((FST (SND t)).nIdx, (FST (SND t)).ctors))))
      out
End

(* Lean: ConLeche.Expr.abstractPrefix  Kernel_Inductives_RecCheck.lean:426 *)
Definition CL_Expr_abstractPrefix_def:
  (CL_Expr_abstractPrefix : num -> num -> CL_Expr -> CL_Expr) 0 _ (e:CL_Expr) = e /\
  (CL_Expr_abstractPrefix : num -> num -> CL_Expr -> CL_Expr) (SUC (k:num)) (c:num) (e:CL_Expr) =
    CL_Expr_abstractPrefix k (c + 1) (CL_Expr_abstract1 e k c)
End

(* Lean: ConLeche.auxRuleFire  Kernel_Inductives_RecCheck.lean:435 *)
Definition CL_auxRuleFire_def:
  (CL_auxRuleFire : CL_TargetMajor -> num -> CL_RecRuleFire) (M:CL_TargetMajor) (rP:num) =
    CL_RecRuleFire_nested M.lvls (MAP (CL_Expr_abstractPrefix rP 0) M.ds)
End

(* Lean: ConLeche.generatedRules  Kernel_Inductives_RecCheck.lean:444 *)
Definition CL_generatedRules_def:
  (CL_generatedRules : num -> CL_TargetMajor -> CL_Expr list -> CL_RecRule list) (rP:num) (M:CL_TargetMajor)
    (rhss:CL_Expr list) =
    let rules = CL_sumRules M.ctors rhss in
    case M.member of
      NONE =>
          (let fire = CL_auxRuleFire M rP in
           MAP
             (\(rl:CL_RecRule).
                (<| ctor := rl.ctor ; nfields := rl.nfields ; fire := fire ; rhs := rl.rhs |> : CL_RecRule))
             rules)
    | SOME _ => rules
End

(* Lean: ConLeche.recKExpected_member  Kernel_Inductives_RecCheck.lean:468 *)
Theorem CL_recKExpected_member:
  !(p:CL_BlockShape) (M:CL_TargetMajor) (t:num).
    M.member = SOME t ==> CL_recKExpected p M ==> (?(c:CL_ConstantVal # num). M.ctors = [c] /\ SND c = 0)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `M.ctors` >> simp [CL_recKExpected_def] >>
  Cases_on `t'` >> simp [CL_recKExpected_def]
QED

(* Lean: ConLeche.blockRecInfosTF  Kernel_Inductives_RecCheck.lean:487 *)
Definition CL_blockRecInfosTF_def:
  (CL_blockRecInfosTF : CL_BlockShape -> num -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ConstantInfo list)
    (p:CL_BlockShape)
    _
    [] =
    [] /\
  (CL_blockRecInfosTF : CL_BlockShape -> num -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ConstantInfo list)
    (p:CL_BlockShape)
    (m:num)
    (((cv:CL_ConstantVal), ((M:CL_TargetMajor), (rhss:CL_Expr list))) ::
       (rest:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    CL_ConstantInfo_recInfo cv (CL_BlockShape_majorIdxAt p m) (CL_BlockShape_rulePrefixAt p m)
      (CL_recKExpected p M)
      (CL_generatedRules (CL_BlockShape_rulePrefixAt p m) M rhss) ::
      CL_blockRecInfosTF p (m + 1) rest
End
