Theory CL3_Kernel_Inductives_BlockInstall_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Core CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_SumInstall
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_ExprOps_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_SumInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.piDomsMentionAny  Kernel_Inductives_BlockInstall.lean:84 *)
Definition CL_Expr_piDomsMentionAny_def:
  ((CL_Expr_piDomsMentionAny : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_forallE ty b) <=>
     CL_Expr_mentionsAnyConst names ty \/ CL_Expr_piDomsMentionAny names b) /\
  ((CL_Expr_piDomsMentionAny : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) _ <=> F)
End

(* Lean: ConLeche.blockIsRec  Kernel_Inductives_BlockInstall.lean:91 *)
Definition CL_blockIsRec_def:
  (CL_blockIsRec : CL_BlockShape -> bool) (p:CL_BlockShape) <=>
    EXISTS
      (\(ms:CL_MemberShape).
         EXISTS
           (\(c:CL_ConstantVal # num). CL_Expr_piDomsMentionAny (CL_BlockShape_memberNames p) (FST c).type)
           ms.ctors)
      p.members
End

(* Lean: ConLeche.checkBlockTele  Kernel_Inductives_BlockInstall.lean:107 *)
Definition CL_checkBlockTele_CheckM_def:
  (CL_checkBlockTele_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_MemberShape -> (CL_CheckError, CL_ConstantVal # CL_Level) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    (ms:CL_MemberShape) =
    CL_Except_bind (CL_checkConstantVal_CheckM ops env ms.cvT F F F) (\(xr:unit).
    CL_Except_bind (CL_checkSumTele_CheckM (nP + ms.nIdx) ms.cvT) (\(xx:CL_ConstantVal # CL_Level).
    let ((cvTa:CL_ConstantVal), (s:CL_Level)) = xx in
    CL_Except_bind (CL_unwrapOr_CheckM (CL_Expr_stripPis (nP + ms.nIdx) cvTa.type)
         (CL_CheckError_internal (CL_Str "direct sum: type former telescope"))) (\(xx1:CL_Expr list # CL_Expr).
    let (_, (tbody:CL_Expr)) = xx1 in
    let xdo_jp = (\(xr1:unit). CL_Except_ok (cvTa, s)) in
    if tbody = CL_Expr_sort s then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_internal (CL_Str "direct sum: type former result sort"))) (\(xr1:unit).
      xdo_jp xr1))))
End

Definition CL_checkBlockTele_CheckCM_def:
  (CL_checkBlockTele_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_MemberShape -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # CL_Level) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (nP:num)
    (ms:CL_MemberShape) =
    CL_StateT_bind (CL_checkConstantVal_CheckCM ops env ms.cvT F F F) (\(xr:unit).
    CL_StateT_bind (CL_checkSumTele (nP + ms.nIdx) ms.cvT) (\(xx:CL_ConstantVal # CL_Level).
    let ((cvTa:CL_ConstantVal), (s:CL_Level)) = xx in
    CL_StateT_bind (CL_unwrapOr (CL_Expr_stripPis (nP + ms.nIdx) cvTa.type)
         (CL_CheckError_internal (CL_Str "direct sum: type former telescope"))) (\(xx1:CL_Expr list # CL_Expr).
    let (_, (tbody:CL_Expr)) = xx1 in
    let xdo_jp = (\(xr1:unit). CL_StateT_pure (cvTa, s)) in
    if tbody = CL_Expr_sort s then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_internal (CL_Str "direct sum: type former result sort"))) (\(xr1:unit).
      xdo_jp xr1))))
End

Definition CL_checkBlockTele_FueledM_def:
  (CL_checkBlockTele_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_MemberShape -> num -> (CL_CheckError, CL_ConstantVal # CL_Level) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    (ms:CL_MemberShape) =
    CL_FueledM_bind (CL_checkConstantVal_FueledM ops env ms.cvT F F F)
      (\(xr:unit).
         CL_FueledM_bind (CL_checkSumTele_FueledM (nP + ms.nIdx) ms.cvT)
           (\(xx:CL_ConstantVal # CL_Level).
              let ((cvTa:CL_ConstantVal), (s:CL_Level)) = xx in
              CL_FueledM_bind
                (CL_unwrapOr_FueledM (CL_Expr_stripPis (nP + ms.nIdx) cvTa.type)
                   (CL_CheckError_internal (CL_Str "direct sum: type former telescope")))
                (\(xx1:CL_Expr list # CL_Expr).
                   let (_, (tbody:CL_Expr)) = xx1 in
                   let xdo_jp = (\(xr1:unit). CL_FueledM_pure (cvTa, s)) in
                   if tbody = CL_Expr_sort s then
                     xdo_jp ()
                   else
                     CL_FueledM_bind
                       (CL_FueledM_throw
                          (CL_CheckError_internal (CL_Str "direct sum: type former result sort")))
                       (\(xr1:unit). xdo_jp xr1))))
End

(* Lean: ConLeche.checkBlockTeles  Kernel_Inductives_BlockInstall.lean:120 *)
Definition CL_checkBlockTeles_CheckM_def:
  (CL_checkBlockTeles_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_MemberShape list -> (CL_CheckError, (CL_ConstantVal # CL_Level) list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    [] =
    CL_Except_ok [] /\
  (CL_checkBlockTeles_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_MemberShape list -> (CL_CheckError, (CL_ConstantVal # CL_Level) list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_Except_bind (CL_checkBlockTele_CheckM ops env nP ms) (\(r:CL_ConstantVal # CL_Level).
    CL_Except_bind (CL_checkBlockTeles_CheckM ops env nP rest) (\(rs:(CL_ConstantVal # CL_Level) list).
    CL_Except_ok (r :: rs)))
End

Definition CL_checkBlockTeles_CheckCM_def:
  (CL_checkBlockTeles_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_MemberShape list -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # CL_Level) list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (nP:num)
    [] =
    CL_StateT_pure [] /\
  (CL_checkBlockTeles_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_MemberShape list -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # CL_Level) list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (nP:num)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind (CL_checkBlockTele_CheckCM ops env nP ms) (\(r:CL_ConstantVal # CL_Level).
    CL_StateT_bind (CL_checkBlockTeles_CheckCM ops env nP rest) (\(rs:(CL_ConstantVal # CL_Level) list).
    CL_StateT_pure (r :: rs)))
End

Definition CL_checkBlockTeles_FueledM_def:
  (CL_checkBlockTeles_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_MemberShape list -> num -> (CL_CheckError, (CL_ConstantVal # CL_Level) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    [] =
    CL_FueledM_pure [] /\
  (CL_checkBlockTeles_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_MemberShape list -> num -> (CL_CheckError, (CL_ConstantVal # CL_Level) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_FueledM_bind (CL_checkBlockTele_FueledM ops env nP ms)
      (\(r:CL_ConstantVal # CL_Level).
         CL_FueledM_bind (CL_checkBlockTeles_FueledM ops env nP rest)
           (\(rs:(CL_ConstantVal # CL_Level) list). CL_FueledM_pure (r :: rs)))
End

(* Lean: ConLeche.checkBlockDomsAt  Kernel_Inductives_BlockInstall.lean:129 *)
Definition CL_checkBlockDomsAt_CheckM_def:
  (CL_checkBlockDomsAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    0 =
    CL_Except_ok () /\
  (CL_checkBlockDomsAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    (SUC (j:num)) =
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j fvs) (CL_CheckError_internal (CL_Str "block: domain index"))) (\(a:CL_Expr).
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j doms) (CL_CheckError_internal (CL_Str "block: domain index"))) (\(b:CL_Expr).
    CL_Except_bind (ops.isDefEq env (off + j) (CL_Expr_fvarTypeD a) b) (\(r:bool).
    let xdo_jp = (\(xr:unit). CL_checkBlockDomsAt_CheckM ops env off fvs doms j) in
    if r then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_checkBlockDomsAt_CheckCM_def:
  (CL_checkBlockDomsAt_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    0 =
    CL_StateT_pure () /\
  (CL_checkBlockDomsAt_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    (SUC (j:num)) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "block: domain index"))) (\(a:CL_Expr).
    CL_StateT_bind (CL_unwrapOr (oEL j doms) (CL_CheckError_internal (CL_Str "block: domain index"))) (\(b:CL_Expr).
    CL_StateT_bind (ops.isDefEq env (off + j) (CL_Expr_fvarTypeD a) b) (\(r:bool).
    let xdo_jp = (\(xr:unit). CL_checkBlockDomsAt_CheckCM ops env off fvs doms j) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_checkBlockDomsAt_FueledM_def:
  (CL_checkBlockDomsAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    0 =
    CL_FueledM_pure () /\
  (CL_checkBlockDomsAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    (SUC (j:num)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (oEL j fvs) (CL_CheckError_internal (CL_Str "block: domain index")))
      (\(a:CL_Expr).
         CL_FueledM_bind
           (CL_unwrapOr_FueledM (oEL j doms) (CL_CheckError_internal (CL_Str "block: domain index")))
           (\(b:CL_Expr).
              CL_FueledM_bind (ops.isDefEq env (off + j) (CL_Expr_fvarTypeD a) b)
                (\(r:bool).
                   let xdo_jp = (\(xr:unit). CL_checkBlockDomsAt_FueledM ops env off fvs doms j) in
                   if r then
                     xdo_jp ()
                   else
                     CL_FueledM_bind
                       (CL_FueledM_throw
                          (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match")))
                       (\(xr:unit). xdo_jp xr))))
End

(* Lean: ConLeche.checkBlockAgree  Kernel_Inductives_BlockInstall.lean:145 *)
Definition CL_checkBlockAgree_CheckM_def:
  (CL_checkBlockAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_ConstantVal -> CL_Level -> (CL_ConstantVal # CL_Level) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    (cvTa0:CL_ConstantVal)
    (s0:CL_Level)
    [] =
    CL_Except_ok () /\
  (CL_checkBlockAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_ConstantVal -> CL_Level -> (CL_ConstantVal # CL_Level) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (nP:num)
    (cvTa0:CL_ConstantVal)
    (s0:CL_Level)
    (((cvTa:CL_ConstantVal), (s:CL_Level)) :: (rest:(CL_ConstantVal # CL_Level) list)) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "block: type former telescope"))) (\(tq0:CL_Expr list # CL_Expr).
    CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars nP cvTa.type 0)
         (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\(tq:CL_Expr list # CL_Expr).
    let xdo_jp = (\(xr:unit).
             CL_Except_bind (CL_checkBlockDomsAt_CheckM ops env 0 (FST tq) (MAP CL_Expr_fvarTypeD (FST tq0)) nP) (\(xr1:unit).
             CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv s s0)) (\(r:bool).
             let xdo_jp = (\(xr2:unit). CL_checkBlockAgree_CheckM ops env nP cvTa0 s0 rest) in
             if r then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid (CL_Str "mutually inductive types must live in the same universe"))) (\(xr2:unit).
               xdo_jp xr2)))) in
    if LENGTH (FST tq) = LENGTH (FST tq0) then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\(xr:unit).
      xdo_jp xr)))
End

Definition CL_checkBlockAgree_CheckCM_def:
  (CL_checkBlockAgree_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_ConstantVal -> CL_Level -> (CL_ConstantVal # CL_Level) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (nP:num)
    (cvTa0:CL_ConstantVal)
    (s0:CL_Level)
    [] =
    CL_StateT_pure () /\
  (CL_checkBlockAgree_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_ConstantVal -> CL_Level -> (CL_ConstantVal # CL_Level) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (nP:num)
    (cvTa0:CL_ConstantVal)
    (s0:CL_Level)
    (((cvTa:CL_ConstantVal), (s:CL_Level)) :: (rest:(CL_ConstantVal # CL_Level) list)) =
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "block: type former telescope"))) (\(tq0:CL_Expr list # CL_Expr).
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars nP cvTa.type 0)
         (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\(tq:CL_Expr list # CL_Expr).
    let xdo_jp = (\(xr:unit).
             CL_StateT_bind (CL_checkBlockDomsAt_CheckCM ops env 0 (FST tq) (MAP CL_Expr_fvarTypeD (FST tq0)) nP) (\(xr1:unit).
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv s s0)) (\(r:bool).
             let xdo_jp = (\(xr2:unit). CL_checkBlockAgree_CheckCM ops env nP cvTa0 s0 rest) in
             if r then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid (CL_Str "mutually inductive types must live in the same universe"))) (\(xr2:unit).
               xdo_jp xr2)))) in
    if LENGTH (FST tq) = LENGTH (FST tq0) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\(xr:unit).
      xdo_jp xr)))
End

Definition CL_checkBlockAgree_FueledM_def:
  (CL_checkBlockAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_ConstantVal -> CL_Level -> (CL_ConstantVal # CL_Level) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    (cvTa0:CL_ConstantVal)
    (s0:CL_Level)
    [] =
    CL_FueledM_pure () /\
  (CL_checkBlockAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_ConstantVal -> CL_Level -> (CL_ConstantVal # CL_Level) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (nP:num)
    (cvTa0:CL_ConstantVal)
    (s0:CL_Level)
    (((cvTa:CL_ConstantVal), (s:CL_Level)) :: (rest:(CL_ConstantVal # CL_Level) list)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (CL_openPisAtFvars nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "block: type former telescope")))
      (\(tq0:CL_Expr list # CL_Expr).
         CL_FueledM_bind
           (CL_unwrapOr_FueledM (CL_openPisAtFvars nP cvTa.type 0)
              (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match")))
           (\(tq:CL_Expr list # CL_Expr).
              let xdo_jp = (\(xr:unit).
                       CL_FueledM_bind
                         (CL_checkBlockDomsAt_FueledM ops env 0 (FST tq) (MAP CL_Expr_fvarTypeD (FST tq0)) nP)
                         (\(xr1:unit).
                            CL_FueledM_bind
                              (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquiv s s0))
                              (\(r:bool).
                                 let xdo_jp = (\(xr2:unit). CL_checkBlockAgree_FueledM ops env nP cvTa0 s0 rest) in
                                 if r then
                                   xdo_jp ()
                                 else
                                   CL_FueledM_bind
                                     (CL_FueledM_throw
                                        (CL_CheckError_invalid
                                           (CL_Str "mutually inductive types must live in the same universe")))
                                     (\(xr2:unit). xdo_jp xr2)))) in
              if LENGTH (FST tq) = LENGTH (FST tq0) then
                xdo_jp ()
              else
                CL_FueledM_bind
                  (CL_FueledM_throw
                     (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match")))
                  (\(xr:unit). xdo_jp xr)))
End

(* Lean: ConLeche.consBlockInds  Kernel_Inductives_BlockInstall.lean:167 *)
Definition CL_consBlockInds_def:
  (CL_consBlockInds : CL_BlockShape -> bool -> CL_ConstantVal list -> num -> CL_Env -> CL_Env)
    (p1:CL_BlockShape)
    (isRec:bool)
    []
    _
    (env:CL_Env) =
    env /\
  (CL_consBlockInds : CL_BlockShape -> bool -> CL_ConstantVal list -> num -> CL_Env -> CL_Env)
    (p1:CL_BlockShape)
    (isRec:bool)
    ((cvTa:CL_ConstantVal) :: (rest:CL_ConstantVal list))
    (i:num)
    (env:CL_Env) =
    CL_consBlockInds p1 isRec rest (i + 1)
      <| consts := (CL_ConstantInfo_indInfo cvTa (CL_blockCapsAt p1 i isRec) :: env.consts) ;
         tables := env.tables |>
End

(* Lean: ConLeche.checkBlockInds  Kernel_Inductives_BlockInstall.lean:175 *)
Definition CL_checkBlockInds_CheckM_def:
  (CL_checkBlockInds_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> bool -> (CL_CheckError, CL_Env # CL_BlockShape) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (isRec:bool) =
    case p.members of
      [] => CL_Except_error (CL_CheckError_internal (CL_Str "block: no type former"))
    | (ms0:CL_MemberShape) :: (rest:CL_MemberShape list) =>
          CL_Except_bind (CL_checkBlockTele_CheckM ops env p.nP ms0) (\(xx:CL_ConstantVal # CL_Level).
          let ((cvTa0:CL_ConstantVal), (s0:CL_Level)) = xx in
          CL_Except_bind (CL_checkBlockTeles_CheckM ops env p.nP rest) (\(cvs:(CL_ConstantVal # CL_Level) list).
          CL_Except_bind (CL_checkBlockAgree_CheckM ops env p.nP cvTa0 s0 cvs) (\(xr:unit).
          let p1 = CL_BlockShape_withSort p s0 in
          CL_Except_ok
            (CL_consBlockInds p1 isRec (MAP (\(x:CL_MemberShape). x.declared) p.members) 0 env, p1))))
End

Definition CL_checkBlockInds_CheckCM_def:
  (CL_checkBlockInds_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> bool -> CL_Cached_CState -> (CL_CheckError, (CL_Env # CL_BlockShape) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (isRec:bool) =
    case p.members of
      [] => CL_StateT_throw (CL_CheckError_internal (CL_Str "block: no type former"))
    | (ms0:CL_MemberShape) :: (rest:CL_MemberShape list) =>
          CL_StateT_bind (CL_checkBlockTele_CheckCM ops env p.nP ms0) (\(xx:CL_ConstantVal # CL_Level).
          let ((cvTa0:CL_ConstantVal), (s0:CL_Level)) = xx in
          CL_StateT_bind (CL_checkBlockTeles_CheckCM ops env p.nP rest) (\(cvs:(CL_ConstantVal # CL_Level) list).
          CL_StateT_bind (CL_checkBlockAgree_CheckCM ops env p.nP cvTa0 s0 cvs) (\(xr:unit).
          let p1 = CL_BlockShape_withSort p s0 in
          CL_StateT_pure
            (CL_consBlockInds p1 isRec (MAP (\(x:CL_MemberShape). x.declared) p.members) 0 env, p1))))
End

Definition CL_checkBlockInds_FueledM_def:
  (CL_checkBlockInds_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> bool -> num -> (CL_CheckError, CL_Env # CL_BlockShape) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (isRec:bool) =
    case p.members of
      [] => CL_FueledM_throw (CL_CheckError_internal (CL_Str "block: no type former"))
    | (ms0:CL_MemberShape) :: (rest:CL_MemberShape list) =>
          CL_FueledM_bind (CL_checkBlockTele_FueledM ops env p.nP ms0)
            (\(xx:CL_ConstantVal # CL_Level).
               let ((cvTa0:CL_ConstantVal), (s0:CL_Level)) = xx in
               CL_FueledM_bind (CL_checkBlockTeles_FueledM ops env p.nP rest)
                 (\(cvs:(CL_ConstantVal # CL_Level) list).
                    CL_FueledM_bind (CL_checkBlockAgree_FueledM ops env p.nP cvTa0 s0 cvs)
                      (\(xr:unit).
                         let p1 = CL_BlockShape_withSort p s0 in
                         CL_FueledM_pure
                           (CL_consBlockInds p1 isRec (MAP (\(x:CL_MemberShape). x.declared) p.members) 0
                              env,
                            p1))))
End

(* Lean: ConLeche.checkBlockCtors  Kernel_Inductives_BlockInstall.lean:199 *)
Definition CL_checkBlockCtors_CheckM_def:
  (CL_checkBlockCtors_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env0:CL_Env)
    (env:CL_Env)
    (p:CL_BlockShape)
    [] =
    CL_Except_ok () /\
  (CL_checkBlockCtors_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env0:CL_Env)
    (env:CL_Env)
    (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_Except_bind (CL_checkSumCtors_CheckM ops env0 env ms.cvT.name (CL_BlockShape_lps p) p.nP ms.nIdx p.resSort p.isProp
         p.large
         ms.cvT
         ms.ctors) (\(xr:unit).
    CL_checkBlockCtors_CheckM ops env0 env p rest)
End

Definition CL_checkBlockCtors_CheckCM_def:
  (CL_checkBlockCtors_CheckCM : CL_CheckerOps -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env0:CL_Env)
    (env:CL_Env)
    (p:CL_BlockShape)
    [] =
    CL_StateT_pure () /\
  (CL_checkBlockCtors_CheckCM : CL_CheckerOps -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env0:CL_Env)
    (env:CL_Env)
    (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind (CL_checkSumCtors_CheckCM ops env0 env ms.cvT.name (CL_BlockShape_lps p) p.nP ms.nIdx p.resSort
         p.isProp
         p.large
         ms.cvT
         ms.ctors) (\(xr:unit).
    CL_checkBlockCtors_CheckCM ops env0 env p rest)
End

Definition CL_checkBlockCtors_FueledM_def:
  (CL_checkBlockCtors_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env0:CL_Env)
    (env:CL_Env)
    (p:CL_BlockShape)
    [] =
    CL_FueledM_pure () /\
  (CL_checkBlockCtors_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env0:CL_Env)
    (env:CL_Env)
    (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_FueledM_bind
      (CL_checkSumCtors_FueledM ops env0 env ms.cvT.name (CL_BlockShape_lps p) p.nP ms.nIdx p.resSort
         p.isProp
         p.large
         ms.cvT
         ms.ctors)
      (\(xr:unit). CL_checkBlockCtors_FueledM ops env0 env p rest)
End

(* Lean: ConLeche.checkAbsCtorSorts  Kernel_Inductives_BlockInstall.lean:226 *)
Definition CL_checkAbsCtorSorts_CheckM_def:
  (CL_checkAbsCtorSorts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    ((oo:CL_NestFieldKind list # CL_Expr) :: (os:(CL_NestFieldKind list # CL_Expr) list)) =
    (let xdo_jp = (\(xr:unit).
              CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars (SND c) (SND oo) (CL_NestCtx_hiAt ctx 0))
                   (CL_CheckError_internal (CL_Str "direct rec: abstracted constructor fields"))) (\(xq:CL_Expr list # CL_Expr).
              CL_Except_bind (CL_checkStructFieldSortsI_CheckM ops env (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T)
                   F
                   ctx.sort
                   (CL_NestCtx_hiAt ctx 0)
                   (FST xq)
                   []
                   (SND c)) (\(xr1:unit).
              CL_checkAbsCtorSorts_CheckM ops env ctx cs os))) in
     if CL_Expr_allLevelParamsDefined ctx.lps (SND oo) then
       xdo_jp ()
     else
       CL_Except_bind (CL_Except_error
            (CL_CheckError_internal
               (CL_Str "direct rec: a positivity normal form outside the block's level parameters"))) (\(xr:unit).
       xdo_jp xr)) /\
  (CL_checkAbsCtorSorts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_Except_ok ()
End

Definition CL_checkAbsCtorSorts_CheckCM_def:
  (CL_checkAbsCtorSorts_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    ((oo:CL_NestFieldKind list # CL_Expr) :: (os:(CL_NestFieldKind list # CL_Expr) list)) =
    (let xdo_jp = (\(xr:unit).
              CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars (SND c) (SND oo) (CL_NestCtx_hiAt ctx 0))
                   (CL_CheckError_internal (CL_Str "direct rec: abstracted constructor fields"))) (\(xq:CL_Expr list # CL_Expr).
              CL_StateT_bind (CL_checkStructFieldSortsI_CheckCM ops env (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T)
                   F
                   ctx.sort
                   (CL_NestCtx_hiAt ctx 0)
                   (FST xq)
                   []
                   (SND c)) (\(xr1:unit).
              CL_checkAbsCtorSorts_CheckCM ops env ctx cs os))) in
     if CL_Expr_allLevelParamsDefined ctx.lps (SND oo) then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_internal
               (CL_Str "direct rec: a positivity normal form outside the block's level parameters"))) (\(xr:unit).
       xdo_jp xr)) /\
  (CL_checkAbsCtorSorts_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_StateT_pure ()
End

Definition CL_checkAbsCtorSorts_FueledM_def:
  (CL_checkAbsCtorSorts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    ((oo:CL_NestFieldKind list # CL_Expr) :: (os:(CL_NestFieldKind list # CL_Expr) list)) =
    (let xdo_jp = (\(xr:unit).
              CL_FueledM_bind
                (CL_unwrapOr_FueledM (CL_openPisAtFvars (SND c) (SND oo) (CL_NestCtx_hiAt ctx 0))
                   (CL_CheckError_internal (CL_Str "direct rec: abstracted constructor fields")))
                (\(xq:CL_Expr list # CL_Expr).
                   CL_FueledM_bind
                     (CL_checkStructFieldSortsI_FueledM ops env
                        (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T)
                        F
                        ctx.sort
                        (CL_NestCtx_hiAt ctx 0)
                        (FST xq)
                        []
                        (SND c))
                     (\(xr1:unit). CL_checkAbsCtorSorts_FueledM ops env ctx cs os))) in
     if CL_Expr_allLevelParamsDefined ctx.lps (SND oo) then
       xdo_jp ()
     else
       CL_FueledM_bind
         (CL_FueledM_throw
            (CL_CheckError_internal
               (CL_Str "direct rec: a positivity normal form outside the block's level parameters")))
         (\(xr:unit). xdo_jp xr)) /\
  (CL_checkAbsCtorSorts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_FueledM_pure ()
End

(* Lean: ConLeche.checkAbsCtorSortsAll  Kernel_Inductives_BlockInstall.lean:250 *)
Definition CL_checkAbsCtorSortsAll_CheckM_def:
  (CL_checkAbsCtorSortsAll_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    ((os:(CL_NestFieldKind list # CL_Expr) list) :: (oss:(CL_NestFieldKind list # CL_Expr) list list)) =
    CL_Except_bind (CL_checkAbsCtorSorts_CheckM ops env ctx cs os) (\(xr:unit).
    CL_checkAbsCtorSortsAll_CheckM ops env ctx css oss) /\
  (CL_checkAbsCtorSortsAll_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_Except_ok ()
End

Definition CL_checkAbsCtorSortsAll_CheckCM_def:
  (CL_checkAbsCtorSortsAll_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    ((os:(CL_NestFieldKind list # CL_Expr) list) :: (oss:(CL_NestFieldKind list # CL_Expr) list list)) =
    CL_StateT_bind (CL_checkAbsCtorSorts_CheckCM ops env ctx cs os) (\(xr:unit).
    CL_checkAbsCtorSortsAll_CheckCM ops env ctx css oss) /\
  (CL_checkAbsCtorSortsAll_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_StateT_pure ()
End

Definition CL_checkAbsCtorSortsAll_FueledM_def:
  (CL_checkAbsCtorSortsAll_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    ((os:(CL_NestFieldKind list # CL_Expr) list) :: (oss:(CL_NestFieldKind list # CL_Expr) list list)) =
    CL_FueledM_bind (CL_checkAbsCtorSorts_FueledM ops env ctx cs os)
      (\(xr:unit). CL_checkAbsCtorSortsAll_FueledM ops env ctx css oss) /\
  (CL_checkAbsCtorSortsAll_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_FueledM_pure ()
End

(* Lean: ConLeche.blockNestCtx  Kernel_Inductives_BlockInstall.lean:258 *)
Definition CL_blockNestCtx_CheckM_def:
  (CL_blockNestCtx_CheckM : CL_BlockShape -> (CL_Name -> CL_ConstantInfo option) -> (CL_CheckError, CL_NestCtx # CL_Expr list) CL_Except)
    (p:CL_BlockShape)
    (findQ:CL_Name -> CL_ConstantInfo option) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_List_headQ (CL_BlockShape_formers p))
         (CL_CheckError_internal (CL_Str "direct rec: no type former"))) (\(cvTa0:CL_ConstantVal).
    CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars p.nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope"))) (\(pq:CL_Expr list # CL_Expr).
    let ctx = CL_BlockShape_nestCtx p (FST pq) findQ in
    CL_Except_bind (CL_unwrapOr_CheckM (CL_nestHoles ctx)
         (CL_CheckError_internal (CL_Str "direct rec: a member is not a stored former"))) (\(holes:CL_Expr list).
    CL_Except_ok (ctx, holes))))
End

Definition CL_blockNestCtx_CheckCM_def:
  (CL_blockNestCtx_CheckCM : CL_BlockShape -> (CL_Name -> CL_ConstantInfo option) -> CL_Cached_CState -> (CL_CheckError, (CL_NestCtx # CL_Expr list) # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    (findQ:CL_Name -> CL_ConstantInfo option) =
    CL_StateT_bind (CL_unwrapOr (CL_List_headQ (CL_BlockShape_formers p))
         (CL_CheckError_internal (CL_Str "direct rec: no type former"))) (\(cvTa0:CL_ConstantVal).
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars p.nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope"))) (\(pq:CL_Expr list # CL_Expr).
    let ctx = CL_BlockShape_nestCtx p (FST pq) findQ in
    CL_StateT_bind (CL_unwrapOr (CL_nestHoles ctx)
         (CL_CheckError_internal (CL_Str "direct rec: a member is not a stored former"))) (\(holes:CL_Expr list).
    CL_StateT_pure (ctx, holes))))
End

Definition CL_blockNestCtx_FueledM_def:
  (CL_blockNestCtx_FueledM : CL_BlockShape -> (CL_Name -> CL_ConstantInfo option) -> num -> (CL_CheckError, CL_NestCtx # CL_Expr list) CL_Except)
    (p:CL_BlockShape)
    (findQ:CL_Name -> CL_ConstantInfo option) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (CL_List_headQ (CL_BlockShape_formers p))
         (CL_CheckError_internal (CL_Str "direct rec: no type former")))
      (\(cvTa0:CL_ConstantVal).
         CL_FueledM_bind
           (CL_unwrapOr_FueledM (CL_openPisAtFvars p.nP cvTa0.type 0)
              (CL_CheckError_internal (CL_Str "direct rec: type former telescope")))
           (\(pq:CL_Expr list # CL_Expr).
              let ctx = CL_BlockShape_nestCtx p (FST pq) findQ in
              CL_FueledM_bind
                (CL_unwrapOr_FueledM (CL_nestHoles ctx)
                   (CL_CheckError_internal (CL_Str "direct rec: a member is not a stored former")))
                (\(holes:CL_Expr list). CL_FueledM_pure (ctx, holes))))
End

(* Lean: ConLeche.checkBlockPositivity  Kernel_Inductives_BlockInstall.lean:277 *)
Definition CL_checkBlockPositivity_CheckM_def:
  (CL_checkBlockPositivity_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> CL_BlockShape -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list list # CL_NestState) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env1:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (p:CL_BlockShape) =
    CL_Except_bind (CL_blockNestCtx_CheckM p findQ) (\(xx:CL_NestCtx # CL_Expr list).
    let ((ctx:CL_NestCtx), (holes:CL_Expr list)) = xx in
    CL_Except_bind (CL_nestUniform_CheckM ctx (CL_BlockShape_memberCtors p)) (\(xr:unit).
    CL_Except_bind (CL_nestRoot_CheckM ops env1 ctx holes (CL_BlockShape_memberCtors p)
         <| keys := [] ; active := [] ; ctorNfs := [] |>) (\(xx1:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
    let ((outs:(CL_NestFieldKind list # CL_Expr) list list), (st:CL_NestState)) = xx1 in
    CL_Except_bind (CL_checkAbsCtorSortsAll_CheckM ops env1 ctx (CL_BlockShape_memberCtors p) outs) (\(xr1:unit).
    CL_Except_ok (outs, st)))))
End

Definition CL_checkBlockPositivity_CheckCM_def:
  (CL_checkBlockPositivity_CheckCM : CL_CheckerOps -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> CL_BlockShape -> CL_Cached_CState -> (CL_CheckError, ((CL_NestFieldKind list # CL_Expr) list list # CL_NestState) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env1:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (p:CL_BlockShape) =
    CL_StateT_bind (CL_blockNestCtx_CheckCM p findQ) (\(xx:CL_NestCtx # CL_Expr list).
    let ((ctx:CL_NestCtx), (holes:CL_Expr list)) = xx in
    CL_StateT_bind (CL_nestUniform_CheckCM ctx (CL_BlockShape_memberCtors p)) (\(xr:unit).
    CL_StateT_bind (CL_nestRoot_CheckCM ops env1 ctx holes (CL_BlockShape_memberCtors p)
         <| keys := [] ; active := [] ; ctorNfs := [] |>) (\(xx1:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
    let ((outs:(CL_NestFieldKind list # CL_Expr) list list), (st:CL_NestState)) = xx1 in
    CL_StateT_bind (CL_checkAbsCtorSortsAll_CheckCM ops env1 ctx (CL_BlockShape_memberCtors p) outs) (\(xr1:unit).
    CL_StateT_pure (outs, st)))))
End

Definition CL_checkBlockPositivity_FueledM_def:
  (CL_checkBlockPositivity_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> CL_BlockShape -> num -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list list # CL_NestState) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env1:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (p:CL_BlockShape) =
    CL_FueledM_bind (CL_blockNestCtx_FueledM p findQ)
      (\(xx:CL_NestCtx # CL_Expr list).
         let ((ctx:CL_NestCtx), (holes:CL_Expr list)) = xx in
         CL_FueledM_bind (CL_nestUniform_FueledM ctx (CL_BlockShape_memberCtors p))
           (\(xr:unit).
              CL_FueledM_bind
                (CL_nestRoot_FueledM ops env1 ctx holes (CL_BlockShape_memberCtors p)
                   <| keys := [] ; active := [] ; ctorNfs := [] |>)
                (\(xx1:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
                   let ((outs:(CL_NestFieldKind list # CL_Expr) list list), (st:CL_NestState)) = xx1 in
                   CL_FueledM_bind
                     (CL_checkAbsCtorSortsAll_FueledM ops env1 ctx (CL_BlockShape_memberCtors p) outs)
                     (\(xr1:unit). CL_FueledM_pure (outs, st)))))
End

(* Lean: ConLeche.checkBlockIdxSorts  Kernel_Inductives_BlockInstall.lean:296 *)
Definition CL_checkBlockIdxSorts_CheckM_def:
  (CL_checkBlockIdxSorts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env1:CL_Env)
    (p:CL_BlockShape)
    [] =
    CL_Except_ok () /\
  (CL_checkBlockIdxSorts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env1:CL_Env)
    (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope"))) (\(tq:CL_Expr list # CL_Expr).
    CL_Except_bind (CL_checkStructFieldSortsI_CheckM ops env1 T F p.resSort p.nP (DROP p.nP (FST tq)) [] ms.nIdx) (\(xr:unit).
    CL_checkBlockIdxSorts_CheckM ops env1 p rest))
End

Definition CL_checkBlockIdxSorts_CheckCM_def:
  (CL_checkBlockIdxSorts_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env1:CL_Env)
    (p:CL_BlockShape)
    [] =
    CL_StateT_pure () /\
  (CL_checkBlockIdxSorts_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env1:CL_Env)
    (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope"))) (\(tq:CL_Expr list # CL_Expr).
    CL_StateT_bind (CL_checkStructFieldSortsI_CheckCM ops env1 T F p.resSort p.nP (DROP p.nP (FST tq)) [] ms.nIdx) (\(xr:unit).
    CL_checkBlockIdxSorts_CheckCM ops env1 p rest))
End

Definition CL_checkBlockIdxSorts_FueledM_def:
  (CL_checkBlockIdxSorts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env1:CL_Env)
    (p:CL_BlockShape)
    [] =
    CL_FueledM_pure () /\
  (CL_checkBlockIdxSorts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_MemberShape list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env1:CL_Env)
    (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (CL_openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope")))
      (\(tq:CL_Expr list # CL_Expr).
         CL_FueledM_bind
           (CL_checkStructFieldSortsI_FueledM ops env1 T F p.resSort p.nP (DROP p.nP (FST tq)) [] ms.nIdx)
           (\(xr:unit). CL_checkBlockIdxSorts_FueledM ops env1 p rest))
End

(* Lean: ConLeche.consBlockCtors  Kernel_Inductives_BlockInstall.lean:308 *)
Definition CL_consBlockCtors_def:
  (CL_consBlockCtors : num -> (CL_Name # (CL_ConstantVal # num) list) list -> CL_Env -> CL_Env) (nP:num) []
    (env:CL_Env) =
    env /\
  (CL_consBlockCtors : num -> (CL_Name # (CL_ConstantVal # num) list) list -> CL_Env -> CL_Env) (nP:num)
    (((TT:CL_Name), (ctorList:(CL_ConstantVal # num) list)) ::
       (rest:(CL_Name # (CL_ConstantVal # num) list) list))
    (env:CL_Env) =
    CL_consBlockCtors nP rest (CL_consSumCtors nP TT ctorList env)
End

(* Lean: ConLeche.consBlockRecs  Kernel_Inductives_BlockInstall.lean:314 *)
Definition CL_consBlockRecs_def:
  (CL_consBlockRecs : CL_BlockShape -> num -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    _
    []
    (env:CL_Env) =
    env /\
  (CL_consBlockRecs : CL_BlockShape -> num -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    (m:num)
    (((cvRa:CL_ConstantVal), ((rhss:CL_Expr list), (_, (ctorList:(CL_ConstantVal # num) list)))) ::
       (rest:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list))
    (env:CL_Env) =
    CL_consBlockRecs p (m + 1) rest
      <| consts := (CL_ConstantInfo_recInfo cvRa (CL_BlockShape_majorIdxAt p m)
                    (CL_BlockShape_rulePrefixAt p m)
                    F
                    (CL_sumRules ctorList rhss) ::
                    env.consts) ;
         tables := env.tables |>
End

(* Lean: ConLeche.consBlockRecsBare  Kernel_Inductives_BlockInstall.lean:332 *)
Definition CL_consBlockRecsBare_def:
  (CL_consBlockRecsBare : CL_BlockShape -> num -> (CL_ConstantVal # num) list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    _
    []
    (env:CL_Env) =
    env /\
  (CL_consBlockRecsBare : CL_BlockShape -> num -> (CL_ConstantVal # num) list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    (m:num)
    (((cvRa:CL_ConstantVal), _) :: (rest:(CL_ConstantVal # num) list))
    (env:CL_Env) =
    CL_consBlockRecsBare p (m + 1) rest
      <| consts := (CL_ConstantInfo_recInfo cvRa (CL_BlockShape_majorIdxAt p m)
                    (CL_BlockShape_rulePrefixAt p m)
                    F
                    [] ::
                    env.consts) ;
         tables := env.tables |>
End
