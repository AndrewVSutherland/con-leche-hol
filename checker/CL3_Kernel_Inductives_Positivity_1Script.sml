Theory CL3_Kernel_Inductives_Positivity_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_FieldTele
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.closeTelescope  Kernel_Inductives_Positivity.lean:51 *)
Definition CL_closeTelescope_def:
  (CL_closeTelescope : CL_Expr list -> num -> CL_Expr -> CL_Expr) [] _ (body:CL_Expr) = body /\
  (CL_closeTelescope : CL_Expr list -> num -> CL_Expr -> CL_Expr) ((dom:CL_Expr) :: (bs:CL_Expr list))
    (i:num)
    (body:CL_Expr) =
    CL_Expr_forallE dom (CL_Expr_abstract1 (CL_closeTelescope bs (i + 1) body) i 0)
End

(* Lean: ConLeche.whnfTelescope  Kernel_Inductives_Positivity.lean:65 *)
Definition CL_whnfTelescope_CheckM_def:
  (CL_whnfTelescope_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr list # CL_Level) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (i:num)
    0
    (e:CL_Expr) =
    CL_Except_bind (ops.whnf env i e) (\(e':CL_Expr).
    case e' of
      CL_Expr_sort s => CL_Except_ok ([], s)
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a sort after its parameters and indices"))) /\
  (CL_whnfTelescope_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr list # CL_Level) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (i:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_Except_bind (ops.whnf env i e) (\(e':CL_Expr).
    case e' of
      CL_Expr_forallE dom body =>
          CL_Except_bind (CL_whnfTelescope_CheckM ops env (i + 1) n (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)) (\(xx:CL_Expr list # CL_Level).
          let ((bs:CL_Expr list), (s:CL_Level)) = xx in CL_Except_ok (dom :: bs, s))
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a telescope of its parameters and indices")))
End

Definition CL_whnfTelescope_CheckCM_def:
  (CL_whnfTelescope_CheckCM : CL_CheckerOps -> CL_Env -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, (CL_Expr list # CL_Level) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (i:num)
    0
    (e:CL_Expr) =
    CL_StateT_bind (ops.whnf env i e) (\(e':CL_Expr).
    case e' of
      CL_Expr_sort s => CL_StateT_pure ([], s)
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a sort after its parameters and indices"))) /\
  (CL_whnfTelescope_CheckCM : CL_CheckerOps -> CL_Env -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, (CL_Expr list # CL_Level) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (i:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_StateT_bind (ops.whnf env i e) (\(e':CL_Expr).
    case e' of
      CL_Expr_forallE dom body =>
          CL_StateT_bind (CL_whnfTelescope_CheckCM ops env (i + 1) n (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)) (\(xx:CL_Expr list # CL_Level).
          let ((bs:CL_Expr list), (s:CL_Level)) = xx in CL_StateT_pure (dom :: bs, s))
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a telescope of its parameters and indices")))
End

Definition CL_whnfTelescope_FueledM_def:
  (CL_whnfTelescope_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr list # CL_Level) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (i:num)
    0
    (e:CL_Expr) =
    CL_FueledM_bind (ops.whnf env i e)
      (\(e':CL_Expr).
         case e' of
           CL_Expr_sort s => CL_FueledM_pure ([], s)
         | _ =>
               CL_FueledM_throw
                 (CL_CheckError_invalid
                    (CL_Str
                       "direct sum: type former does not reduce to a sort after its parameters and indices"))) /\
  (CL_whnfTelescope_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr list # CL_Level) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (i:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_FueledM_bind (ops.whnf env i e)
      (\(e':CL_Expr).
         case e' of
           CL_Expr_forallE dom body =>
               CL_FueledM_bind
                 (CL_whnfTelescope_FueledM ops env (i + 1) n
                    (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0))
                 (\(xx:CL_Expr list # CL_Level).
                    let ((bs:CL_Expr list), (s:CL_Level)) = xx in CL_FueledM_pure (dom :: bs, s))
         | _ =>
               CL_FueledM_throw
                 (CL_CheckError_invalid
                    (CL_Str
                       "direct sum: type former does not reduce to a telescope of its parameters and indices")))
End

(* Lean: ConLeche.reducedFormer  Kernel_Inductives_Positivity.lean:90 *)
Definition CL_reducedFormer_CheckM_def:
  (CL_reducedFormer_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantVal -> num -> (CL_CheckError, CL_ConstantVal) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (n:num) =
    CL_Except_bind (CL_whnfTelescope_CheckM ops env 0 n cv.type) (\(xx:CL_Expr list # CL_Level).
    let ((bs:CL_Expr list), (s:CL_Level)) = xx in
    CL_Except_ok
      (<| name := cv.name ; levelParams := cv.levelParams ; type := CL_closeTelescope bs 0 (CL_Expr_sort s) |> : CL_ConstantVal))
End

Definition CL_reducedFormer_CheckCM_def:
  (CL_reducedFormer_CheckCM : CL_CheckerOps -> CL_Env -> CL_ConstantVal -> num -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (n:num) =
    CL_StateT_bind (CL_whnfTelescope_CheckCM ops env 0 n cv.type) (\(xx:CL_Expr list # CL_Level).
    let ((bs:CL_Expr list), (s:CL_Level)) = xx in
    CL_StateT_pure
      (<| name := cv.name ; levelParams := cv.levelParams ; type := CL_closeTelescope bs 0 (CL_Expr_sort s) |> : CL_ConstantVal))
End

Definition CL_reducedFormer_FueledM_def:
  (CL_reducedFormer_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantVal -> num -> num -> (CL_CheckError, CL_ConstantVal) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (n:num) =
    CL_FueledM_bind (CL_whnfTelescope_FueledM ops env 0 n cv.type)
      (\(xx:CL_Expr list # CL_Level).
         let ((bs:CL_Expr list), (s:CL_Level)) = xx in
         CL_FueledM_pure
           (<| name := cv.name ; levelParams := cv.levelParams ; type := CL_closeTelescope bs 0 (CL_Expr_sort s) |> : CL_ConstantVal))
End

(* Lean: ConLeche.familyTelescope  Kernel_Inductives_Positivity.lean:96 *)
Definition CL_familyTelescope_CheckM_def:
  (CL_familyTelescope_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantVal -> CL_IndCaps -> (CL_CheckError, CL_Expr) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if CL_formerDefHeaded cv then
      CL_Except_bind (CL_reducedFormer_CheckM ops env cv (caps.nparams + caps.nIdx)) (\(cvR:CL_ConstantVal).
      CL_Except_ok cvR.type)
    else
      CL_Except_ok cv.type
End

Definition CL_familyTelescope_CheckCM_def:
  (CL_familyTelescope_CheckCM : CL_CheckerOps -> CL_Env -> CL_ConstantVal -> CL_IndCaps -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if CL_formerDefHeaded cv then
      CL_StateT_bind (CL_reducedFormer_CheckCM ops env cv (caps.nparams + caps.nIdx)) (\(cvR:CL_ConstantVal).
      CL_StateT_pure cvR.type)
    else
      CL_StateT_pure cv.type
End

Definition CL_familyTelescope_FueledM_def:
  (CL_familyTelescope_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantVal -> CL_IndCaps -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if CL_formerDefHeaded cv then
      CL_FueledM_bind (CL_reducedFormer_FueledM ops env cv (caps.nparams + caps.nIdx))
        (\(cvR:CL_ConstantVal). CL_FueledM_pure cvR.type)
    else
      CL_FueledM_pure cv.type
End

(* Lean: ConLeche.checkSpineAt  Kernel_Inductives_Positivity.lean:105 *)
Definition CL_checkSpineAt_CheckM_def:
  (CL_checkSpineAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    _
    [] =
    CL_Except_ok () /\
  (CL_checkSpineAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (d:num)
    (t:CL_Expr)
    ((a:CL_Expr) :: (ass:CL_Expr list)) =
    (case t of
       CL_Expr_forallE ty body =>
           CL_Except_bind (ops.inferType env d a) (\(ta:CL_Expr).
           CL_Except_bind (ops.isDefEq env d ta ty) (\(r:bool).
           let xdo_jp = (\(xr:unit). CL_checkSpineAt_CheckM ops env d (CL_Expr_instantiate1 body a 0) ass) in
           if r then
             xdo_jp ()
           else
             CL_Except_bind (CL_Except_error
                  (CL_CheckError_invalid (CL_Str "application type mismatch at a family's parameters"))) (\(xr:unit).
             xdo_jp xr)))
     | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected at a family's parameters")))
End

Definition CL_checkSpineAt_CheckCM_def:
  (CL_checkSpineAt_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    _
    [] =
    CL_StateT_pure () /\
  (CL_checkSpineAt_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (d:num)
    (t:CL_Expr)
    ((a:CL_Expr) :: (ass:CL_Expr list)) =
    (case t of
       CL_Expr_forallE ty body =>
           CL_StateT_bind (ops.inferType env d a) (\(ta:CL_Expr).
           CL_StateT_bind (ops.isDefEq env d ta ty) (\(r:bool).
           let xdo_jp = (\(xr:unit). CL_checkSpineAt_CheckCM ops env d (CL_Expr_instantiate1 body a 0) ass) in
           if r then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw
                  (CL_CheckError_invalid (CL_Str "application type mismatch at a family's parameters"))) (\(xr:unit).
             xdo_jp xr)))
     | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected at a family's parameters")))
End

Definition CL_checkSpineAt_FueledM_def:
  (CL_checkSpineAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    _
    [] =
    CL_FueledM_pure () /\
  (CL_checkSpineAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (d:num)
    (t:CL_Expr)
    ((a:CL_Expr) :: (ass:CL_Expr list)) =
    (case t of
       CL_Expr_forallE ty body =>
           CL_FueledM_bind (ops.inferType env d a)
             (\(ta:CL_Expr).
                CL_FueledM_bind (ops.isDefEq env d ta ty)
                  (\(r:bool).
                     let xdo_jp = (\(xr:unit).
                              CL_checkSpineAt_FueledM ops env d (CL_Expr_instantiate1 body a 0) ass) in
                     if r then
                       xdo_jp ()
                     else
                       CL_FueledM_bind
                         (CL_FueledM_throw
                            (CL_CheckError_invalid
                               (CL_Str "application type mismatch at a family's parameters")))
                         (\(xr:unit). xdo_jp xr)))
     | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected at a family's parameters")))
End

(* Lean: ConLeche.familyKeyCheck  Kernel_Inductives_Positivity.lean:118 *)
Definition CL_familyKeyCheck_CheckM_def:
  (CL_familyKeyCheck_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Name -> CL_Level list -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (c:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list) =
    case findQ c of
      SOME (CL_ConstantInfo_indInfo cv caps) =>
          (let xdo_jp = (\(xr:unit).
                    CL_Except_bind (CL_familyTelescope_CheckM ops env cv caps) (\(ty:CL_Expr).
                    CL_checkSpineAt_CheckM ops env d (CL_Expr_instantiateLevelParams cv.levelParams us ty)
                      ds)) in
           if LENGTH us = LENGTH cv.levelParams then
             xdo_jp ()
           else
             CL_Except_bind (CL_Except_error
                  (CL_CheckError_invalid (CL_Str "incorrect number of universe levels at a family's key"))) (\(xr:unit).
             xdo_jp xr))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "a family's key is no stored family"))
End

Definition CL_familyKeyCheck_CheckCM_def:
  (CL_familyKeyCheck_CheckCM : CL_CheckerOps -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Name -> CL_Level list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (c:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list) =
    case findQ c of
      SOME (CL_ConstantInfo_indInfo cv caps) =>
          (let xdo_jp = (\(xr:unit).
                    CL_StateT_bind (CL_familyTelescope_CheckCM ops env cv caps) (\(ty:CL_Expr).
                    CL_checkSpineAt_CheckCM ops env d (CL_Expr_instantiateLevelParams cv.levelParams us ty)
                      ds)) in
           if LENGTH us = LENGTH cv.levelParams then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw
                  (CL_CheckError_invalid (CL_Str "incorrect number of universe levels at a family's key"))) (\(xr:unit).
             xdo_jp xr))
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "a family's key is no stored family"))
End

Definition CL_familyKeyCheck_FueledM_def:
  (CL_familyKeyCheck_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (c:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list) =
    case findQ c of
      SOME (CL_ConstantInfo_indInfo cv caps) =>
          (let xdo_jp = (\(xr:unit).
                    CL_FueledM_bind (CL_familyTelescope_FueledM ops env cv caps)
                      (\(ty:CL_Expr).
                         CL_checkSpineAt_FueledM ops env d
                           (CL_Expr_instantiateLevelParams cv.levelParams us ty)
                           ds)) in
           if LENGTH us = LENGTH cv.levelParams then
             xdo_jp ()
           else
             CL_FueledM_bind
               (CL_FueledM_throw
                  (CL_CheckError_invalid (CL_Str "incorrect number of universe levels at a family's key")))
               (\(xr:unit). xdo_jp xr))
    | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "a family's key is no stored family"))
End

(* Lean: ConLeche.familyKeyChecks  Kernel_Inductives_Positivity.lean:131 *)
Definition CL_familyKeyChecks_CheckM_def:
  (CL_familyKeyChecks_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    [] =
    CL_Except_ok () /\
  (CL_familyKeyChecks_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    ((c:CL_Name) :: (cs:CL_Name list)) =
    CL_Except_bind (CL_familyKeyCheck_CheckM ops env findQ d c us ds) (\(xr:unit).
    CL_familyKeyChecks_CheckM ops env findQ d us ds cs)
End

Definition CL_familyKeyChecks_CheckCM_def:
  (CL_familyKeyChecks_CheckCM : CL_CheckerOps -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    [] =
    CL_StateT_pure () /\
  (CL_familyKeyChecks_CheckCM : CL_CheckerOps -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    ((c:CL_Name) :: (cs:CL_Name list)) =
    CL_StateT_bind (CL_familyKeyCheck_CheckCM ops env findQ d c us ds) (\(xr:unit).
    CL_familyKeyChecks_CheckCM ops env findQ d us ds cs)
End

Definition CL_familyKeyChecks_FueledM_def:
  (CL_familyKeyChecks_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    [] =
    CL_FueledM_pure () /\
  (CL_familyKeyChecks_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (d:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    ((c:CL_Name) :: (cs:CL_Name list)) =
    CL_FueledM_bind (CL_familyKeyCheck_FueledM ops env findQ d c us ds)
      (\(xr:unit). CL_familyKeyChecks_FueledM ops env findQ d us ds cs)
End

(* Lean: ConLeche.Expr.nestOcc  Kernel_Inductives_Positivity.lean:254 *)
Definition CL_Expr_nestOcc_def:
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_bvar _) <=>
     F) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_sort _) <=>
     F) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_lit _) <=>
     F) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_fvar i _) <=>
     lo <= i /\ i < hi) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_const n _) <=>
     MEM n names) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_app f a) <=>
     CL_Expr_nestOcc names lo hi f \/ CL_Expr_nestOcc names lo hi a) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_lam ty body) <=>
     CL_Expr_nestOcc names lo hi ty \/ CL_Expr_nestOcc names lo hi body) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_forallE ty body) <=>
     CL_Expr_nestOcc names lo hi ty \/ CL_Expr_nestOcc names lo hi body) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_letE ty vall body) <=>
     (CL_Expr_nestOcc names lo hi ty \/ CL_Expr_nestOcc names lo hi vall) \/
     CL_Expr_nestOcc names lo hi body) /\
  ((CL_Expr_nestOcc : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num) (hi:num)
     (CL_Expr_proj _ _ sub) <=>
     CL_Expr_nestOcc names lo hi sub)
End

(* Lean: ConLeche.instPisWith  Kernel_Inductives_Positivity.lean:272 *)
Definition CL_instPisWith_def:
  (CL_instPisWith : CL_Expr list -> CL_Expr -> CL_Expr option) [] (e:CL_Expr) = SOME e /\
  (CL_instPisWith : CL_Expr list -> CL_Expr -> CL_Expr option) ((a:CL_Expr) :: (ass:CL_Expr list))
    (CL_Expr_forallE _ body) =
    CL_instPisWith ass (CL_Expr_instantiate1 body a 0) /\
  (CL_instPisWith : CL_Expr list -> CL_Expr -> CL_Expr option) (_ :: _) _ = NONE
End

(* Lean: ConLeche.instInhabitedNestKey  Kernel_Inductives_Positivity.lean:286 *)
Definition CL_instInhabitedNestKey_def:
  (CL_instInhabitedNestKey : CL_NestKey) =
    (<| cname := CL_instInhabitedName ; lvls := [] ; ds := [] |> : CL_NestKey)
End

(* Lean: ConLeche.Expr.depth  Kernel_Inductives_Positivity.lean:316 *)
Definition CL_Expr_depth_def:
  (CL_Expr_depth : CL_Expr -> num) (CL_Expr_app f a) = MAX (CL_Expr_depth f) (CL_Expr_depth a) + 1 /\
  (CL_Expr_depth : CL_Expr -> num) (CL_Expr_lam ty body) = MAX (CL_Expr_depth ty) (CL_Expr_depth body) + 1 /\
  (CL_Expr_depth : CL_Expr -> num) (CL_Expr_forallE ty body) =
    MAX (CL_Expr_depth ty) (CL_Expr_depth body) + 1 /\
  (CL_Expr_depth : CL_Expr -> num) (CL_Expr_letE ty v body) =
    MAX (MAX (CL_Expr_depth ty) (CL_Expr_depth v)) (CL_Expr_depth body) + 1 /\
  (CL_Expr_depth : CL_Expr -> num) (CL_Expr_proj _ _ x) = CL_Expr_depth x + 1 /\
  (CL_Expr_depth : CL_Expr -> num) _ = 1
End

(* Lean: ConLeche.whnfWalkFuel  Kernel_Inductives_Positivity.lean:327 *)
Definition CL_whnfWalkFuel_def:
  (CL_whnfWalkFuel : CL_Expr -> num) (e:CL_Expr) = CL_Expr_depth e + CL_fuelSlack
End

(* Lean: ConLeche.Expr.replaceFVars  Kernel_Inductives_Positivity.lean:479 *)
Definition CL_Expr_replaceFVars_def:
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_bvar i) =
    CL_Expr_bvar i /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_fvar i ty) =
    CL_Option_getD (f i) (CL_Expr_fvar i ty) /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_sort u) =
    CL_Expr_sort u /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_const n us) =
    CL_Expr_const n us /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_app a b) =
    CL_Expr_app (CL_Expr_replaceFVars f a) (CL_Expr_replaceFVars f b) /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_replaceFVars f ty) (CL_Expr_replaceFVars f body) /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_replaceFVars f ty) (CL_Expr_replaceFVars f body) /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_letE ty v body) =
    CL_Expr_letE (CL_Expr_replaceFVars f ty) (CL_Expr_replaceFVars f v) (CL_Expr_replaceFVars f body) /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_lit l) =
    CL_Expr_lit l /\
  (CL_Expr_replaceFVars : (num -> CL_Expr option) -> CL_Expr -> CL_Expr) (f:num -> CL_Expr option)
    (CL_Expr_proj s i e) =
    CL_Expr_proj s i (CL_Expr_replaceFVars f e)
End

(* Lean: ConLeche.nestHoleImg  Kernel_Inductives_Positivity.lean:494 *)
Definition CL_nestHoleImg_def:
  (CL_nestHoleImg : CL_NestCtx -> CL_NestHole list -> num -> CL_Expr option) (ctx:CL_NestCtx) [] (i:num) =
    (if ctx.nP <= i /\ i < CL_NestCtx_hiAt ctx 0 then
       SOME
         (CL_Expr_mkAppN
            (CL_Expr_const (CL_List_getD ctx.names (i - ctx.nP) CL_Name_anonymous)
               (MAP CL_Level_param ctx.lps))
            ctx.params)
     else
       NONE) /\
  (CL_nestHoleImg : CL_NestCtx -> CL_NestHole list -> num -> CL_Expr option) (ctx:CL_NestCtx)
    ((h:CL_NestHole) :: (prog:CL_NestHole list))
    (i:num) =
    (if i = CL_NestCtx_hiAt ctx (LENGTH prog) then
       SOME
         (CL_Expr_mkAppN (CL_Expr_const h.key.cname h.key.lvls)
            (MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) x) h.key.ds))
     else
       CL_nestHoleImg ctx prog i)
End

(* Lean: ConLeche.Expr.appHole?  Kernel_Inductives_Positivity.lean:535 *)
Definition CL_Expr_appHoleQ_def:
  (CL_Expr_appHoleQ : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr option)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (e:CL_Expr) =
    case CL_Expr_phAppQ b e n of NONE => NONE | SOME p => f (FST p) (SND p)
End

(* Lean: ConLeche.Expr.replaceApps  Kernel_Inductives_Positivity.lean:540 *)
Definition CL_Expr_replaceApps_def:
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_app a x) =
    CL_Option_getD (CL_Expr_appHoleQ f b n (CL_Expr_app a x))
      (CL_Expr_app (CL_Expr_replaceApps f b n a) (CL_Expr_replaceApps f b n x)) /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_const c us) =
    CL_Option_getD (CL_Expr_appHoleQ f b n (CL_Expr_const c us)) (CL_Expr_const c us) /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_lam t body) =
    CL_Expr_lam (CL_Expr_replaceApps f b n t) (CL_Expr_replaceApps f b n body) /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_forallE t body) =
    CL_Expr_forallE (CL_Expr_replaceApps f b n t) (CL_Expr_replaceApps f b n body) /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_letE t v body) =
    CL_Expr_letE (CL_Expr_replaceApps f b n t) (CL_Expr_replaceApps f b n v)
      (CL_Expr_replaceApps f b n body) /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_proj s i x) =
    CL_Expr_proj s i (CL_Expr_replaceApps f b n x) /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_bvar i) =
    CL_Expr_bvar i /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_fvar i ty) =
    CL_Expr_fvar i ty /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_sort u) =
    CL_Expr_sort u /\
  (CL_Expr_replaceApps : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr)
    (f:CL_Name -> CL_Level list -> CL_Expr option)
    (b:num)
    (n:num)
    (CL_Expr_lit l) =
    CL_Expr_lit l
End

(* Lean: ConLeche.nestCanonCrest  Kernel_Inductives_Positivity.lean:570 *)
Definition CL_nestCanonCrest_def:
  (CL_nestCanonCrest : CL_Name list -> CL_Level list -> num -> CL_Expr -> CL_Expr option)
    (names:CL_Name list)
    (us:CL_Level list)
    (n:num)
    (cty:CL_Expr) =
    OPTION_MAP (\(x:CL_Expr). CL_Expr_replaceApps (CL_nestCanonSub names us n) 0 n x)
      (CL_instPisWith (CL_nestPhs n) cty)
End

(* Lean: ConLeche.nestCrest  Kernel_Inductives_Positivity.lean:583 *)
Definition CL_nestCrest_def:
  (CL_nestCrest : CL_Name list -> CL_Level list -> CL_Expr list -> CL_Expr list -> CL_Expr -> CL_Expr option)
    (names:CL_Name list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (holes:CL_Expr list)
    (cty:CL_Expr) =
    OPTION_MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestKeyMap ds holes) x)
      (CL_nestCanonCrest names us (LENGTH ds) cty)
End

(* Lean: ConLeche.nestInstType  Kernel_Inductives_Positivity.lean:591 *)
Definition CL_nestInstType_CheckM_def:
  (CL_nestInstType_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> num -> CL_NestKey -> (CL_CheckError, num # CL_Expr) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (hi:num)
    (key:CL_NestKey) =
    CL_Except_bind (CL_unwrapOr_CheckM
         (case ctx.findQ key.cname of SOME (CL_ConstantInfo_indInfo cv caps) => SOME (cv, caps) | _ => NONE)
         (CL_CheckError_internal (CL_Str "nested positivity: container vanished"))) (\(xx:CL_ConstantVal # CL_IndCaps).
    let ((cvC:CL_ConstantVal), (capsC:CL_IndCaps)) = xx in
    let xdo_jp = (\(xr:unit).
             CL_Except_bind (CL_familyTelescope_CheckM ops env cvC capsC) (\(tyC:CL_Expr).
             let xdo_jp = (\(xr1:unit).
                      CL_Except_bind (CL_unwrapOr_CheckM
                           (CL_instPisWith key.ds
                              (CL_Expr_instantiateLevelParams cvC.levelParams key.lvls tyC))
                           (CL_CheckError_invalid
                              (CL_Str
                                 "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"))) (\(ty:CL_Expr).
                      CL_Except_bind (CL_unwrapOr_CheckM
                           (case SND (CL_Expr_piBinders ty) of CL_Expr_sort s => SOME s | _ => NONE)
                           (CL_CheckError_invalid
                              (CL_Str
                                 "nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)"))) (\(s:CL_Level).
                      let xdo_jp = (\(xr2:unit).
                               CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison")
                                    (CL_Level_isEquiv s ctx.sort)) (\(r:bool).
                               let xdo_jp = (\(xr3:unit). CL_Except_ok (LENGTH (FST (CL_Expr_piBinders ty)), ty)) in
                               if r then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_invalid
                                         (CL_Str
                                            "nested positivity: mutually inductive types must live in the same universe"))) (\(xr3:unit).
                                 xdo_jp xr3))) in
                      if EXISTS (\(b:CL_Expr). CL_Expr_nestOcc ctx.names ctx.nP hi b)
                           (FST (CL_Expr_piBinders ty)) then
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (CL_Str
                                   "nested positivity: a container's index telescope mentions the block (official: unknown constant)"))) (\(xr2:unit).
                        xdo_jp xr2)
                      else
                        xdo_jp ()))) in
             if IS_SOME (CL_Expr_stripPis (LENGTH key.ds) tyC) then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (CL_Str
                          "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"))) (\(xr1:unit).
               xdo_jp xr1))) in
    if LENGTH key.lvls = LENGTH cvC.levelParams then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (CL_Str
                 "nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)"))) (\(xr:unit).
      xdo_jp xr))
End

Definition CL_nestInstType_CheckCM_def:
  (CL_nestInstType_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> num -> CL_NestKey -> CL_Cached_CState -> (CL_CheckError, (num # CL_Expr) # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (hi:num)
    (key:CL_NestKey) =
    CL_StateT_bind (CL_unwrapOr
         (case ctx.findQ key.cname of SOME (CL_ConstantInfo_indInfo cv caps) => SOME (cv, caps) | _ => NONE)
         (CL_CheckError_internal (CL_Str "nested positivity: container vanished"))) (\(xx:CL_ConstantVal # CL_IndCaps).
    let ((cvC:CL_ConstantVal), (capsC:CL_IndCaps)) = xx in
    let xdo_jp = (\(xr:unit).
             CL_StateT_bind (CL_familyTelescope_CheckCM ops env cvC capsC) (\(tyC:CL_Expr).
             let xdo_jp = (\(xr1:unit).
                      CL_StateT_bind (CL_unwrapOr
                           (CL_instPisWith key.ds
                              (CL_Expr_instantiateLevelParams cvC.levelParams key.lvls tyC))
                           (CL_CheckError_invalid
                              (CL_Str
                                 "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"))) (\(ty:CL_Expr).
                      CL_StateT_bind (CL_unwrapOr
                           (case SND (CL_Expr_piBinders ty) of CL_Expr_sort s => SOME s | _ => NONE)
                           (CL_CheckError_invalid
                              (CL_Str
                                 "nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)"))) (\(s:CL_Level).
                      let xdo_jp = (\(xr2:unit).
                               CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv s ctx.sort)) (\(r:bool).
                               let xdo_jp = (\(xr3:unit). CL_StateT_pure (LENGTH (FST (CL_Expr_piBinders ty)), ty)) in
                               if r then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (CL_Str
                                            "nested positivity: mutually inductive types must live in the same universe"))) (\(xr3:unit).
                                 xdo_jp xr3))) in
                      if EXISTS (\(b:CL_Expr). CL_Expr_nestOcc ctx.names ctx.nP hi b)
                           (FST (CL_Expr_piBinders ty)) then
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "nested positivity: a container's index telescope mentions the block (official: unknown constant)"))) (\(xr2:unit).
                        xdo_jp xr2)
                      else
                        xdo_jp ()))) in
             if IS_SOME (CL_Expr_stripPis (LENGTH key.ds) tyC) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"))) (\(xr1:unit).
               xdo_jp xr1))) in
    if LENGTH key.lvls = LENGTH cvC.levelParams then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str
                 "nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)"))) (\(xr:unit).
      xdo_jp xr))
End

Definition CL_nestInstType_FueledM_def:
  (CL_nestInstType_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> num -> CL_NestKey -> num -> (CL_CheckError, num # CL_Expr) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (hi:num)
    (key:CL_NestKey) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM
         (case ctx.findQ key.cname of SOME (CL_ConstantInfo_indInfo cv caps) => SOME (cv, caps) | _ => NONE)
         (CL_CheckError_internal (CL_Str "nested positivity: container vanished")))
      (\(xx:CL_ConstantVal # CL_IndCaps).
         let ((cvC:CL_ConstantVal), (capsC:CL_IndCaps)) = xx in
         let xdo_jp = (\(xr:unit).
                  CL_FueledM_bind (CL_familyTelescope_FueledM ops env cvC capsC)
                    (\(tyC:CL_Expr).
                       let xdo_jp = (\(xr1:unit).
                                CL_FueledM_bind
                                  (CL_unwrapOr_FueledM
                                     (CL_instPisWith key.ds
                                        (CL_Expr_instantiateLevelParams cvC.levelParams key.lvls tyC))
                                     (CL_CheckError_invalid
                                        (CL_Str
                                           "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)")))
                                  (\(ty:CL_Expr).
                                     CL_FueledM_bind
                                       (CL_unwrapOr_FueledM
                                          (case SND (CL_Expr_piBinders ty) of
                                             CL_Expr_sort s => SOME s
                                           | _ => NONE)
                                          (CL_CheckError_invalid
                                             (CL_Str
                                                "nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)")))
                                       (\(s:CL_Level).
                                          let xdo_jp = (\(xr2:unit).
                                                   CL_FueledM_bind
                                                     (CL_liftFueled_FueledM (CL_Str "level comparison")
                                                        (CL_Level_isEquiv s ctx.sort))
                                                     (\(r:bool).
                                                        let xdo_jp = (\(xr3:unit).
                                                                 CL_FueledM_pure
                                                                   (LENGTH (FST (CL_Expr_piBinders ty)), ty)) in
                                                        if r then
                                                          xdo_jp ()
                                                        else
                                                          CL_FueledM_bind
                                                            (CL_FueledM_throw
                                                               (CL_CheckError_invalid
                                                                  (CL_Str
                                                                     "nested positivity: mutually inductive types must live in the same universe")))
                                                            (\(xr3:unit). xdo_jp xr3))) in
                                          if EXISTS (\(b:CL_Expr). CL_Expr_nestOcc ctx.names ctx.nP hi b)
                                               (FST (CL_Expr_piBinders ty)) then
                                            CL_FueledM_bind
                                              (CL_FueledM_throw
                                                 (CL_CheckError_invalid
                                                    (CL_Str
                                                       "nested positivity: a container's index telescope mentions the block (official: unknown constant)")))
                                              (\(xr2:unit). xdo_jp xr2)
                                          else
                                            xdo_jp ()))) in
                       if IS_SOME (CL_Expr_stripPis (LENGTH key.ds) tyC) then
                         xdo_jp ()
                       else
                         CL_FueledM_bind
                           (CL_FueledM_throw
                              (CL_CheckError_invalid
                                 (CL_Str
                                    "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)")))
                           (\(xr1:unit). xdo_jp xr1))) in
         if LENGTH key.lvls = LENGTH cvC.levelParams then
           xdo_jp ()
         else
           CL_FueledM_bind
             (CL_FueledM_throw
                (CL_CheckError_invalid
                   (CL_Str
                      "nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)")))
             (\(xr:unit). xdo_jp xr))
End

(* Lean: ConLeche.nestFields  Kernel_Inductives_Positivity.lean:644 *)
Definition CL_nestFields_CheckM_def:
  (CL_nestFields_CheckM : (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_CheckError -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) CL_Except)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (base:num)
    (err:CL_CheckError)
    0
    _
    (cur:CL_Expr)
    (st:CL_NestState) =
    CL_Except_ok ([], ([], (cur, st))) /\
  (CL_nestFields_CheckM : (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_CheckError -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) CL_Except)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (base:num)
    (err:CL_CheckError)
    (SUC (nF:num))
    (j:num)
    (cur:CL_Expr)
    (st:CL_NestState) =
    (case cur of
       CL_Expr_forallE a b =>
           CL_Except_bind (rec prog (base + j) 0 a st) (\(xx:CL_NestFieldKind # (CL_Expr # CL_NestState)).
           let ((k:CL_NestFieldKind), ((nd:CL_Expr), (st1:CL_NestState))) = xx in
           CL_Except_bind (CL_nestFields_CheckM rec prog base err nF (j + 1)
                (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0)
                st1) (\(xx1:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))).
           let ((ks:CL_NestFieldKind list), ((nds:CL_Expr list), ((res:CL_Expr), (st2:CL_NestState)))) = xx1 in
           CL_Except_ok (k :: ks, (nd :: nds, (res, st2)))))
     | _ => CL_Except_error err)
End

Definition CL_nestFields_CheckCM_def:
  (CL_nestFields_CheckCM : (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_CheckError -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) # CL_Cached_CState) CL_Except)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (base:num)
    (err:CL_CheckError)
    0
    _
    (cur:CL_Expr)
    (st:CL_NestState) =
    CL_StateT_pure ([], ([], (cur, st))) /\
  (CL_nestFields_CheckCM : (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_CheckError -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) # CL_Cached_CState) CL_Except)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (base:num)
    (err:CL_CheckError)
    (SUC (nF:num))
    (j:num)
    (cur:CL_Expr)
    (st:CL_NestState) =
    (case cur of
       CL_Expr_forallE a b =>
           CL_StateT_bind (rec prog (base + j) 0 a st) (\(xx:CL_NestFieldKind # (CL_Expr # CL_NestState)).
           let ((k:CL_NestFieldKind), ((nd:CL_Expr), (st1:CL_NestState))) = xx in
           CL_StateT_bind (CL_nestFields_CheckCM rec prog base err nF (j + 1)
                (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0)
                st1) (\(xx1:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))).
           let ((ks:CL_NestFieldKind list), ((nds:CL_Expr list), ((res:CL_Expr), (st2:CL_NestState)))) = xx1 in
           CL_StateT_pure (k :: ks, (nd :: nds, (res, st2)))))
     | _ => CL_StateT_throw err)
End

Definition CL_nestFields_FueledM_def:
  (CL_nestFields_FueledM : (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_CheckError -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) CL_Except)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (base:num)
    (err:CL_CheckError)
    0
    _
    (cur:CL_Expr)
    (st:CL_NestState) =
    CL_FueledM_pure ([], ([], (cur, st))) /\
  (CL_nestFields_FueledM : (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_CheckError -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))) CL_Except)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (base:num)
    (err:CL_CheckError)
    (SUC (nF:num))
    (j:num)
    (cur:CL_Expr)
    (st:CL_NestState) =
    (case cur of
       CL_Expr_forallE a b =>
           CL_FueledM_bind (rec prog (base + j) 0 a st)
             (\(xx:CL_NestFieldKind # (CL_Expr # CL_NestState)).
                let ((k:CL_NestFieldKind), ((nd:CL_Expr), (st1:CL_NestState))) = xx in
                CL_FueledM_bind
                  (CL_nestFields_FueledM rec prog base err nF (j + 1)
                     (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0)
                     st1)
                  (\(xx1:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))).
                     let ((ks:CL_NestFieldKind list), ((nds:CL_Expr list), ((res:CL_Expr), (st2:CL_NestState)))) = xx1 in
                     CL_FueledM_pure (k :: ks, (nd :: nds, (res, st2)))))
     | _ => CL_FueledM_throw err)
End

(* Lean: ConLeche.nestCtorNf  Kernel_Inductives_Positivity.lean:663 *)
Definition CL_nestCtorNf_def:
  (CL_nestCtorNf : CL_NestCtx -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_ConstantVal -> CL_Expr list -> CL_Expr -> CL_NestCtorNf)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (cv:CL_ConstantVal)
    (nds:CL_Expr list)
    (cur:CL_Expr) =
    (<| ctor := cv.name ; lvls := us ; ds := MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) x) ds ; ty := CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) (CL_closeTelescope nds hi cur) |> : CL_NestCtorNf)
End

(* Lean: ConLeche.nestCtors  Kernel_Inductives_Positivity.lean:673 *)
Definition CL_nestCtors_CheckM_def:
  (CL_nestCtors_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> (CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestState -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    []
    (st:CL_NestState) =
    CL_Except_ok ([], st) /\
  (CL_nestCtors_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> (CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestState -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    (((cv:CL_ConstantVal), (nF:num)) :: (cs:(CL_ConstantVal # num) list))
    (st:CL_NestState) =
    (let xdo_jp = (\(xr:unit).
              CL_Except_bind (CL_unwrapOr_CheckM
                   (CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams cv.levelParams us cv.type))
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)"))) (\(crest:CL_Expr).
              CL_Except_bind (ops.inferType env hi crest) (\(ty:CL_Expr).
              CL_Except_bind (ops.ensureSort env hi ty) (\(xx:CL_Level).
              CL_Except_bind (CL_nestFields_CheckM (rec crest) prog hi
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)"))
                   nF
                   0
                   crest
                   st) (\(xx1:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))).
              let ((ks:CL_NestFieldKind list), ((nds:CL_Expr list), ((cur:CL_Expr), (st1:CL_NestState)))) = xx1 in
              let xdo_jp = (\(xr1:unit).
                       let xdo_jp = (\(xr2:unit).
                                let st2 = <| keys := st1.keys ;
                                         active := st1.active ;
                                         ctorNfs := SNOC (CL_nestCtorNf ctx prog hi us ds cv nds cur)
                                                    st1.ctorNfs |> in
                                CL_Except_bind (CL_nestCtors_CheckM ctx ops env rec prog hi us ds names holes cs st2) (\(xx2:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
                                let ((os:(CL_NestFieldKind list # CL_Expr) list), (st3:CL_NestState)) = xx2 in
                                CL_Except_ok ((ks, CL_closeTelescope nds hi cur) :: os, st3))) in
                       if CL_nestResHead cur /\
                          EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x)
                            (CL_Expr_getAppArgs cur) then
                         xdo_jp ()
                       else
                         CL_Except_bind (CL_Except_error
                              (CL_CheckError_invalid
                                 [CL_Char_ofNat 110;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 100;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 112;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 118;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 121;
                                  CL_Char_ofNat 58;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 118;
                                  CL_Char_ofNat 97;
                                  CL_Char_ofNat 108;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 100;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 117;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 121;
                                  CL_Char_ofNat 112;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 8212;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 97;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 99;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 117;
                                  CL_Char_ofNat 99;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 39;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 117;
                                  CL_Char_ofNat 108;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 100;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 120;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 109;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 104;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 98;
                                  CL_Char_ofNat 108;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 99;
                                  CL_Char_ofNat 107])) (\(xr2:unit).
                         xdo_jp xr2)) in
              if EXISTS
                   (\(i:num).
                      CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                      CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i)
                   (COUNT_LIST nF) then
                CL_Except_bind (CL_Except_error
                     (CL_CheckError_invalid
                        (CL_Str
                           "nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)"))) (\(xr1:unit).
                xdo_jp xr1)
              else
                xdo_jp ()))))) in
     if CL_Name_nodup cv.levelParams then
       xdo_jp ()
     else
       CL_Except_bind (CL_Except_error
            (CL_CheckError_invalid
               (CL_Str
                  "nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)"))) (\(xr:unit).
       xdo_jp xr))
End

Definition CL_nestCtors_CheckCM_def:
  (CL_nestCtors_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> (CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, ((CL_NestFieldKind list # CL_Expr) list # CL_NestState) # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    []
    (st:CL_NestState) =
    CL_StateT_pure ([], st) /\
  (CL_nestCtors_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> (CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, ((CL_NestFieldKind list # CL_Expr) list # CL_NestState) # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    (((cv:CL_ConstantVal), (nF:num)) :: (cs:(CL_ConstantVal # num) list))
    (st:CL_NestState) =
    (let xdo_jp = (\(xr:unit).
              CL_StateT_bind (CL_unwrapOr
                   (CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams cv.levelParams us cv.type))
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)"))) (\(crest:CL_Expr).
              CL_StateT_bind (ops.inferType env hi crest) (\(ty:CL_Expr).
              CL_StateT_bind (ops.ensureSort env hi ty) (\(xx:CL_Level).
              CL_StateT_bind (CL_nestFields_CheckCM (rec crest) prog hi
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)"))
                   nF
                   0
                   crest
                   st) (\(xx1:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))).
              let ((ks:CL_NestFieldKind list), ((nds:CL_Expr list), ((cur:CL_Expr), (st1:CL_NestState)))) = xx1 in
              let xdo_jp = (\(xr1:unit).
                       let xdo_jp = (\(xr2:unit).
                                let st2 = <| keys := st1.keys ;
                                         active := st1.active ;
                                         ctorNfs := SNOC (CL_nestCtorNf ctx prog hi us ds cv nds cur)
                                                    st1.ctorNfs |> in
                                CL_StateT_bind (CL_nestCtors_CheckCM ctx ops env rec prog hi us ds names holes cs st2) (\(xx2:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
                                let ((os:(CL_NestFieldKind list # CL_Expr) list), (st3:CL_NestState)) = xx2 in
                                CL_StateT_pure ((ks, CL_closeTelescope nds hi cur) :: os, st3))) in
                       if CL_nestResHead cur /\
                          EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x)
                            (CL_Expr_getAppArgs cur) then
                         xdo_jp ()
                       else
                         CL_StateT_bind (CL_StateT_throw
                              (CL_CheckError_invalid
                                 [CL_Char_ofNat 110;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 100;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 112;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 118;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 121;
                                  CL_Char_ofNat 58;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 118;
                                  CL_Char_ofNat 97;
                                  CL_Char_ofNat 108;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 100;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 117;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 121;
                                  CL_Char_ofNat 112;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 8212;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 97;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 99;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 117;
                                  CL_Char_ofNat 99;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 39;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 114;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 117;
                                  CL_Char_ofNat 108;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 100;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 120;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 109;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 105;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 110;
                                  CL_Char_ofNat 115;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 116;
                                  CL_Char_ofNat 104;
                                  CL_Char_ofNat 101;
                                  CL_Char_ofNat 32;
                                  CL_Char_ofNat 98;
                                  CL_Char_ofNat 108;
                                  CL_Char_ofNat 111;
                                  CL_Char_ofNat 99;
                                  CL_Char_ofNat 107])) (\(xr2:unit).
                         xdo_jp xr2)) in
              if EXISTS
                   (\(i:num).
                      CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                      CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i)
                   (COUNT_LIST nF) then
                CL_StateT_bind (CL_StateT_throw
                     (CL_CheckError_invalid
                        (CL_Str
                           "nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)"))) (\(xr1:unit).
                xdo_jp xr1)
              else
                xdo_jp ()))))) in
     if CL_Name_nodup cv.levelParams then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str
                  "nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)"))) (\(xr:unit).
       xdo_jp xr))
End

Definition CL_nestCtors_FueledM_def:
  (CL_nestCtors_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> (CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestState -> num -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    []
    (st:CL_NestState) =
    CL_FueledM_pure ([], st) /\
  (CL_nestCtors_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> (CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> CL_NestState -> num -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    (((cv:CL_ConstantVal), (nF:num)) :: (cs:(CL_ConstantVal # num) list))
    (st:CL_NestState) =
    (let xdo_jp = (\(xr:unit).
              CL_FueledM_bind
                (CL_unwrapOr_FueledM
                   (CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams cv.levelParams us cv.type))
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)")))
                (\(crest:CL_Expr).
                   CL_FueledM_bind (ops.inferType env hi crest)
                     (\(ty:CL_Expr).
                        CL_FueledM_bind (ops.ensureSort env hi ty)
                          (\(xx:CL_Level).
                             CL_FueledM_bind
                               (CL_nestFields_FueledM (rec crest) prog hi
                                  (CL_CheckError_invalid
                                     (CL_Str
                                        "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)"))
                                  nF
                                  0
                                  crest
                                  st)
                               (\(xx1:CL_NestFieldKind list # (CL_Expr list # (CL_Expr # CL_NestState))).
                                  let ((ks:CL_NestFieldKind list), ((nds:CL_Expr list), ((cur:CL_Expr), (st1:CL_NestState)))) = xx1 in
                                  let xdo_jp = (\(xr1:unit).
                                           let xdo_jp = (\(xr2:unit).
                                                    let st2 = <| keys := st1.keys ;
                                                             active := st1.active ;
                                                             ctorNfs := SNOC
                                                                        (CL_nestCtorNf ctx prog hi us ds cv
                                                                           nds
                                                                           cur)
                                                                        st1.ctorNfs |> in
                                                    CL_FueledM_bind
                                                      (CL_nestCtors_FueledM ctx ops env rec prog hi us ds
                                                         names
                                                         holes
                                                         cs
                                                         st2)
                                                      (\(xx2:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
                                                         let ((os:(CL_NestFieldKind list # CL_Expr) list), (st3:CL_NestState)) = xx2 in
                                                         CL_FueledM_pure
                                                           ((ks, CL_closeTelescope nds hi cur) :: os, st3))) in
                                           if CL_nestResHead cur /\
                                              EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x)
                                                (CL_Expr_getAppArgs cur) then
                                             xdo_jp ()
                                           else
                                             CL_FueledM_bind
                                               (CL_FueledM_throw
                                                  (CL_CheckError_invalid
                                                     [CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 112;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 112;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 8212;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 39;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 98;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 107]))
                                               (\(xr2:unit). xdo_jp xr2)) in
                                  if EXISTS
                                       (\(i:num).
                                          CL_List_getD ks i CL_NestFieldKind_ordinary <>
                                            CL_NestFieldKind_ordinary /\
                                          CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i)
                                       (COUNT_LIST nF) then
                                    CL_FueledM_bind
                                      (CL_FueledM_throw
                                         (CL_CheckError_invalid
                                            (CL_Str
                                               "nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)")))
                                      (\(xr1:unit). xdo_jp xr1)
                                  else
                                    xdo_jp ()))))) in
     if CL_Name_nodup cv.levelParams then
       xdo_jp ()
     else
       CL_FueledM_bind
         (CL_FueledM_throw
            (CL_CheckError_invalid
               (CL_Str
                  "nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)")))
         (\(xr:unit). xdo_jp xr))
End

(* Lean: ConLeche.nestGrowGroup  Kernel_Inductives_Positivity.lean:768 *)
Definition CL_nestGrowGroup_CheckM_def:
  (CL_nestGrowGroup_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_Name # CL_Expr) list -> (CL_CheckError, (CL_Name # CL_Expr) list) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    []
    (grp:(CL_Name # CL_Expr) list) =
    CL_Except_ok grp /\
  (CL_nestGrowGroup_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_Name # CL_Expr) list -> (CL_CheckError, (CL_Name # CL_Expr) list) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    ((c:CL_Name) :: (cs:CL_Name list))
    (grp:(CL_Name # CL_Expr) list) =
    CL_Except_bind (CL_nestInstType_CheckM ctx ops env hi (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey)) (\(xx:num # CL_Expr).
    let (_, (cty:CL_Expr)) = xx in CL_nestGrowGroup_CheckM ctx ops env hi us ds cs (grp ++ [(c, cty)]))
End

Definition CL_nestGrowGroup_CheckCM_def:
  (CL_nestGrowGroup_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_Name # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, (CL_Name # CL_Expr) list # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    []
    (grp:(CL_Name # CL_Expr) list) =
    CL_StateT_pure grp /\
  (CL_nestGrowGroup_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_Name # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, (CL_Name # CL_Expr) list # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    ((c:CL_Name) :: (cs:CL_Name list))
    (grp:(CL_Name # CL_Expr) list) =
    CL_StateT_bind (CL_nestInstType_CheckCM ctx ops env hi (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey)) (\(xx:num # CL_Expr).
    let (_, (cty:CL_Expr)) = xx in CL_nestGrowGroup_CheckCM ctx ops env hi us ds cs (grp ++ [(c, cty)]))
End

Definition CL_nestGrowGroup_FueledM_def:
  (CL_nestGrowGroup_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_Name # CL_Expr) list -> num -> (CL_CheckError, (CL_Name # CL_Expr) list) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    []
    (grp:(CL_Name # CL_Expr) list) =
    CL_FueledM_pure grp /\
  (CL_nestGrowGroup_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> (CL_Name # CL_Expr) list -> num -> (CL_CheckError, (CL_Name # CL_Expr) list) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    ((c:CL_Name) :: (cs:CL_Name list))
    (grp:(CL_Name # CL_Expr) list) =
    CL_FueledM_bind
      (CL_nestInstType_FueledM ctx ops env hi (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey))
      (\(xx:num # CL_Expr).
         let (_, (cty:CL_Expr)) = xx in CL_nestGrowGroup_FueledM ctx ops env hi us ds cs (grp ++ [(c, cty)]))
End

(* Lean: ConLeche.nestFrame  Kernel_Inductives_Positivity.lean:786 *)
Definition CL_nestFrame_CheckM_def:
  (CL_nestFrame_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> num -> (CL_Name # CL_Expr) list -> CL_NestState -> (CL_CheckError, CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (grp:(CL_Name # CL_Expr) list)
    (st:CL_NestState) =
    CL_Except_bind (CL_familyKeyChecks_CheckM ops env ctx.findQ hi us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(xr:unit).
    let prog' = REVERSE
            (MAPi
               (\(x:num) (x1:CL_Name # CL_Expr).
                  let ((c:CL_Name), (ty:CL_Expr)) = x1 in
                  (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
               grp) ++
            prog in
    CL_Except_bind (CL_nestGroupCtors_CheckM ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(ctors:(CL_ConstantVal # num) list).
    CL_Except_bind (CL_nestCtors_CheckM ctx ops env (\(x:CL_Expr). rec) prog' (hi + LENGTH grp) us ds
         (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
         (MAPi (\(i:num) (x:CL_Name # CL_Expr). let (_, (ty:CL_Expr)) = x in CL_Expr_fvar (hi + i) ty) grp)
         ctors
         st) (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
    let (_, (st1:CL_NestState)) = xx in CL_Except_ok st1)))
End

Definition CL_nestFrame_CheckCM_def:
  (CL_nestFrame_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> num -> (CL_Name # CL_Expr) list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, CL_NestState # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (grp:(CL_Name # CL_Expr) list)
    (st:CL_NestState) =
    CL_StateT_bind (CL_familyKeyChecks_CheckCM ops env ctx.findQ hi us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(xr:unit).
    let prog' = REVERSE
            (MAPi
               (\(x:num) (x1:CL_Name # CL_Expr).
                  let ((c:CL_Name), (ty:CL_Expr)) = x1 in
                  (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
               grp) ++
            prog in
    CL_StateT_bind (CL_nestGroupCtors ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp)) (\(ctors:(CL_ConstantVal # num) list).
    CL_StateT_bind (CL_nestCtors_CheckCM ctx ops env (\(x:CL_Expr). rec) prog' (hi + LENGTH grp) us ds
         (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
         (MAPi (\(i:num) (x:CL_Name # CL_Expr). let (_, (ty:CL_Expr)) = x in CL_Expr_fvar (hi + i) ty) grp)
         ctors
         st) (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
    let (_, (st1:CL_NestState)) = xx in CL_StateT_pure st1)))
End

Definition CL_nestFrame_FueledM_def:
  (CL_nestFrame_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> num -> (CL_Name # CL_Expr) list -> CL_NestState -> num -> (CL_CheckError, CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (grp:(CL_Name # CL_Expr) list)
    (st:CL_NestState) =
    CL_FueledM_bind
      (CL_familyKeyChecks_FueledM ops env ctx.findQ hi us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp))
      (\(xr:unit).
         let prog' = REVERSE
                 (MAPi
                    (\(x:num) (x1:CL_Name # CL_Expr).
                       let ((c:CL_Name), (ty:CL_Expr)) = x1 in
                       (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
                    grp) ++
                 prog in
         CL_FueledM_bind (CL_nestGroupCtors_FueledM ctx nPc (MAP (\(x:CL_Name # CL_Expr). FST x) grp))
           (\(ctors:(CL_ConstantVal # num) list).
              CL_FueledM_bind
                (CL_nestCtors_FueledM ctx ops env (\(x:CL_Expr). rec) prog' (hi + LENGTH grp) us ds
                   (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                   (MAPi
                      (\(i:num) (x:CL_Name # CL_Expr).
                         let (_, (ty:CL_Expr)) = x in CL_Expr_fvar (hi + i) ty)
                      grp)
                   ctors
                   st)
                (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
                   let (_, (st1:CL_NestState)) = xx in CL_FueledM_pure st1)))
End

(* Lean: ConLeche.nestContNew  Kernel_Inductives_Positivity.lean:816 *)
Definition CL_nestContNew_CheckM_def:
  (CL_nestContNew_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (cty:CL_Expr)
    (st:CL_NestState) =
    let wp = CL_nestWalkStack ctx prog ds in
    CL_Except_bind (CL_nestGrowGroup_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds (CL_nestFrameMates ctx n)
         [(n, cty)]) (\(grp:(CL_Name # CL_Expr) list).
    let act = st.active in
    let st1 = <| keys := st.keys ;
             active := (MAP
                        (\(p:CL_Name # CL_Expr).
                           (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey))
                        grp ++
                        act) ;
             ctorNfs := st.ctorNfs |> in
    CL_Except_bind (CL_nestFrame_CheckM ctx ops env rec wp (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds nPc grp st1) (\(st2:CL_NestState).
    CL_Except_ok
      (CL_NestFieldKind_nested (kb <> 0),
       <| keys := (if EVERY (\(x:CL_Expr). CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds then
                   CL_nestAcceptGroup us ds grp st2.keys
                 else
                   st2.keys) ;
          active := act ;
          ctorNfs := st2.ctorNfs |>)))
End

Definition CL_nestContNew_CheckCM_def:
  (CL_nestContNew_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # CL_NestState) # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (cty:CL_Expr)
    (st:CL_NestState) =
    let wp = CL_nestWalkStack ctx prog ds in
    CL_StateT_bind (CL_nestGrowGroup_CheckCM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds (CL_nestFrameMates ctx n)
         [(n, cty)]) (\(grp:(CL_Name # CL_Expr) list).
    let act = st.active in
    let st1 = <| keys := st.keys ;
             active := (MAP
                        (\(p:CL_Name # CL_Expr).
                           (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey))
                        grp ++
                        act) ;
             ctorNfs := st.ctorNfs |> in
    CL_StateT_bind (CL_nestFrame_CheckCM ctx ops env rec wp (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds nPc grp st1) (\(st2:CL_NestState).
    CL_StateT_pure
      (CL_NestFieldKind_nested (kb <> 0),
       <| keys := (if EVERY (\(x:CL_Expr). CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds then
                   CL_nestAcceptGroup us ds grp st2.keys
                 else
                   st2.keys) ;
          active := act ;
          ctorNfs := st2.ctorNfs |>)))
End

Definition CL_nestContNew_FueledM_def:
  (CL_nestContNew_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (cty:CL_Expr)
    (st:CL_NestState) =
    let wp = CL_nestWalkStack ctx prog ds in
    CL_FueledM_bind
      (CL_nestGrowGroup_FueledM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds (CL_nestFrameMates ctx n)
         [(n, cty)])
      (\(grp:(CL_Name # CL_Expr) list).
         let act = st.active in
         let st1 = <| keys := st.keys ;
                  active := (MAP
                             (\(p:CL_Name # CL_Expr).
                                (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey))
                             grp ++
                             act) ;
                  ctorNfs := st.ctorNfs |> in
         CL_FueledM_bind
           (CL_nestFrame_FueledM ctx ops env rec wp (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds nPc grp st1)
           (\(st2:CL_NestState).
              CL_FueledM_pure
                (CL_NestFieldKind_nested (kb <> 0),
                 <| keys := (if EVERY (\(x:CL_Expr). CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds then
                             CL_nestAcceptGroup us ds grp st2.keys
                           else
                             st2.keys) ;
                    active := act ;
                    ctorNfs := st2.ctorNfs |>)))
End

(* Lean: ConLeche.nestContKey  Kernel_Inductives_Positivity.lean:841 *)
Definition CL_nestContKey_CheckM_def:
  (CL_nestContKey_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (cty:CL_Expr)
    (st:CL_NestState) =
    if MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.active then
      CL_Except_error
        (CL_CheckError_invalid
           (CL_Str
              "nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)"))
    else if EVERY (\(x:CL_Expr). CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds /\
       MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.keys then
      CL_Except_ok (CL_NestFieldKind_nested (kb <> 0), st)
    else
      CL_nestContNew_CheckM ctx ops env rec prog kb n us ds nPc cty st
End

Definition CL_nestContKey_CheckCM_def:
  (CL_nestContKey_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # CL_NestState) # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (cty:CL_Expr)
    (st:CL_NestState) =
    if MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.active then
      CL_StateT_throw
        (CL_CheckError_invalid
           (CL_Str
              "nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)"))
    else if EVERY (\(x:CL_Expr). CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds /\
       MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.keys then
      CL_StateT_pure (CL_NestFieldKind_nested (kb <> 0), st)
    else
      CL_nestContNew_CheckCM ctx ops env rec prog kb n us ds nPc cty st
End

Definition CL_nestContKey_FueledM_def:
  (CL_nestContKey_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num)
    (cty:CL_Expr)
    (st:CL_NestState) =
    if MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.active then
      CL_FueledM_throw
        (CL_CheckError_invalid
           (CL_Str
              "nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)"))
    else if EVERY (\(x:CL_Expr). CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds /\
       MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.keys then
      CL_FueledM_pure (CL_NestFieldKind_nested (kb <> 0), st)
    else
      CL_nestContNew_FueledM ctx ops env rec prog kb n us ds nPc cty st
End

(* Lean: ConLeche.nestCont  Kernel_Inductives_Positivity.lean:863 *)
Definition CL_nestCont_CheckM_def:
  (CL_nestCont_CheckM : CL_NestCtx -> CL_CheckerOps_CheckM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (args:CL_Expr list)
    (st:CL_NestState) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_nestContainer ctx n) CL_nestNonValid) (\(q:num # (CL_ConstantVal # num) list).
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_Except_bind (CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
                                    (<| cname := n ; lvls := us ; ds := TAKE (FST q) args |> : CL_NestKey)) (\(ni:num # CL_Expr).
                               let xdo_jp = (\(xr3:unit).
                                        CL_nestContKey_CheckM ctx ops env rec prog kb n us
                                          (TAKE (FST q) args)
                                          (FST q)
                                          (SND ni)
                                          st) in
                               if LENGTH args = FST q + FST ni then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_invalid
                                         (CL_Str
                                            "nested positivity: type expected (a container instance that is not fully applied)"))) (\(xr3:unit).
                                 xdo_jp xr3))) in
                      if EVERY
                           (\(x:CL_Expr).
                              CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog))
                           (TAKE (FST q) args) then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (CL_Str
                                   "nested positivity: nested inductive datatypes parameters cannot contain local variables"))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if n = CL_quotName then
               CL_Except_bind (CL_Except_error CL_nestNonValid) (\(xr1:unit). xdo_jp xr1)
             else
               xdo_jp ()) in
    if LENGTH args < FST q \/
       ~EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
          (DROP (FST q) args) then
      CL_Except_bind (CL_Except_error CL_nestNonValid) (\(xr:unit). xdo_jp xr)
    else
      xdo_jp ())
End

Definition CL_nestCont_CheckCM_def:
  (CL_nestCont_CheckCM : CL_NestCtx -> CL_CheckerOps -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # CL_NestState) # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (args:CL_Expr list)
    (st:CL_NestState) =
    CL_StateT_bind (CL_unwrapOr (CL_nestContainer ctx n) CL_nestNonValid) (\(q:num # (CL_ConstantVal # num) list).
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_StateT_bind (CL_nestInstType_CheckCM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
                                    (<| cname := n ; lvls := us ; ds := TAKE (FST q) args |> : CL_NestKey)) (\(ni:num # CL_Expr).
                               let xdo_jp = (\(xr3:unit).
                                        CL_nestContKey_CheckCM ctx ops env rec prog kb n us
                                          (TAKE (FST q) args)
                                          (FST q)
                                          (SND ni)
                                          st) in
                               if LENGTH args = FST q + FST ni then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (CL_Str
                                            "nested positivity: type expected (a container instance that is not fully applied)"))) (\(xr3:unit).
                                 xdo_jp xr3))) in
                      if EVERY
                           (\(x:CL_Expr).
                              CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog))
                           (TAKE (FST q) args) then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "nested positivity: nested inductive datatypes parameters cannot contain local variables"))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if n = CL_quotName then
               CL_StateT_bind (CL_StateT_throw CL_nestNonValid) (\(xr1:unit). xdo_jp xr1)
             else
               xdo_jp ()) in
    if LENGTH args < FST q \/
       ~EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
          (DROP (FST q) args) then
      CL_StateT_bind (CL_StateT_throw CL_nestNonValid) (\(xr:unit). xdo_jp xr)
    else
      xdo_jp ())
End

Definition CL_nestCont_FueledM_def:
  (CL_nestCont_FueledM : CL_NestCtx -> CL_CheckerOps_FueledM -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> CL_NestHole list -> num -> CL_Name -> CL_Level list -> CL_Expr list -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # CL_NestState) CL_Except)
    (ctx:CL_NestCtx)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (prog:CL_NestHole list)
    (kb:num)
    (n:CL_Name)
    (us:CL_Level list)
    (args:CL_Expr list)
    (st:CL_NestState) =
    CL_FueledM_bind (CL_unwrapOr_FueledM (CL_nestContainer ctx n) CL_nestNonValid)
      (\(q:num # (CL_ConstantVal # num) list).
         let xdo_jp = (\(xr:unit).
                  let xdo_jp = (\(xr1:unit).
                           let xdo_jp = (\(xr2:unit).
                                    CL_FueledM_bind
                                      (CL_nestInstType_FueledM ctx ops env
                                         (CL_NestCtx_hiAt ctx (LENGTH prog))
                                         (<| cname := n ; lvls := us ; ds := TAKE (FST q) args |> : CL_NestKey))
                                      (\(ni:num # CL_Expr).
                                         let xdo_jp = (\(xr3:unit).
                                                  CL_nestContKey_FueledM ctx ops env rec prog kb n us
                                                    (TAKE (FST q) args)
                                                    (FST q)
                                                    (SND ni)
                                                    st) in
                                         if LENGTH args = FST q + FST ni then
                                           xdo_jp ()
                                         else
                                           CL_FueledM_bind
                                             (CL_FueledM_throw
                                                (CL_CheckError_invalid
                                                   (CL_Str
                                                      "nested positivity: type expected (a container instance that is not fully applied)")))
                                             (\(xr3:unit). xdo_jp xr3))) in
                           if EVERY
                                (\(x:CL_Expr).
                                   CL_Expr_bvarB x = 0 /\
                                   CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog))
                                (TAKE (FST q) args) then
                             xdo_jp ()
                           else
                             CL_FueledM_bind
                               (CL_FueledM_throw
                                  (CL_CheckError_invalid
                                     (CL_Str
                                        "nested positivity: nested inductive datatypes parameters cannot contain local variables")))
                               (\(xr2:unit). xdo_jp xr2)) in
                  if n = CL_quotName then
                    CL_FueledM_bind (CL_FueledM_throw CL_nestNonValid) (\(xr1:unit). xdo_jp xr1)
                  else
                    xdo_jp ()) in
         if LENGTH args < FST q \/
            ~EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
               (DROP (FST q) args) then
           CL_FueledM_bind (CL_FueledM_throw CL_nestNonValid) (\(xr:unit). xdo_jp xr)
         else
           xdo_jp ())
End

(* Lean: ConLeche.nestPos  Kernel_Inductives_Positivity.lean:899 *)
Definition CL_nestPos_CheckM_def:
  (CL_nestPos_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    0
    _
    _
    _
    _
    _ =
    CL_Except_error (CL_CheckError_notImplemented (CL_Str "nested positivity: fuel")) /\
  (CL_nestPos_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (SUC (fuel:num))
    (prog:CL_NestHole list)
    (dep:num)
    (kb:num)
    (e:CL_Expr)
    (st:CL_NestState) =
    (let hi = CL_NestCtx_hiAt ctx (LENGTH prog) in
     CL_Except_bind (ops.whnf env dep e) (\(w:CL_Expr).
     if ~CL_Expr_nestOcc ctx.names ctx.nP hi w then
       CL_Except_ok
         (CL_NestFieldKind_ordinary, (if CL_Expr_nestOcc ctx.names ctx.nP hi e then w else e, st))
     else
       case w of
         CL_Expr_forallE a b =>
             (let xdo_jp = (\(xr:unit).
                       CL_Except_bind (CL_nestPos_CheckM ops env ctx fuel prog (dep + 1) (kb + 1)
                            (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)
                            st) (\(xx:CL_NestFieldKind # (CL_Expr # CL_NestState)).
                       let ((k:CL_NestFieldKind), ((nb:CL_Expr), (st1:CL_NestState))) = xx in
                       CL_Except_ok (k, (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0), st1)))) in
              if CL_Expr_nestOcc ctx.names ctx.nP hi a then
                CL_Except_bind (CL_Except_error
                     (CL_CheckError_invalid
                        (CL_Str "nested positivity: non positive occurrence of the datatypes being declared"))) (\(xr:unit).
                xdo_jp xr)
              else
                xdo_jp ())
       | _ =>
             (let args = CL_Expr_getAppArgs w in
              case CL_Expr_getAppFn w of
                CL_Expr_fvar i _ =>
                    (case CL_nestHoleAt ctx prog i of
                       SOME (h:CL_NestHole) =>
                           (if EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x) args /\
                               LENGTH args = h.nIdx then
                              CL_Except_ok
                                (if i < CL_NestCtx_hiAt ctx 0 then
                                   if kb = 0 then
                                     CL_NestFieldKind_recursive (i - ctx.nP)
                                   else
                                     CL_NestFieldKind_reflexive (i - ctx.nP)
                                 else
                                   CL_NestFieldKind_inProgress,
                                 (w, st))
                            else
                              CL_Except_error CL_nestNonValid)
                     | NONE => CL_Except_error CL_nestNonValid)
              | CL_Expr_const n us =>
                    (let xdo_jp = (\(xr:unit).
                              CL_Except_bind (CL_nestCont_CheckM ctx ops env (CL_nestPos_CheckM ops env ctx fuel) prog kb
                                   n
                                   us
                                   args
                                   st) (\(xx:CL_NestFieldKind # CL_NestState).
                              let ((k:CL_NestFieldKind), (st1:CL_NestState)) = xx in
                              CL_Except_ok (k, (w, st1)))) in
                     if MEM n ctx.names then
                       CL_Except_bind (CL_Except_error CL_nestNonValid) (\(xr:unit). xdo_jp xr)
                     else
                       xdo_jp ())
              | _ => CL_Except_error CL_nestNonValid)))
End

Definition CL_nestPos_CheckCM_def:
  (CL_nestPos_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    0
    _
    _
    _
    _
    _ =
    CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "nested positivity: fuel")) /\
  (CL_nestPos_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (SUC (fuel:num))
    (prog:CL_NestHole list)
    (dep:num)
    (kb:num)
    (e:CL_Expr)
    (st:CL_NestState) =
    (let hi = CL_NestCtx_hiAt ctx (LENGTH prog) in
     CL_StateT_bind (ops.whnf env dep e) (\(w:CL_Expr).
     if ~CL_Expr_nestOcc ctx.names ctx.nP hi w then
       CL_StateT_pure
         (CL_NestFieldKind_ordinary, (if CL_Expr_nestOcc ctx.names ctx.nP hi e then w else e, st))
     else
       case w of
         CL_Expr_forallE a b =>
             (let xdo_jp = (\(xr:unit).
                       CL_StateT_bind (CL_nestPos_CheckCM ops env ctx fuel prog (dep + 1) (kb + 1)
                            (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)
                            st) (\(xx:CL_NestFieldKind # (CL_Expr # CL_NestState)).
                       let ((k:CL_NestFieldKind), ((nb:CL_Expr), (st1:CL_NestState))) = xx in
                       CL_StateT_pure (k, (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0), st1)))) in
              if CL_Expr_nestOcc ctx.names ctx.nP hi a then
                CL_StateT_bind (CL_StateT_throw
                     (CL_CheckError_invalid
                        (CL_Str "nested positivity: non positive occurrence of the datatypes being declared"))) (\(xr:unit).
                xdo_jp xr)
              else
                xdo_jp ())
       | _ =>
             (let args = CL_Expr_getAppArgs w in
              case CL_Expr_getAppFn w of
                CL_Expr_fvar i _ =>
                    (case CL_nestHoleAt ctx prog i of
                       SOME (h:CL_NestHole) =>
                           (if EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x) args /\
                               LENGTH args = h.nIdx then
                              CL_StateT_pure
                                (if i < CL_NestCtx_hiAt ctx 0 then
                                   if kb = 0 then
                                     CL_NestFieldKind_recursive (i - ctx.nP)
                                   else
                                     CL_NestFieldKind_reflexive (i - ctx.nP)
                                 else
                                   CL_NestFieldKind_inProgress,
                                 (w, st))
                            else
                              CL_StateT_throw CL_nestNonValid)
                     | NONE => CL_StateT_throw CL_nestNonValid)
              | CL_Expr_const n us =>
                    (let xdo_jp = (\(xr:unit).
                              CL_StateT_bind (CL_nestCont_CheckCM ctx ops env (CL_nestPos_CheckCM ops env ctx fuel) prog
                                   kb
                                   n
                                   us
                                   args
                                   st) (\(xx:CL_NestFieldKind # CL_NestState).
                              let ((k:CL_NestFieldKind), (st1:CL_NestState)) = xx in
                              CL_StateT_pure (k, (w, st1)))) in
                     if MEM n ctx.names then
                       CL_StateT_bind (CL_StateT_throw CL_nestNonValid) (\(xr:unit). xdo_jp xr)
                     else
                       xdo_jp ())
              | _ => CL_StateT_throw CL_nestNonValid)))
End

Definition CL_nestPos_FueledM_def:
  (CL_nestPos_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    0
    _
    _
    _
    _
    _ =
    CL_FueledM_throw (CL_CheckError_notImplemented (CL_Str "nested positivity: fuel")) /\
  (CL_nestPos_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (SUC (fuel:num))
    (prog:CL_NestHole list)
    (dep:num)
    (kb:num)
    (e:CL_Expr)
    (st:CL_NestState) =
    (let hi = CL_NestCtx_hiAt ctx (LENGTH prog) in
     CL_FueledM_bind (ops.whnf env dep e)
       (\(w:CL_Expr).
          if ~CL_Expr_nestOcc ctx.names ctx.nP hi w then
            CL_FueledM_pure
              (CL_NestFieldKind_ordinary, (if CL_Expr_nestOcc ctx.names ctx.nP hi e then w else e, st))
          else
            case w of
              CL_Expr_forallE a b =>
                  (let xdo_jp = (\(xr:unit).
                            CL_FueledM_bind
                              (CL_nestPos_FueledM ops env ctx fuel prog (dep + 1) (kb + 1)
                                 (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)
                                 st)
                              (\(xx:CL_NestFieldKind # (CL_Expr # CL_NestState)).
                                 let ((k:CL_NestFieldKind), ((nb:CL_Expr), (st1:CL_NestState))) = xx in
                                 CL_FueledM_pure (k, (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0), st1)))) in
                   if CL_Expr_nestOcc ctx.names ctx.nP hi a then
                     CL_FueledM_bind
                       (CL_FueledM_throw
                          (CL_CheckError_invalid
                             (CL_Str
                                "nested positivity: non positive occurrence of the datatypes being declared")))
                       (\(xr:unit). xdo_jp xr)
                   else
                     xdo_jp ())
            | _ =>
                  (let args = CL_Expr_getAppArgs w in
                   case CL_Expr_getAppFn w of
                     CL_Expr_fvar i _ =>
                         (case CL_nestHoleAt ctx prog i of
                            SOME (h:CL_NestHole) =>
                                (if EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x) args /\
                                    LENGTH args = h.nIdx then
                                   CL_FueledM_pure
                                     (if i < CL_NestCtx_hiAt ctx 0 then
                                        if kb = 0 then
                                          CL_NestFieldKind_recursive (i - ctx.nP)
                                        else
                                          CL_NestFieldKind_reflexive (i - ctx.nP)
                                      else
                                        CL_NestFieldKind_inProgress,
                                      (w, st))
                                 else
                                   CL_FueledM_throw CL_nestNonValid)
                          | NONE => CL_FueledM_throw CL_nestNonValid)
                   | CL_Expr_const n us =>
                         (let xdo_jp = (\(xr:unit).
                                   CL_FueledM_bind
                                     (CL_nestCont_FueledM ctx ops env (CL_nestPos_FueledM ops env ctx fuel)
                                        prog
                                        kb
                                        n
                                        us
                                        args
                                        st)
                                     (\(xx:CL_NestFieldKind # CL_NestState).
                                        let ((k:CL_NestFieldKind), (st1:CL_NestState)) = xx in
                                        CL_FueledM_pure (k, (w, st1)))) in
                          if MEM n ctx.names then
                            CL_FueledM_bind (CL_FueledM_throw CL_nestNonValid) (\(xr:unit). xdo_jp xr)
                          else
                            xdo_jp ())
                   | _ => CL_FueledM_throw CL_nestNonValid)))
End

(* Lean: ConLeche.nestHoles  Kernel_Inductives_Positivity.lean:954 *)
Definition CL_nestHoles_def:
  (CL_nestHoles : CL_NestCtx -> CL_Expr list option) (ctx:CL_NestCtx) =
    CL_List_mapM_opt
      (\(mm:num).
         case oEL mm ctx.formers of
           SOME (cv:CL_ConstantVal) =>
               OPTION_MAP (\(x:CL_Expr). CL_Expr_fvar (ctx.nP + mm) x) (CL_instPisWith ctx.params cv.type)
         | NONE => NONE)
      (COUNT_LIST (LENGTH ctx.names))
End

(* Lean: ConLeche.nestRootCanon  Kernel_Inductives_Positivity.lean:965 *)
Definition CL_nestRootCanon_def:
  (CL_nestRootCanon : CL_NestCtx -> CL_ConstantVal -> CL_Expr option) (ctx:CL_NestCtx) (cv:CL_ConstantVal) =
    CL_nestCanonCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.nP
      (CL_Expr_instantiateLevelParams cv.levelParams (MAP CL_Level_param ctx.lps) cv.type)
End

(* Lean: ConLeche.Expr.piDomsOcc  Kernel_Inductives_Positivity.lean:998 *)
Definition CL_Expr_piDomsOcc_def:
  ((CL_Expr_piDomsOcc : CL_Name list -> num -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num)
     (hi:num)
     0
     _ <=>
     F) /\
  ((CL_Expr_piDomsOcc : CL_Name list -> num -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num)
     (hi:num)
     (SUC (n:num))
     (CL_Expr_forallE d b) <=>
     CL_Expr_nestOcc names lo hi d \/ CL_Expr_piDomsOcc names lo hi n b) /\
  ((CL_Expr_piDomsOcc : CL_Name list -> num -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num)
     (hi:num)
     (SUC _)
     _ <=>
     F)
End

(* Lean: ConLeche.nestUniformOk  Kernel_Inductives_Positivity.lean:1005 *)
Definition CL_nestUniformOk_def:
  (CL_nestUniformOk : CL_NestCtx -> CL_ConstantVal -> bool) (ctx:CL_NestCtx) (cv:CL_ConstantVal) <=>
    ~CL_Expr_piDomsOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) ctx.nP cv.type /\
    (case CL_nestRootCanon ctx cv of
       SOME (crest:CL_Expr) => ~CL_Expr_nestOcc ctx.names 0 0 crest
     | NONE => F)
End

(* Lean: ConLeche.nestUniform  Kernel_Inductives_Positivity.lean:1016 *)
Definition CL_nestUniform_CheckM_def:
  (CL_nestUniform_CheckM : CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_CheckError, unit) CL_Except)
    (ctx:CL_NestCtx)
    (ctorss:(CL_ConstantVal # num) list list) =
    case CL_List_findSomeQ (\(x:(CL_ConstantVal # num) list). FIND (\(x1:CL_ConstantVal # num). ~CL_nestUniformOk ctx (FST x1)) x) ctorss of
      SOME (c:CL_ConstantVal # num) =>
          CL_Except_error
            (CL_CheckError_invalid
               (I (CL_Str "invalid occurrence of a datatype being declared in the type of ") ++
                  CL_Name_render (FST c).name ++
                  I
                    (CL_Str
                       ": it must be applied to the parameters and universe levels of the mutual declaration")))
    | NONE => CL_Except_ok ()
End

Definition CL_nestUniform_CheckCM_def:
  (CL_nestUniform_CheckCM : CL_NestCtx -> (CL_ConstantVal # num) list list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ctorss:(CL_ConstantVal # num) list list) =
    case CL_List_findSomeQ (\(x:(CL_ConstantVal # num) list). FIND (\(x1:CL_ConstantVal # num). ~CL_nestUniformOk ctx (FST x1)) x) ctorss of
      SOME (c:CL_ConstantVal # num) =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (I (CL_Str "invalid occurrence of a datatype being declared in the type of ") ++
                  CL_Name_render (FST c).name ++
                  I
                    (CL_Str
                       ": it must be applied to the parameters and universe levels of the mutual declaration")))
    | NONE => CL_StateT_pure ()
End

Definition CL_nestUniform_FueledM_def:
  (CL_nestUniform_FueledM : CL_NestCtx -> (CL_ConstantVal # num) list list -> num -> (CL_CheckError, unit) CL_Except)
    (ctx:CL_NestCtx)
    (ctorss:(CL_ConstantVal # num) list list) =
    case CL_List_findSomeQ (\(x:(CL_ConstantVal # num) list). FIND (\(x1:CL_ConstantVal # num). ~CL_nestUniformOk ctx (FST x1)) x) ctorss of
      SOME (c:CL_ConstantVal # num) =>
          CL_FueledM_throw
            (CL_CheckError_invalid
               (I (CL_Str "invalid occurrence of a datatype being declared in the type of ") ++
                  CL_Name_render (FST c).name ++
                  I
                    (CL_Str
                       ": it must be applied to the parameters and universe levels of the mutual declaration")))
    | NONE => CL_FueledM_pure ()
End

(* Lean: ConLeche.nestRoot  Kernel_Inductives_Positivity.lean:1040 *)
Definition CL_nestRoot_CheckM_def:
  (CL_nestRoot_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_Expr list -> (CL_ConstantVal # num) list list -> CL_NestState -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list list # CL_NestState) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    []
    (st:CL_NestState) =
    CL_Except_ok ([], st) /\
  (CL_nestRoot_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_Expr list -> (CL_ConstantVal # num) list list -> CL_NestState -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list list # CL_NestState) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    (st:CL_NestState) =
    CL_Except_bind (CL_nestCtors_CheckM ctx ops env
         (\(crest:CL_Expr). CL_nestPos_CheckM ops env ctx (CL_whnfWalkFuel crest))
         []
         (CL_NestCtx_hiAt ctx 0)
         (MAP CL_Level_param ctx.lps)
         ctx.params
         ctx.names
         holes
         cs
         st) (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
    let ((oo:(CL_NestFieldKind list # CL_Expr) list), (st1:CL_NestState)) = xx in
    CL_Except_bind (CL_nestRoot_CheckM ops env ctx holes css st1) (\(xx1:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
    let ((os:(CL_NestFieldKind list # CL_Expr) list list), (st2:CL_NestState)) = xx1 in
    CL_Except_ok (oo :: os, st2)))
End

Definition CL_nestRoot_CheckCM_def:
  (CL_nestRoot_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> CL_Expr list -> (CL_ConstantVal # num) list list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, ((CL_NestFieldKind list # CL_Expr) list list # CL_NestState) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    []
    (st:CL_NestState) =
    CL_StateT_pure ([], st) /\
  (CL_nestRoot_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> CL_Expr list -> (CL_ConstantVal # num) list list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, ((CL_NestFieldKind list # CL_Expr) list list # CL_NestState) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    (st:CL_NestState) =
    CL_StateT_bind (CL_nestCtors_CheckCM ctx ops env
         (\(crest:CL_Expr). CL_nestPos_CheckCM ops env ctx (CL_whnfWalkFuel crest))
         []
         (CL_NestCtx_hiAt ctx 0)
         (MAP CL_Level_param ctx.lps)
         ctx.params
         ctx.names
         holes
         cs
         st) (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
    let ((oo:(CL_NestFieldKind list # CL_Expr) list), (st1:CL_NestState)) = xx in
    CL_StateT_bind (CL_nestRoot_CheckCM ops env ctx holes css st1) (\(xx1:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
    let ((os:(CL_NestFieldKind list # CL_Expr) list list), (st2:CL_NestState)) = xx1 in
    CL_StateT_pure (oo :: os, st2)))
End

Definition CL_nestRoot_FueledM_def:
  (CL_nestRoot_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> CL_Expr list -> (CL_ConstantVal # num) list list -> CL_NestState -> num -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list list # CL_NestState) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    []
    (st:CL_NestState) =
    CL_FueledM_pure ([], st) /\
  (CL_nestRoot_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> CL_Expr list -> (CL_ConstantVal # num) list list -> CL_NestState -> num -> (CL_CheckError, (CL_NestFieldKind list # CL_Expr) list list # CL_NestState) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    (st:CL_NestState) =
    CL_FueledM_bind
      (CL_nestCtors_FueledM ctx ops env
         (\(crest:CL_Expr). CL_nestPos_FueledM ops env ctx (CL_whnfWalkFuel crest))
         []
         (CL_NestCtx_hiAt ctx 0)
         (MAP CL_Level_param ctx.lps)
         ctx.params
         ctx.names
         holes
         cs
         st)
      (\(xx:(CL_NestFieldKind list # CL_Expr) list # CL_NestState).
         let ((oo:(CL_NestFieldKind list # CL_Expr) list), (st1:CL_NestState)) = xx in
         CL_FueledM_bind (CL_nestRoot_FueledM ops env ctx holes css st1)
           (\(xx1:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
              let ((os:(CL_NestFieldKind list # CL_Expr) list list), (st2:CL_NestState)) = xx1 in
              CL_FueledM_pure (oo :: os, st2)))
End

(* Lean: ConLeche.nestSeedOf  Kernel_Inductives_Positivity.lean:1085 *)
Definition CL_nestSeedOf_def:
  (CL_nestSeedOf : CL_NestCtx -> CL_Expr list -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_NestKey # num)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    (II:CL_Name)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (nPc:num) =
    ((<| cname := II ; lvls := us ; ds := MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestKeyMap ctx.params holes) (CL_Expr_replaceApps (CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP) 0 ctx.nP x)) ds |> : CL_NestKey),
     nPc)
End

(* Lean: ConLeche.nestSeeds  Kernel_Inductives_Positivity.lean:1095 *)
Definition CL_nestSeeds_CheckM_def:
  (CL_nestSeeds_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_NestKey # num) list -> CL_NestState -> (CL_CheckError, CL_NestState) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    []
    (st:CL_NestState) =
    CL_Except_ok st /\
  (CL_nestSeeds_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_NestKey # num) list -> CL_NestState -> (CL_CheckError, CL_NestState) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (((key:CL_NestKey), (nPc:num)) :: (ks:(CL_NestKey # num) list))
    (st:CL_NestState) =
    (let FF = FOLDL (\(a:num) (d:CL_Expr). MAX a (CL_whnfWalkFuel d)) CL_fuelSlack key.ds in
     CL_Except_bind (CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx 0) key) (\(xx:num # CL_Expr).
     let (_, (cty:CL_Expr)) = xx in
     CL_Except_bind (CL_nestContKey_CheckM ctx ops env (CL_nestPos_CheckM ops env ctx FF) [] 0 key.cname key.lvls key.ds
          nPc
          cty
          st) (\(xx1:CL_NestFieldKind # CL_NestState).
     let (_, (st1:CL_NestState)) = xx1 in CL_nestSeeds_CheckM ops env ctx ks st1)))
End

Definition CL_nestSeeds_CheckCM_def:
  (CL_nestSeeds_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> (CL_NestKey # num) list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, CL_NestState # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    []
    (st:CL_NestState) =
    CL_StateT_pure st /\
  (CL_nestSeeds_CheckCM : CL_CheckerOps -> CL_Env -> CL_NestCtx -> (CL_NestKey # num) list -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, CL_NestState # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (((key:CL_NestKey), (nPc:num)) :: (ks:(CL_NestKey # num) list))
    (st:CL_NestState) =
    (let FF = FOLDL (\(a:num) (d:CL_Expr). MAX a (CL_whnfWalkFuel d)) CL_fuelSlack key.ds in
     CL_StateT_bind (CL_nestInstType_CheckCM ctx ops env (CL_NestCtx_hiAt ctx 0) key) (\(xx:num # CL_Expr).
     let (_, (cty:CL_Expr)) = xx in
     CL_StateT_bind (CL_nestContKey_CheckCM ctx ops env (CL_nestPos_CheckCM ops env ctx FF) [] 0 key.cname key.lvls key.ds
          nPc
          cty
          st) (\(xx1:CL_NestFieldKind # CL_NestState).
     let (_, (st1:CL_NestState)) = xx1 in CL_nestSeeds_CheckCM ops env ctx ks st1)))
End

Definition CL_nestSeeds_FueledM_def:
  (CL_nestSeeds_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> (CL_NestKey # num) list -> CL_NestState -> num -> (CL_CheckError, CL_NestState) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    []
    (st:CL_NestState) =
    CL_FueledM_pure st /\
  (CL_nestSeeds_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_NestCtx -> (CL_NestKey # num) list -> CL_NestState -> num -> (CL_CheckError, CL_NestState) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (((key:CL_NestKey), (nPc:num)) :: (ks:(CL_NestKey # num) list))
    (st:CL_NestState) =
    (let FF = FOLDL (\(a:num) (d:CL_Expr). MAX a (CL_whnfWalkFuel d)) CL_fuelSlack key.ds in
     CL_FueledM_bind (CL_nestInstType_FueledM ctx ops env (CL_NestCtx_hiAt ctx 0) key)
       (\(xx:num # CL_Expr).
          let (_, (cty:CL_Expr)) = xx in
          CL_FueledM_bind
            (CL_nestContKey_FueledM ctx ops env (CL_nestPos_FueledM ops env ctx FF) [] 0 key.cname key.lvls
               key.ds
               nPc
               cty
               st)
            (\(xx1:CL_NestFieldKind # CL_NestState).
               let (_, (st1:CL_NestState)) = xx1 in CL_nestSeeds_FueledM ops env ctx ks st1)))
End
