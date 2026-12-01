Theory CL3_Kernel_Inductives_StructInstall_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkStructDomsAt  Kernel_Inductives_StructInstall.lean:30 *)
Definition CL_checkStructDomsAt_CheckM_def:
  (CL_checkStructDomsAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    0 =
    CL_Except_ok () /\
  (CL_checkStructDomsAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    (SUC (j:num)) =
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j fvs) (CL_CheckError_internal (CL_Str "direct structure: domain index"))) (\(a:CL_Expr).
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j doms) (CL_CheckError_internal (CL_Str "direct structure: domain index"))) (\(b:CL_Expr).
    CL_Except_bind (ops.isDefEq env (off + j) (CL_Expr_fvarTypeD a) b) (\(r:bool).
    let xdo_jp = (\(xr:unit). CL_checkStructDomsAt_CheckM ops env off fvs doms j) in
    if r then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_notImplemented (CL_Str "direct structure: binder domain mismatch"))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_checkStructDomsAt_CheckCM_def:
  (CL_checkStructDomsAt_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    0 =
    CL_StateT_pure () /\
  (CL_checkStructDomsAt_CheckCM : CL_CheckerOps -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    (SUC (j:num)) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "direct structure: domain index"))) (\(a:CL_Expr).
    CL_StateT_bind (CL_unwrapOr (oEL j doms) (CL_CheckError_internal (CL_Str "direct structure: domain index"))) (\(b:CL_Expr).
    CL_StateT_bind (ops.isDefEq env (off + j) (CL_Expr_fvarTypeD a) b) (\(r:bool).
    let xdo_jp = (\(xr:unit). CL_checkStructDomsAt_CheckCM ops env off fvs doms j) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "direct structure: binder domain mismatch"))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_checkStructDomsAt_FueledM_def:
  (CL_checkStructDomsAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    0 =
    CL_FueledM_pure () /\
  (CL_checkStructDomsAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (off:num)
    (fvs:CL_Expr list)
    (doms:CL_Expr list)
    (SUC (j:num)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (oEL j fvs) (CL_CheckError_internal (CL_Str "direct structure: domain index")))
      (\(a:CL_Expr).
         CL_FueledM_bind
           (CL_unwrapOr_FueledM (oEL j doms)
              (CL_CheckError_internal (CL_Str "direct structure: domain index")))
           (\(b:CL_Expr).
              CL_FueledM_bind (ops.isDefEq env (off + j) (CL_Expr_fvarTypeD a) b)
                (\(r:bool).
                   let xdo_jp = (\(xr:unit). CL_checkStructDomsAt_FueledM ops env off fvs doms j) in
                   if r then
                     xdo_jp ()
                   else
                     CL_FueledM_bind
                       (CL_FueledM_throw
                          (CL_CheckError_notImplemented (CL_Str "direct structure: binder domain mismatch")))
                       (\(xr:unit). xdo_jp xr))))
End

(* Lean: ConLeche.checkStructProjTable  Kernel_Inductives_StructInstall.lean:51 *)
Definition CL_checkStructProjTable_CheckM_def:
  (CL_checkStructProjTable_CheckM : CL_ProjTable -> CL_Env -> (CL_CheckError, unit) CL_Except)
    (t:CL_ProjTable)
    (env:CL_Env) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      if IS_NONE (CL_Env_findTableQ env t.structName) then
                        CL_Except_ok ()
                      else
                        CL_Except_error (CL_CheckError_invalid (CL_Str "projection table taken"))) in
             if IS_SOME (CL_Env_findQ env t.structName) then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_internal
                       (CL_Str "direct structure: projection table before its structure"))) (\(xr1:unit).
               xdo_jp xr1)) in
    if LENGTH t.bodies = t.numFields /\
       EVERY
         (\(b:CL_Expr).
            ((~CL_Expr_hasFvar b /\ CL_Expr_allLevelParamsDefined t.levelParams b) /\
             CL_Expr_constsResolve env b) /\
            CL_Expr_looseBVarsBounded (t.numParams + 1) b)
         t.bodies then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_internal (CL_Str "direct structure: projection body scoping"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_checkStructProjTable_CheckCM_def:
  (CL_checkStructProjTable_CheckCM : CL_ProjTable -> CL_Env -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (t:CL_ProjTable)
    (env:CL_Env) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      if IS_NONE (CL_Env_findTableQ env t.structName) then
                        CL_StateT_pure ()
                      else
                        CL_StateT_throw (CL_CheckError_invalid (CL_Str "projection table taken"))) in
             if IS_SOME (CL_Env_findQ env t.structName) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_internal
                       (CL_Str "direct structure: projection table before its structure"))) (\(xr1:unit).
               xdo_jp xr1)) in
    if LENGTH t.bodies = t.numFields /\
       EVERY
         (\(b:CL_Expr).
            ((~CL_Expr_hasFvar b /\ CL_Expr_allLevelParamsDefined t.levelParams b) /\
             CL_Expr_constsResolve env b) /\
            CL_Expr_looseBVarsBounded (t.numParams + 1) b)
         t.bodies then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_internal (CL_Str "direct structure: projection body scoping"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_checkStructProjTable_FueledM_def:
  (CL_checkStructProjTable_FueledM : CL_ProjTable -> CL_Env -> num -> (CL_CheckError, unit) CL_Except)
    (t:CL_ProjTable)
    (env:CL_Env) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      if IS_NONE (CL_Env_findTableQ env t.structName) then
                        CL_FueledM_pure ()
                      else
                        CL_FueledM_throw (CL_CheckError_invalid (CL_Str "projection table taken"))) in
             if IS_SOME (CL_Env_findQ env t.structName) then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_internal
                       (CL_Str "direct structure: projection table before its structure")))
                 (\(xr1:unit). xdo_jp xr1)) in
    if LENGTH t.bodies = t.numFields /\
       EVERY
         (\(b:CL_Expr).
            ((~CL_Expr_hasFvar b /\ CL_Expr_allLevelParamsDefined t.levelParams b) /\
             CL_Expr_constsResolve env b) /\
            CL_Expr_looseBVarsBounded (t.numParams + 1) b)
         t.bodies then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw (CL_CheckError_internal (CL_Str "direct structure: projection body scoping")))
        (\(xr:unit). xdo_jp xr)
End
