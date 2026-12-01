Theory CL3_Kernel_Inductives_SumInstall_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Core CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_StructParts CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_ExprOps_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_StructInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkStructFieldSortsI  Kernel_Inductives_SumInstall.lean:41 *)
Definition CL_checkStructFieldSortsI_CheckM_def:
  (CL_checkStructFieldSortsI_CheckM : CL_CheckerOps_CheckM -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    0 =
    CL_Except_ok () /\
  (CL_checkStructFieldSortsI_CheckM : CL_CheckerOps_CheckM -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    (SUC (j:num)) =
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j fvs) (CL_CheckError_internal (CL_Str "direct sum: field index"))) (\(fv:CL_Expr).
    CL_Except_bind (ops.inferType env (nP + j) (CL_Expr_fvarTypeD fv)) (\(ty:CL_Expr).
    CL_Except_bind (ops.ensureSort env (nP + j) ty) (\(u:CL_Level).
    let xdo_jp = (\(xr:unit). CL_checkStructFieldSortsI_CheckM ops env isProp large s nP fvs idxArgs j) in
    if ~isProp then
      CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_leq u s)) (\(r:bool).
      if r then
        xdo_jp ()
      else
        CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "direct sum: field universe too large"))) (\(xr:unit).
        xdo_jp xr))
    else if large then
      if CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs then
        xdo_jp ()
      else
        CL_Except_bind (CL_Except_error
             (CL_CheckError_invalid
                (CL_Str "direct sum: large eliminator with a non-propositional field outside the indices"))) (\(xr:unit).
        xdo_jp xr)
    else
      xdo_jp ())))
End

Definition CL_checkStructFieldSortsI_CheckCM_def:
  (CL_checkStructFieldSortsI_CheckCM : CL_CheckerOps -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    0 =
    CL_StateT_pure () /\
  (CL_checkStructFieldSortsI_CheckCM : CL_CheckerOps -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    (SUC (j:num)) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "direct sum: field index"))) (\(fv:CL_Expr).
    CL_StateT_bind (ops.inferType env (nP + j) (CL_Expr_fvarTypeD fv)) (\(ty:CL_Expr).
    CL_StateT_bind (ops.ensureSort env (nP + j) ty) (\(u:CL_Level).
    let xdo_jp = (\(xr:unit). CL_checkStructFieldSortsI_CheckCM ops env isProp large s nP fvs idxArgs j) in
    if ~isProp then
      CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_leq u s)) (\(r:bool).
      if r then
        xdo_jp ()
      else
        CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "direct sum: field universe too large"))) (\(xr:unit).
        xdo_jp xr))
    else if large then
      if CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs then
        xdo_jp ()
      else
        CL_StateT_bind (CL_StateT_throw
             (CL_CheckError_invalid
                (CL_Str "direct sum: large eliminator with a non-propositional field outside the indices"))) (\(xr:unit).
        xdo_jp xr)
    else
      xdo_jp ())))
End

Definition CL_checkStructFieldSortsI_FueledM_def:
  (CL_checkStructFieldSortsI_FueledM : CL_CheckerOps_FueledM -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    0 =
    CL_FueledM_pure () /\
  (CL_checkStructFieldSortsI_FueledM : CL_CheckerOps_FueledM -> CL_Env -> bool -> bool -> CL_Level -> num -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (isProp:bool)
    (large:bool)
    (s:CL_Level)
    (nP:num)
    (fvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    (SUC (j:num)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (oEL j fvs) (CL_CheckError_internal (CL_Str "direct sum: field index")))
      (\(fv:CL_Expr).
         CL_FueledM_bind (ops.inferType env (nP + j) (CL_Expr_fvarTypeD fv))
           (\(ty:CL_Expr).
              CL_FueledM_bind (ops.ensureSort env (nP + j) ty)
                (\(u:CL_Level).
                   let xdo_jp = (\(xr:unit).
                            CL_checkStructFieldSortsI_FueledM ops env isProp large s nP fvs idxArgs j) in
                   if ~isProp then
                     CL_FueledM_bind (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_leq u s))
                       (\(r:bool).
                          if r then
                            xdo_jp ()
                          else
                            CL_FueledM_bind
                              (CL_FueledM_throw
                                 (CL_CheckError_invalid (CL_Str "direct sum: field universe too large")))
                              (\(xr:unit). xdo_jp xr))
                   else if large then
                     if CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs then
                       xdo_jp ()
                     else
                       CL_FueledM_bind
                         (CL_FueledM_throw
                            (CL_CheckError_invalid
                               (CL_Str
                                  "direct sum: large eliminator with a non-propositional field outside the indices")))
                         (\(xr:unit). xdo_jp xr)
                   else
                     xdo_jp ())))
End

(* Lean: ConLeche.checkSumCtor  Kernel_Inductives_SumInstall.lean:67 *)
Definition CL_checkSumCtor_CheckM_def:
  (CL_checkSumCtor_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> num -> CL_ConstantVal -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvC:CL_ConstantVal)
    (nF:num)
    (cvTa:CL_ConstantVal) =
    CL_Except_bind (CL_checkConstantVal_CheckM ops env cvC F F F) (\(xr:unit).
    CL_Except_bind (CL_unwrapOr_CheckM (CL_Expr_stripPis (nP + nF) cvC.type)
         (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope"))) (\(xx:CL_Expr list # CL_Expr).
    let (_, (cbody:CL_Expr)) = xx in
    let xdo_jp = (\(xr1:unit).
             CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars nP cvC.type 0)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope"))) (\(cq:CL_Expr list # CL_Expr).
             CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars nP cvTa.type 0)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: type former telescope"))) (\(tq:CL_Expr list # CL_Expr).
             CL_Except_bind (CL_checkStructDomsAt_CheckM ops env 0 (FST cq) (MAP CL_Expr_fvarTypeD (FST tq)) nP) (\(xr2:unit).
             CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars nF (SND cq) nP)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: constructor field telescope"))) (\(xq:CL_Expr list # CL_Expr).
             let xdo_jp = (\(xr3:unit).
                      let xdo_jp = (\(xr4:unit).
                               let xdo_jp = (\(xr5:unit).
                                        CL_checkStructFieldSortsI_CheckM ops env isProp large resSort nP
                                          (FST xq)
                                          (DROP nP (CL_Expr_getAppArgs (SND xq)))
                                          nF) in
                               if EVERY (\(e:CL_Expr). CL_Expr_constsResolve env0 e)
                                    (DROP nP (CL_Expr_getAppArgs (SND xq))) then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_invalid
                                         (CL_Str "direct sum: index expression mentions the block"))) (\(xr5:unit).
                                 xdo_jp xr5)) in
                      if EVERY (\(x:CL_Expr). CL_Expr_constsResolve env0 (CL_Expr_fvarTypeD x)) (FST xq) then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_notImplemented
                                (CL_Str "direct sum: field domain after the block"))) (\(xr4:unit).
                        xdo_jp xr4)) in
             if (CL_Expr_getAppFn (SND xq) = CL_Expr_const TT (MAP CL_Level_param lps) /\
                 TAKE nP (CL_Expr_getAppArgs (SND xq)) = FST cq) /\
                LENGTH (CL_Expr_getAppArgs (SND xq)) = nP + nIdx then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_notImplemented (CL_Str "direct sum: opened constructor residual"))) (\(xr3:unit).
               xdo_jp xr3)))))) in
    if CL_structCtorResidOk TT lps nP nF nIdx cbody then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "direct sum: invalid constructor return type"))) (\(xr1:unit).
      xdo_jp xr1)))
End

Definition CL_checkSumCtor_CheckCM_def:
  (CL_checkSumCtor_CheckCM : CL_CheckerOps -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> num -> CL_ConstantVal -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvC:CL_ConstantVal)
    (nF:num)
    (cvTa:CL_ConstantVal) =
    CL_StateT_bind (CL_checkConstantVal_CheckCM ops env cvC F F F) (\(xr:unit).
    CL_StateT_bind (CL_unwrapOr (CL_Expr_stripPis (nP + nF) cvC.type)
         (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope"))) (\(xx:CL_Expr list # CL_Expr).
    let (_, (cbody:CL_Expr)) = xx in
    let xdo_jp = (\(xr1:unit).
             CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars nP cvC.type 0)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope"))) (\(cq:CL_Expr list # CL_Expr).
             CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars nP cvTa.type 0)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: type former telescope"))) (\(tq:CL_Expr list # CL_Expr).
             CL_StateT_bind (CL_checkStructDomsAt_CheckCM ops env 0 (FST cq) (MAP CL_Expr_fvarTypeD (FST tq)) nP) (\(xr2:unit).
             CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars nF (SND cq) nP)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: constructor field telescope"))) (\(xq:CL_Expr list # CL_Expr).
             let xdo_jp = (\(xr3:unit).
                      let xdo_jp = (\(xr4:unit).
                               let xdo_jp = (\(xr5:unit).
                                        CL_checkStructFieldSortsI_CheckCM ops env isProp large resSort nP
                                          (FST xq)
                                          (DROP nP (CL_Expr_getAppArgs (SND xq)))
                                          nF) in
                               if EVERY (\(e:CL_Expr). CL_Expr_constsResolve env0 e)
                                    (DROP nP (CL_Expr_getAppArgs (SND xq))) then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (CL_Str "direct sum: index expression mentions the block"))) (\(xr5:unit).
                                 xdo_jp xr5)) in
                      if EVERY (\(x:CL_Expr). CL_Expr_constsResolve env0 (CL_Expr_fvarTypeD x)) (FST xq) then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_notImplemented
                                (CL_Str "direct sum: field domain after the block"))) (\(xr4:unit).
                        xdo_jp xr4)) in
             if (CL_Expr_getAppFn (SND xq) = CL_Expr_const TT (MAP CL_Level_param lps) /\
                 TAKE nP (CL_Expr_getAppArgs (SND xq)) = FST cq) /\
                LENGTH (CL_Expr_getAppArgs (SND xq)) = nP + nIdx then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_notImplemented (CL_Str "direct sum: opened constructor residual"))) (\(xr3:unit).
               xdo_jp xr3)))))) in
    if CL_structCtorResidOk TT lps nP nF nIdx cbody then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "direct sum: invalid constructor return type"))) (\(xr1:unit).
      xdo_jp xr1)))
End

Definition CL_checkSumCtor_FueledM_def:
  (CL_checkSumCtor_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> num -> CL_ConstantVal -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvC:CL_ConstantVal)
    (nF:num)
    (cvTa:CL_ConstantVal) =
    CL_FueledM_bind (CL_checkConstantVal_FueledM ops env cvC F F F)
      (\(xr:unit).
         CL_FueledM_bind
           (CL_unwrapOr_FueledM (CL_Expr_stripPis (nP + nF) cvC.type)
              (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope")))
           (\(xx:CL_Expr list # CL_Expr).
              let (_, (cbody:CL_Expr)) = xx in
              let xdo_jp = (\(xr1:unit).
                       CL_FueledM_bind
                         (CL_unwrapOr_FueledM (CL_openPisAtFvars nP cvC.type 0)
                            (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope")))
                         (\(cq:CL_Expr list # CL_Expr).
                            CL_FueledM_bind
                              (CL_unwrapOr_FueledM (CL_openPisAtFvars nP cvTa.type 0)
                                 (CL_CheckError_notImplemented (CL_Str "direct sum: type former telescope")))
                              (\(tq:CL_Expr list # CL_Expr).
                                 CL_FueledM_bind
                                   (CL_checkStructDomsAt_FueledM ops env 0 (FST cq)
                                      (MAP CL_Expr_fvarTypeD (FST tq))
                                      nP)
                                   (\(xr2:unit).
                                      CL_FueledM_bind
                                        (CL_unwrapOr_FueledM (CL_openPisAtFvars nF (SND cq) nP)
                                           (CL_CheckError_notImplemented
                                              (CL_Str "direct sum: constructor field telescope")))
                                        (\(xq:CL_Expr list # CL_Expr).
                                           let xdo_jp = (\(xr3:unit).
                                                    let xdo_jp = (\(xr4:unit).
                                                             let xdo_jp = (\(xr5:unit).
                                                                      CL_checkStructFieldSortsI_FueledM ops
                                                                        env
                                                                        isProp
                                                                        large
                                                                        resSort
                                                                        nP
                                                                        (FST xq)
                                                                        (DROP nP
                                                                           (CL_Expr_getAppArgs (SND xq)))
                                                                        nF) in
                                                             if EVERY
                                                                  (\(e:CL_Expr).
                                                                     CL_Expr_constsResolve env0 e)
                                                                  (DROP nP (CL_Expr_getAppArgs (SND xq))) then
                                                               xdo_jp ()
                                                             else
                                                               CL_FueledM_bind
                                                                 (CL_FueledM_throw
                                                                    (CL_CheckError_invalid
                                                                       (CL_Str
                                                                          "direct sum: index expression mentions the block")))
                                                                 (\(xr5:unit). xdo_jp xr5)) in
                                                    if EVERY
                                                         (\(x:CL_Expr).
                                                            CL_Expr_constsResolve env0 (CL_Expr_fvarTypeD x))
                                                         (FST xq) then
                                                      xdo_jp ()
                                                    else
                                                      CL_FueledM_bind
                                                        (CL_FueledM_throw
                                                           (CL_CheckError_notImplemented
                                                              (CL_Str
                                                                 "direct sum: field domain after the block")))
                                                        (\(xr4:unit). xdo_jp xr4)) in
                                           if (CL_Expr_getAppFn (SND xq) =
                                                 CL_Expr_const TT (MAP CL_Level_param lps) /\
                                               TAKE nP (CL_Expr_getAppArgs (SND xq)) = FST cq) /\
                                              LENGTH (CL_Expr_getAppArgs (SND xq)) = nP + nIdx then
                                             xdo_jp ()
                                           else
                                             CL_FueledM_bind
                                               (CL_FueledM_throw
                                                  (CL_CheckError_notImplemented
                                                     (CL_Str "direct sum: opened constructor residual")))
                                               (\(xr3:unit). xdo_jp xr3)))))) in
              if CL_structCtorResidOk TT lps nP nF nIdx cbody then
                xdo_jp ()
              else
                CL_FueledM_bind
                  (CL_FueledM_throw
                     (CL_CheckError_invalid (CL_Str "direct sum: invalid constructor return type")))
                  (\(xr1:unit). xdo_jp xr1)))
End

(* Lean: ConLeche.checkSumCtors  Kernel_Inductives_SumInstall.lean:110 *)
Definition CL_checkSumCtors_CheckM_def:
  (CL_checkSumCtors_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    [] =
    CL_Except_ok () /\
  (CL_checkSumCtors_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_Except_bind (CL_checkSumCtor_CheckM ops env0 env TT lps nP nIdx resSort isProp large (FST c) (SND c) cvTa) (\(xr:unit).
    CL_checkSumCtors_CheckM ops env0 env TT lps nP nIdx resSort isProp large cvTa cs)
End

Definition CL_checkSumCtors_CheckCM_def:
  (CL_checkSumCtors_CheckCM : CL_CheckerOps -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    [] =
    CL_StateT_pure () /\
  (CL_checkSumCtors_CheckCM : CL_CheckerOps -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_StateT_bind (CL_checkSumCtor_CheckCM ops env0 env TT lps nP nIdx resSort isProp large (FST c) (SND c) cvTa) (\(xr:unit).
    CL_checkSumCtors_CheckCM ops env0 env TT lps nP nIdx resSort isProp large cvTa cs)
End

Definition CL_checkSumCtors_FueledM_def:
  (CL_checkSumCtors_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    [] =
    CL_FueledM_pure () /\
  (CL_checkSumCtors_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Env -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_ConstantVal -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env0:CL_Env)
    (env:CL_Env)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (cvTa:CL_ConstantVal)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_FueledM_bind
      (CL_checkSumCtor_FueledM ops env0 env TT lps nP nIdx resSort isProp large (FST c) (SND c) cvTa)
      (\(xr:unit). CL_checkSumCtors_FueledM ops env0 env TT lps nP nIdx resSort isProp large cvTa cs)
End

(* Lean: ConLeche.consSumCtors  Kernel_Inductives_SumInstall.lean:120 *)
Definition CL_consSumCtors_def:
  (CL_consSumCtors : num -> CL_Name -> (CL_ConstantVal # num) list -> CL_Env -> CL_Env) (nP:num)
    (TT:CL_Name)
    []
    (env:CL_Env) =
    env /\
  (CL_consSumCtors : num -> CL_Name -> (CL_ConstantVal # num) list -> CL_Env -> CL_Env) (nP:num)
    (TT:CL_Name)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    (env:CL_Env) =
    CL_consSumCtors nP TT cs
      <| consts := (CL_ConstantInfo_ctorInfo (FST c) nP (SND c) TT :: env.consts) ; tables := env.tables |>
End
