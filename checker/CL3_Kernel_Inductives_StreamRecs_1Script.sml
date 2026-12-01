Theory CL3_Kernel_Inductives_StreamRecs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3Triple CL_Kernel_ExprOps_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.recDomsAt  Kernel_Inductives_StreamRecs.lean:44 *)
Definition CL_recDomsAt_CheckM_def:
  (CL_recDomsAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Name)
    (sfvs:CL_Expr list)
    (gfvs:CL_Expr list)
    _
    0 =
    CL_Except_ok () /\
  (CL_recDomsAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr list -> CL_Expr list -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Name)
    (sfvs:CL_Expr list)
    (gfvs:CL_Expr list)
    (j:num)
    (SUC (k:num)) =
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j sfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index"))) (\(a:CL_Expr).
    CL_Except_bind (CL_unwrapOr_CheckM (oEL j gfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index"))) (\(b:CL_Expr).
    CL_Except_bind (ops.isDefEq env j (CL_Expr_fvarTypeD a) (CL_Expr_fvarTypeD b)) (\(r:bool).
    let xdo_jp = (\(xr:unit). CL_recDomsAt_CheckM ops env rec sfvs gfvs (j + 1) k) in
    if r then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
                 I (CL_Str " is not the generated one: the domain of binder ") ++
                 CL_Nat_repr j ++
                 I (CL_Str " differs")))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_recDomsAt_CheckCM_def:
  (CL_recDomsAt_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr list -> CL_Expr list -> num -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Name)
    (sfvs:CL_Expr list)
    (gfvs:CL_Expr list)
    _
    0 =
    CL_StateT_pure () /\
  (CL_recDomsAt_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr list -> CL_Expr list -> num -> num -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Name)
    (sfvs:CL_Expr list)
    (gfvs:CL_Expr list)
    (j:num)
    (SUC (k:num)) =
    CL_StateT_bind (CL_unwrapOr (oEL j sfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index"))) (\(a:CL_Expr).
    CL_StateT_bind (CL_unwrapOr (oEL j gfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index"))) (\(b:CL_Expr).
    CL_StateT_bind (ops.isDefEq env j (CL_Expr_fvarTypeD a) (CL_Expr_fvarTypeD b)) (\(r:bool).
    let xdo_jp = (\(xr:unit). CL_recDomsAt_CheckCM ops env rec sfvs gfvs (j + 1) k) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
                 I (CL_Str " is not the generated one: the domain of binder ") ++
                 CL_Nat_repr j ++
                 I (CL_Str " differs")))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_recDomsAt_FueledM_def:
  (CL_recDomsAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr list -> CL_Expr list -> num -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Name)
    (sfvs:CL_Expr list)
    (gfvs:CL_Expr list)
    _
    0 =
    CL_FueledM_pure () /\
  (CL_recDomsAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr list -> CL_Expr list -> num -> num -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Name)
    (sfvs:CL_Expr list)
    (gfvs:CL_Expr list)
    (j:num)
    (SUC (k:num)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (oEL j sfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index")))
      (\(a:CL_Expr).
         CL_FueledM_bind
           (CL_unwrapOr_FueledM (oEL j gfvs)
              (CL_CheckError_internal (CL_Str "stored recursor: domain index")))
           (\(b:CL_Expr).
              CL_FueledM_bind (ops.isDefEq env j (CL_Expr_fvarTypeD a) (CL_Expr_fvarTypeD b))
                (\(r:bool).
                   let xdo_jp = (\(xr:unit). CL_recDomsAt_FueledM ops env rec sfvs gfvs (j + 1) k) in
                   if r then
                     xdo_jp ()
                   else
                     CL_FueledM_bind
                       (CL_FueledM_throw
                          (CL_CheckError_invalid
                             (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
                                I (CL_Str " is not the generated one: the domain of binder ") ++
                                CL_Nat_repr j ++
                                I (CL_Str " differs"))))
                       (\(xr:unit). xdo_jp xr))))
End

(* Lean: ConLeche.recTyOpened  Kernel_Inductives_StreamRecs.lean:60 *)
Definition CL_recTyOpened_CheckM_def:
  (CL_recTyOpened_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    (SOME ((sfvs:CL_Expr list), (srest:CL_Expr)))
    (SOME ((gfvs:CL_Expr list), (grest:CL_Expr))) =
    CL_Except_bind (CL_recDomsAt_CheckM ops env rec sfvs gfvs 0 n) (\(xr:unit).
    CL_Except_bind (ops.isDefEq env n srest grest) (\(r:bool).
    if r then
      CL_Except_ok ()
    else
      CL_Except_error
        (CL_CheckError_invalid
           (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
              I (CL_Str " is not the generated one: its body after the major differs"))))) /\
  (CL_recTyOpened_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    NONE
    _ =
    CL_Except_error
      (CL_CheckError_invalid
         (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " is not the generated one: it has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders"))) /\
  (CL_recTyOpened_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    (SOME _)
    NONE =
    CL_Except_error
      (CL_CheckError_internal
         (I (CL_Str "the generated type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders")))
End

Definition CL_recTyOpened_CheckCM_def:
  (CL_recTyOpened_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    (SOME ((sfvs:CL_Expr list), (srest:CL_Expr)))
    (SOME ((gfvs:CL_Expr list), (grest:CL_Expr))) =
    CL_StateT_bind (CL_recDomsAt_CheckCM ops env rec sfvs gfvs 0 n) (\(xr:unit).
    CL_StateT_bind (ops.isDefEq env n srest grest) (\(r:bool).
    if r then
      CL_StateT_pure ()
    else
      CL_StateT_throw
        (CL_CheckError_invalid
           (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
              I (CL_Str " is not the generated one: its body after the major differs"))))) /\
  (CL_recTyOpened_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    NONE
    _ =
    CL_StateT_throw
      (CL_CheckError_invalid
         (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " is not the generated one: it has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders"))) /\
  (CL_recTyOpened_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    (SOME _)
    NONE =
    CL_StateT_throw
      (CL_CheckError_internal
         (I (CL_Str "the generated type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders")))
End

Definition CL_recTyOpened_FueledM_def:
  (CL_recTyOpened_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    (SOME ((sfvs:CL_Expr list), (srest:CL_Expr)))
    (SOME ((gfvs:CL_Expr list), (grest:CL_Expr))) =
    CL_FueledM_bind (CL_recDomsAt_FueledM ops env rec sfvs gfvs 0 n)
      (\(xr:unit).
         CL_FueledM_bind (ops.isDefEq env n srest grest)
           (\(r:bool).
              if r then
                CL_FueledM_pure ()
              else
                CL_FueledM_throw
                  (CL_CheckError_invalid
                     (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
                        I (CL_Str " is not the generated one: its body after the major differs"))))) /\
  (CL_recTyOpened_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    NONE
    _ =
    CL_FueledM_throw
      (CL_CheckError_invalid
         (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " is not the generated one: it has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders"))) /\
  (CL_recTyOpened_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> num -> (CL_Expr list # CL_Expr) option -> (CL_Expr list # CL_Expr) option -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (rec:CL_Name)
    (n:num)
    (SOME _)
    NONE =
    CL_FueledM_throw
      (CL_CheckError_internal
         (I (CL_Str "the generated type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders")))
End

(* Lean: ConLeche.recTyCheck  Kernel_Inductives_StreamRecs.lean:75 *)
Definition CL_recTyCheck_CheckM_def:
  (CL_recTyCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (n:num)
    (s:CL_Expr)
    (g:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_Except_bind (ops.inferType fe.env 0 s) (\(st:CL_Expr).
                               CL_Except_bind (ops.ensureSort fe.env 0 st) (\(xx:CL_Level).
                               CL_recTyOpened_CheckM ops fe.env rec n (CL_openPisAtFvars n s 0)
                                 (CL_openPisAtFvars n g 0)))) in
                      if CL_Expr_constsResolveF fe s then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_unresolvedConstsError
                                (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec)
                                s)) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined lps s then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (I (CL_Str "undeclared universe parameter in the type of the recursor ") ++
                          CL_Name_render rec))) (\(xr1:unit).
               xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++ I (CL_Str " is not closed")))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_recTyCheck_CheckCM_def:
  (CL_recTyCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (n:num)
    (s:CL_Expr)
    (g:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_StateT_bind (ops.inferType fe.env 0 s) (\(st:CL_Expr).
                               CL_StateT_bind (ops.ensureSort fe.env 0 st) (\(xx:CL_Level).
                               CL_recTyOpened_CheckCM ops fe.env rec n (CL_openPisAtFvars n s 0)
                                 (CL_openPisAtFvars n g 0)))) in
                      if CL_Expr_constsResolveF fe s then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_unresolvedConstsError
                                (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec)
                                s)) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined lps s then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "undeclared universe parameter in the type of the recursor ") ++
                          CL_Name_render rec))) (\(xr1:unit).
               xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++ I (CL_Str " is not closed")))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_recTyCheck_FueledM_def:
  (CL_recTyCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (n:num)
    (s:CL_Expr)
    (g:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_FueledM_bind (ops.inferType fe.env 0 s)
                                 (\(st:CL_Expr).
                                    CL_FueledM_bind (ops.ensureSort fe.env 0 st)
                                      (\(xx:CL_Level).
                                         CL_recTyOpened_FueledM ops fe.env rec n (CL_openPisAtFvars n s 0)
                                           (CL_openPisAtFvars n g 0)))) in
                      if CL_Expr_constsResolveF fe s then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_unresolvedConstsError
                                (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec)
                                s))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined lps s then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "undeclared universe parameter in the type of the recursor ") ++
                          CL_Name_render rec)))
                 (\(xr1:unit). xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++ I (CL_Str " is not closed"))))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.ruleAgree  Kernel_Inductives_StreamRecs.lean:91 *)
Definition CL_ruleAgree_CheckM_def:
  (CL_ruleAgree_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Name -> CL_Name list -> CL_Expr -> CL_Expr -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (ctor:CL_Name)
    (lps:CL_Name list)
    (s:CL_Expr)
    (g:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_Except_bind (ops.inferType fe.env 0 s) (\(ts:CL_Expr).
                               CL_Except_bind (ops.inferType fe.env 0 g) (\(tg:CL_Expr).
                               CL_Except_bind (ops.isDefEq fe.env 0 ts tg) (\(r:bool).
                               let xdo_jp = (\(xr3:unit).
                                        CL_Except_bind (ops.isDefEq fe.env 0 s g) (\(r1:bool).
                                        if r1 then
                                          CL_Except_ok ()
                                        else
                                          CL_Except_error
                                            (CL_CheckError_invalid
                                               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                                  I (CL_Str "'s rule for ") ++
                                                  CL_Name_render ctor ++
                                                  I
                                                    (CL_Str
                                                       " has a right-hand side that is not definitionally equal to the generated one"))))) in
                               if r then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                            I (CL_Str "'s rule for ") ++
                                            CL_Name_render ctor ++
                                            I
                                              (CL_Str
                                                 " has a right-hand side whose type is not the generated one's")))) (\(xr3:unit).
                                 xdo_jp xr3))))) in
                      if CL_Expr_constsResolveF fe s then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_unresolvedConstsError
                                (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                   I (CL_Str "'s rule for ") ++
                                   CL_Name_render ctor)
                                s)) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined lps s then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                          CL_Name_render ctor ++
                          I (CL_Str " has an undeclared universe parameter")))) (\(xr1:unit).
               xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " has a right-hand side that is not closed")))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_ruleAgree_CheckCM_def:
  (CL_ruleAgree_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Name -> CL_Name list -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (ctor:CL_Name)
    (lps:CL_Name list)
    (s:CL_Expr)
    (g:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_StateT_bind (ops.inferType fe.env 0 s) (\(ts:CL_Expr).
                               CL_StateT_bind (ops.inferType fe.env 0 g) (\(tg:CL_Expr).
                               CL_StateT_bind (ops.isDefEq fe.env 0 ts tg) (\(r:bool).
                               let xdo_jp = (\(xr3:unit).
                                        CL_StateT_bind (ops.isDefEq fe.env 0 s g) (\(r1:bool).
                                        if r1 then
                                          CL_StateT_pure ()
                                        else
                                          CL_StateT_throw
                                            (CL_CheckError_invalid
                                               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                                  I (CL_Str "'s rule for ") ++
                                                  CL_Name_render ctor ++
                                                  I
                                                    (CL_Str
                                                       " has a right-hand side that is not definitionally equal to the generated one"))))) in
                               if r then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                            I (CL_Str "'s rule for ") ++
                                            CL_Name_render ctor ++
                                            I
                                              (CL_Str
                                                 " has a right-hand side whose type is not the generated one's")))) (\(xr3:unit).
                                 xdo_jp xr3))))) in
                      if CL_Expr_constsResolveF fe s then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_unresolvedConstsError
                                (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                   I (CL_Str "'s rule for ") ++
                                   CL_Name_render ctor)
                                s)) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined lps s then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                          CL_Name_render ctor ++
                          I (CL_Str " has an undeclared universe parameter")))) (\(xr1:unit).
               xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " has a right-hand side that is not closed")))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_ruleAgree_FueledM_def:
  (CL_ruleAgree_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Name -> CL_Name list -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (ctor:CL_Name)
    (lps:CL_Name list)
    (s:CL_Expr)
    (g:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_FueledM_bind (ops.inferType fe.env 0 s)
                                 (\(ts:CL_Expr).
                                    CL_FueledM_bind (ops.inferType fe.env 0 g)
                                      (\(tg:CL_Expr).
                                         CL_FueledM_bind (ops.isDefEq fe.env 0 ts tg)
                                           (\(r:bool).
                                              let xdo_jp = (\(xr3:unit).
                                                       CL_FueledM_bind (ops.isDefEq fe.env 0 s g)
                                                         (\(r1:bool).
                                                            if r1 then
                                                              CL_FueledM_pure ()
                                                            else
                                                              CL_FueledM_throw
                                                                (CL_CheckError_invalid
                                                                   (I (CL_Str "the recursor ") ++
                                                                      CL_Name_render rec ++
                                                                      I (CL_Str "'s rule for ") ++
                                                                      CL_Name_render ctor ++
                                                                      I
                                                                        (CL_Str
                                                                           " has a right-hand side that is not definitionally equal to the generated one"))))) in
                                              if r then
                                                xdo_jp ()
                                              else
                                                CL_FueledM_bind
                                                  (CL_FueledM_throw
                                                     (CL_CheckError_invalid
                                                        (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                                           I (CL_Str "'s rule for ") ++
                                                           CL_Name_render ctor ++
                                                           I
                                                             (CL_Str
                                                                " has a right-hand side whose type is not the generated one's"))))
                                                  (\(xr3:unit). xdo_jp xr3))))) in
                      if CL_Expr_constsResolveF fe s then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_unresolvedConstsError
                                (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                   I (CL_Str "'s rule for ") ++
                                   CL_Name_render ctor)
                                s))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined lps s then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                          CL_Name_render ctor ++
                          I (CL_Str " has an undeclared universe parameter"))))
                 (\(xr1:unit). xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " has a right-hand side that is not closed"))))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.streamNestedOk  Kernel_Inductives_StreamRecs.lean:114 *)
Definition CL_streamNestedOk_def:
  ((CL_streamNestedOk : CL_Expr -> num -> num -> CL_RecRuleFire -> bool) (ty:CL_Expr) (mI:num) (rP:num)
     CL_RecRuleFire_plain <=>
     T) /\
  ((CL_streamNestedOk : CL_Expr -> num -> num -> CL_RecRuleFire -> bool) (ty:CL_Expr) (mI:num) (rP:num)
     (CL_RecRuleFire_levels _) <=>
     T) /\
  ((CL_streamNestedOk : CL_Expr -> num -> num -> CL_RecRuleFire -> bool) (ty:CL_Expr) (mI:num) (rP:num)
     (CL_RecRuleFire_nested lvls pins) <=>
     (case CL_Expr_stripPis mI ty of
        SOME (_, CL_Expr_forallE dom _) =>
            (case CL_Expr_getAppFn dom of CL_Expr_const _ us => us = lvls | _ => F) /\
            CL_Expr_getAppArgs dom =
              MAP (CL_Expr_liftLooseBVars (mI - rP) 0) pins ++
                MAP (\(i:num). CL_Expr_bvar (mI - rP - 1 - i)) (COUNT_LIST (mI - rP))
      | _ => F))
End

(* Lean: ConLeche.generatedFire  Kernel_Inductives_StreamRecs.lean:133 *)
Definition CL_generatedFire_def:
  (CL_generatedFire : CL_TargetMajor -> num -> CL_RecRuleFire) (M:CL_TargetMajor) (rP:num) =
    case M.member of NONE => CL_auxRuleFire M rP | SOME _ => CL_RecRuleFire_plain
End

(* Lean: ConLeche.streamRulesShape  Kernel_Inductives_StreamRecs.lean:140 *)
Definition CL_streamRulesShape_CheckM_def:
  (CL_streamRulesShape_CheckM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    []
    [] =
    CL_Except_ok () /\
  (CL_streamRulesShape_CheckM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    (let xdo_jp = (\(xr:unit). CL_streamRulesShape_CheckM rec rs cs) in
     if r.ctor = (FST c).name /\ r.nfields = SND c then
       xdo_jp ()
     else
       CL_Except_bind (CL_Except_error
            (CL_CheckError_invalid
               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                  CL_Name_render r.ctor ++
                  I (CL_Str " is not the generated one's (constructor ") ++
                  CL_Name_render (FST c).name ++
                  I (CL_Str ", ") ++
                  CL_Nat_repr (SND c) ++
                  I (CL_Str " fields)")))) (\(xr:unit).
       xdo_jp xr)) /\
  (CL_streamRulesShape_CheckM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    (rs:CL_RecRule list)
    (cs:(CL_ConstantVal # num) list) =
    CL_Except_error
      (CL_CheckError_invalid
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str " carries ") ++
            CL_Nat_repr (LENGTH rs) ++
            I (CL_Str " more or fewer rules than the generated one (") ++
            CL_Nat_repr (LENGTH cs) ++
            I (CL_Str " unmatched)")))
End

Definition CL_streamRulesShape_CheckCM_def:
  (CL_streamRulesShape_CheckCM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (rec:CL_Name)
    []
    [] =
    CL_StateT_pure () /\
  (CL_streamRulesShape_CheckCM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (rec:CL_Name)
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    (let xdo_jp = (\(xr:unit). CL_streamRulesShape_CheckCM rec rs cs) in
     if r.ctor = (FST c).name /\ r.nfields = SND c then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_invalid
               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                  CL_Name_render r.ctor ++
                  I (CL_Str " is not the generated one's (constructor ") ++
                  CL_Name_render (FST c).name ++
                  I (CL_Str ", ") ++
                  CL_Nat_repr (SND c) ++
                  I (CL_Str " fields)")))) (\(xr:unit).
       xdo_jp xr)) /\
  (CL_streamRulesShape_CheckCM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (rec:CL_Name)
    (rs:CL_RecRule list)
    (cs:(CL_ConstantVal # num) list) =
    CL_StateT_throw
      (CL_CheckError_invalid
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str " carries ") ++
            CL_Nat_repr (LENGTH rs) ++
            I (CL_Str " more or fewer rules than the generated one (") ++
            CL_Nat_repr (LENGTH cs) ++
            I (CL_Str " unmatched)")))
End

Definition CL_streamRulesShape_FueledM_def:
  (CL_streamRulesShape_FueledM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    []
    [] =
    CL_FueledM_pure () /\
  (CL_streamRulesShape_FueledM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    (let xdo_jp = (\(xr:unit). CL_streamRulesShape_FueledM rec rs cs) in
     if r.ctor = (FST c).name /\ r.nfields = SND c then
       xdo_jp ()
     else
       CL_FueledM_bind
         (CL_FueledM_throw
            (CL_CheckError_invalid
               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                  CL_Name_render r.ctor ++
                  I (CL_Str " is not the generated one's (constructor ") ++
                  CL_Name_render (FST c).name ++
                  I (CL_Str ", ") ++
                  CL_Nat_repr (SND c) ++
                  I (CL_Str " fields)"))))
         (\(xr:unit). xdo_jp xr)) /\
  (CL_streamRulesShape_FueledM : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    (rs:CL_RecRule list)
    (cs:(CL_ConstantVal # num) list) =
    CL_FueledM_throw
      (CL_CheckError_invalid
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str " carries ") ++
            CL_Nat_repr (LENGTH rs) ++
            I (CL_Str " more or fewer rules than the generated one (") ++
            CL_Nat_repr (LENGTH cs) ++
            I (CL_Str " unmatched)")))
End

(* Lean: ConLeche.streamRulesCheck  Kernel_Inductives_StreamRecs.lean:154 *)
Definition CL_streamRulesCheck_CheckM_def:
  (CL_streamRulesCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((g:CL_Expr) :: (gs:CL_Expr list)) =
    CL_Except_bind (CL_ruleBinds_CheckM rec rP r) (\(xr:unit).
    let xdo_jp = (\(xr1:unit). CL_streamRulesCheck_CheckM ops fe rec lps rP rs gs) in
    if r.rhs = g then
      xdo_jp ()
    else
      CL_Except_bind (CL_ruleAgree_CheckM ops fe rec r.ctor lps r.rhs g) (\(xr1:unit). xdo_jp xr1)) /\
  (CL_streamRulesCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    []
    [] =
    CL_Except_ok () /\
  (CL_streamRulesCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    _
    _ =
    CL_Except_error
      (CL_CheckError_internal
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
            I (CL_Str ": the generated rules are not one per stored rule")))
End

Definition CL_streamRulesCheck_CheckCM_def:
  (CL_streamRulesCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((g:CL_Expr) :: (gs:CL_Expr list)) =
    CL_StateT_bind (CL_ruleBinds rec rP r) (\(xr:unit).
    let xdo_jp = (\(xr1:unit). CL_streamRulesCheck_CheckCM ops fe rec lps rP rs gs) in
    if r.rhs = g then
      xdo_jp ()
    else
      CL_StateT_bind (CL_ruleAgree_CheckCM ops fe rec r.ctor lps r.rhs g) (\(xr1:unit). xdo_jp xr1)) /\
  (CL_streamRulesCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    []
    [] =
    CL_StateT_pure () /\
  (CL_streamRulesCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    _
    _ =
    CL_StateT_throw
      (CL_CheckError_internal
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
            I (CL_Str ": the generated rules are not one per stored rule")))
End

Definition CL_streamRulesCheck_FueledM_def:
  (CL_streamRulesCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((g:CL_Expr) :: (gs:CL_Expr list)) =
    CL_FueledM_bind (CL_ruleBinds_FueledM rec rP r)
      (\(xr:unit).
         let xdo_jp = (\(xr1:unit). CL_streamRulesCheck_FueledM ops fe rec lps rP rs gs) in
         if r.rhs = g then
           xdo_jp ()
         else
           CL_FueledM_bind (CL_ruleAgree_FueledM ops fe rec r.ctor lps r.rhs g) (\(xr1:unit). xdo_jp xr1)) /\
  (CL_streamRulesCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    []
    [] =
    CL_FueledM_pure () /\
  (CL_streamRulesCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Name list -> num -> CL_RecRule list -> CL_Expr list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rec:CL_Name)
    (lps:CL_Name list)
    (rP:num)
    _
    _ =
    CL_FueledM_throw
      (CL_CheckError_internal
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
            I (CL_Str ": the generated rules are not one per stored rule")))
End

(* Lean: ConLeche.streamRecCompare  Kernel_Inductives_StreamRecs.lean:167 *)
Definition CL_streamRecCompare_CheckM_def:
  (CL_streamRecCompare_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    let xdo_jp = (\(xr:unit).
             CL_streamRulesCheck_CheckM ops fe (FST g).name (FST g).levelParams rc.rP rc.rules (SND (SND g))) in
    if rc.cvR.type = (FST g).type then
      xdo_jp ()
    else
      CL_Except_bind (CL_recTyCheck_CheckM ops fe (FST g).name (FST g).levelParams (rc.mI + 1) rc.cvR.type (FST g).type) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_streamRecCompare_CheckCM_def:
  (CL_streamRecCompare_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    let xdo_jp = (\(xr:unit).
             CL_streamRulesCheck_CheckCM ops fe (FST g).name (FST g).levelParams rc.rP rc.rules
               (SND (SND g))) in
    if rc.cvR.type = (FST g).type then
      xdo_jp ()
    else
      CL_StateT_bind (CL_recTyCheck_CheckCM ops fe (FST g).name (FST g).levelParams (rc.mI + 1) rc.cvR.type (FST g).type) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_streamRecCompare_FueledM_def:
  (CL_streamRecCompare_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    let xdo_jp = (\(xr:unit).
             CL_streamRulesCheck_FueledM ops fe (FST g).name (FST g).levelParams rc.rP rc.rules
               (SND (SND g))) in
    if rc.cvR.type = (FST g).type then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_recTyCheck_FueledM ops fe (FST g).name (FST g).levelParams (rc.mI + 1) rc.cvR.type (FST g).type)
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.streamRecCheck  Kernel_Inductives_StreamRecs.lean:174 *)
Definition CL_streamRecCheck_CheckM_def:
  (CL_streamRecCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    CL_Except_bind (CL_streamRulesShape_CheckM rc.cvR.name rc.rules (FST (SND g)).ctors) (\(xr:unit).
    let xdo_jp = (\(xr1:unit). CL_streamRecCompare_CheckM ops fe rc g) in
    if CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_generatedFire (FST (SND g)) rc.rP) then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rc.cvR.name ++
                 I
                   (CL_Str "'s stored type does not apply its major's container at the generated firing data")))) (\(xr1:unit).
      xdo_jp xr1))
End

Definition CL_streamRecCheck_CheckCM_def:
  (CL_streamRecCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    CL_StateT_bind (CL_streamRulesShape_CheckCM rc.cvR.name rc.rules (FST (SND g)).ctors) (\(xr:unit).
    let xdo_jp = (\(xr1:unit). CL_streamRecCompare_CheckCM ops fe rc g) in
    if CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_generatedFire (FST (SND g)) rc.rP) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rc.cvR.name ++
                 I
                   (CL_Str "'s stored type does not apply its major's container at the generated firing data")))) (\(xr1:unit).
      xdo_jp xr1))
End

Definition CL_streamRecCheck_FueledM_def:
  (CL_streamRecCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    CL_FueledM_bind (CL_streamRulesShape_FueledM rc.cvR.name rc.rules (FST (SND g)).ctors)
      (\(xr:unit).
         let xdo_jp = (\(xr1:unit). CL_streamRecCompare_FueledM ops fe rc g) in
         if CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_generatedFire (FST (SND g)) rc.rP) then
           xdo_jp ()
         else
           CL_FueledM_bind
             (CL_FueledM_throw
                (CL_CheckError_invalid
                   (I (CL_Str "the recursor ") ++ CL_Name_render rc.cvR.name ++
                      I
                        (CL_Str
                           "'s stored type does not apply its major's container at the generated firing data"))))
             (\(xr1:unit). xdo_jp xr1))
End

(* Lean: ConLeche.streamRecsCheck  Kernel_Inductives_StreamRecs.lean:185 *)
Definition CL_streamRecsCheck_CheckM_def:
  (CL_streamRecsCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    CL_Except_bind (CL_streamRecCheck_CheckM ops fe rc g) (\(xr:unit).
    CL_streamRecsCheck_CheckM ops fe rcs gs) /\
  (CL_streamRecsCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    []
    [] =
    CL_Except_ok () /\
  (CL_streamRecsCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    _
    _ =
    CL_Except_error
      (CL_CheckError_internal (CL_Str "stored recursors: the generated family is not the records'"))
End

Definition CL_streamRecsCheck_CheckCM_def:
  (CL_streamRecsCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    CL_StateT_bind (CL_streamRecCheck_CheckCM ops fe rc g) (\(xr:unit).
    CL_streamRecsCheck_CheckCM ops fe rcs gs) /\
  (CL_streamRecsCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    []
    [] =
    CL_StateT_pure () /\
  (CL_streamRecsCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    _
    _ =
    CL_StateT_throw
      (CL_CheckError_internal (CL_Str "stored recursors: the generated family is not the records'"))
End

Definition CL_streamRecsCheck_FueledM_def:
  (CL_streamRecsCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    CL_FueledM_bind (CL_streamRecCheck_FueledM ops fe rc g)
      (\(xr:unit). CL_streamRecsCheck_FueledM ops fe rcs gs) /\
  (CL_streamRecsCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    []
    [] =
    CL_FueledM_pure () /\
  (CL_streamRecsCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    _
    _ =
    CL_FueledM_throw
      (CL_CheckError_internal (CL_Str "stored recursors: the generated family is not the records'"))
End
