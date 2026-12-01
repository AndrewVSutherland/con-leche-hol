Theory CLT3_Cached_IndPositivity
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_ExprNodes CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.nestHolesC  ConLeche/Cached/IndPositivity.lean:440-445 *)
Definition CL_Cached_nestHolesC_def:
  CL_Cached_nestHolesC (ctx:CL_NestCtx) =
    CL_List_mapM_opt
      (\mm.
         case oEL mm ctx.formers of
           SOME (cv:CL_ConstantVal) =>
               OPTION_MAP (\x. CL_Expr_fvar (ctx.nP + mm) x) (CL_Expr_instPisWithC ctx.params cv.type)
         | NONE => NONE)
      (COUNT_LIST (LENGTH ctx.names))
End

(* Lean: ConLeche.Cached.blockNestCtxC  ConLeche/Cached/IndPositivity.lean:546-555 *)
Definition CL_Cached_blockNestCtxC_def:
  (CL_Cached_blockNestCtxC : CL_BlockShape -> (CL_Name -> CL_ConstantInfo option) -> CL_Cached_CState -> (CL_CheckError, (CL_NestCtx # CL_Expr list) # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    findQ =
    CL_StateT_bind (CL_unwrapOr (CL_List_headQ (CL_BlockShape_formers p))
         (CL_CheckError_internal (CL_Str "direct rec: no type former"))) (\(cvTa0:CL_ConstantVal).
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC p.nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope"))) (\pq.
    let ctx = CL_BlockShape_nestCtx p (FST pq) findQ in
    CL_StateT_bind (CL_unwrapOr (CL_Cached_nestHolesC ctx)
         (CL_CheckError_internal (CL_Str "direct rec: a member is not a stored former"))) (\holes.
    CL_StateT_pure (ctx, holes))))
End

(* Lean: ConLeche.Cached.whnfTelescopeC  ConLeche/Cached/IndPositivity.lean:129-145 *)
Definition CL_Cached_whnfTelescopeC_def:
  CL_Cached_whnfTelescopeC mode (fe:CL_FEnv) i 0 e =
    CL_StateT_bind (CL_Cached_whnfI mode fe F CL_checkFuel i e) (\e'.
    case e' of
      CL_Expr_sort s => CL_StateT_pure ([], s)
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a sort after its parameters and indices"))) /\
  CL_Cached_whnfTelescopeC mode (fe:CL_FEnv) i (SUC n) e =
    CL_StateT_bind (CL_Cached_whnfI mode fe F CL_checkFuel i e) (\e'.
    case e' of
      CL_Expr_forallE dom body =>
          CL_StateT_bind (CL_Cached_whnfTelescopeC mode fe (i + 1) n (CL_Expr_instantiate1C body (CL_Expr_fvar i dom) 0)) (\xx.
          let (bs, s) = xx in CL_StateT_pure (dom :: bs, s))
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a telescope of its parameters and indices")))
End

(* Lean: ConLeche.Cached.reducedFormerC  ConLeche/Cached/IndPositivity.lean:147-151 *)
Definition CL_Cached_reducedFormerC_def:
  CL_Cached_reducedFormerC mode (fe:CL_FEnv) (cv:CL_ConstantVal) n =
    CL_StateT_bind (CL_Cached_whnfTelescopeC mode fe 0 n cv.type) (\xx.
    let (bs, s) = xx in
    CL_StateT_pure
      (<| name := cv.name ; levelParams := cv.levelParams ; type := CL_Expr_closeTelescopeC bs 0 (CL_Expr_sort s) |> : CL_ConstantVal))
End

(* Lean: ConLeche.Cached.familyTelescopeC  ConLeche/Cached/IndPositivity.lean:153-159 *)
Definition CL_Cached_familyTelescopeC_def:
  CL_Cached_familyTelescopeC mode (fe:CL_FEnv) (cv:CL_ConstantVal) (caps:CL_IndCaps) =
    if CL_formerDefHeaded cv then
      CL_StateT_bind (CL_Cached_reducedFormerC mode fe cv (caps.nparams + caps.nIdx)) (\(cvR:CL_ConstantVal).
      CL_StateT_pure cvR.type)
    else
      CL_StateT_pure cv.type
End

(* Lean: ConLeche.Cached.checkSpineAtC  ConLeche/Cached/IndPositivity.lean:161-172 *)
Definition CL_Cached_checkSpineAtC_def:
  CL_Cached_checkSpineAtC mode (fe:CL_FEnv) d _ [] = CL_StateT_pure () /\
  CL_Cached_checkSpineAtC mode (fe:CL_FEnv) d t (a :: ass) =
    (case t of
       CL_Expr_forallE ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F d a) (\ta.
           CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel d ta ty) (\r.
           let xdo_jp = (\xr. CL_Cached_checkSpineAtC mode fe d (CL_Expr_instantiate1C body a 0) ass) in
           if r then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw
                  (CL_CheckError_invalid (CL_Str "application type mismatch at a family's parameters"))) (\xr.
             xdo_jp xr)))
     | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected at a family's parameters")))
End

(* Lean: ConLeche.Cached.familyKeyCheckC  ConLeche/Cached/IndPositivity.lean:174-183 *)
Definition CL_Cached_familyKeyCheckC_def:
  (CL_Cached_familyKeyCheckC : CL_CheckMode -> CL_FEnv -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Name -> CL_Level list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    findQ
    d
    c
    us
    ds =
    case findQ c of
      SOME (CL_ConstantInfo_indInfo cv caps) =>
          (let xdo_jp = (\xr.
                    CL_StateT_bind (CL_Cached_familyTelescopeC mode fe cv caps) (\ty.
                    CL_Cached_checkSpineAtC mode fe d (CL_Expr_instLevelParams cv.levelParams us ty) ds)) in
           if LENGTH us = LENGTH cv.levelParams then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw
                  (CL_CheckError_invalid (CL_Str "incorrect number of universe levels at a family's key"))) (\xr.
             xdo_jp xr))
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "a family's key is no stored family"))
End

(* Lean: ConLeche.Cached.checkStructFieldSortsIC  ConLeche/Cached/IndPositivity.lean:505-521 *)
Definition CL_Cached_checkStructFieldSortsIC_def:
  CL_Cached_checkStructFieldSortsIC mode (fe:CL_FEnv) isProp large s nP fvs idxArgs 0 = CL_StateT_pure () /\
  CL_Cached_checkStructFieldSortsIC mode (fe:CL_FEnv) isProp large s nP fvs idxArgs (SUC j) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "direct sum: field index"))) (\fv.
    CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F (nP + j) (CL_Expr_fvarTypeD fv)) (\ty.
    CL_StateT_bind (CL_Cached_ensureSortI mode fe F CL_checkFuel (nP + j) ty) (\u.
    let xdo_jp = (\xr. CL_Cached_checkStructFieldSortsIC mode fe isProp large s nP fvs idxArgs j) in
    if ~isProp then
      CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_leq u s)) (\r.
      if r then
        xdo_jp ()
      else
        CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "direct sum: field universe too large"))) (\xr.
        xdo_jp xr))
    else if large then
      if CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs then
        xdo_jp ()
      else
        CL_StateT_bind (CL_StateT_throw
             (CL_CheckError_invalid
                (CL_Str "direct sum: large eliminator with a non-propositional field outside the indices"))) (\xr.
        xdo_jp xr)
    else
      xdo_jp ())))
End

(* Lean: ConLeche.Cached.checkAbsCtorSortsC  ConLeche/Cached/IndPositivity.lean:523-536 *)
Definition CL_Cached_checkAbsCtorSortsC_def:
  (CL_Cached_checkAbsCtorSortsC : CL_CheckMode -> CL_FEnv -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    (ctx:CL_NestCtx)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    (oo :: os) =
    (let xdo_jp = (\xr.
              CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC (SND c) (SND oo) (CL_NestCtx_hiAt ctx 0))
                   (CL_CheckError_internal (CL_Str "direct rec: abstracted constructor fields"))) (\xq.
              CL_StateT_bind (CL_Cached_checkStructFieldSortsIC mode fe (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T)
                   F
                   ctx.sort
                   (CL_NestCtx_hiAt ctx 0)
                   (FST xq)
                   []
                   (SND c)) (\xr1.
              CL_Cached_checkAbsCtorSortsC mode fe ctx cs os))) in
     if CL_Expr_allLevelParamsDefinedC ctx.lps (SND oo) then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_internal
               (CL_Str "direct rec: a positivity normal form outside the block's level parameters"))) (\xr.
       xdo_jp xr)) /\
  (CL_Cached_checkAbsCtorSortsC : CL_CheckMode -> CL_FEnv -> CL_NestCtx -> (CL_ConstantVal # num) list -> (CL_NestFieldKind list # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_StateT_pure ()
End

(* Lean: ConLeche.Cached.checkAbsCtorSortsAllC  ConLeche/Cached/IndPositivity.lean:538-544 *)
Definition CL_Cached_checkAbsCtorSortsAllC_def:
  (CL_Cached_checkAbsCtorSortsAllC : CL_CheckMode -> CL_FEnv -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    (ctx:CL_NestCtx)
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    (os :: oss) =
    CL_StateT_bind (CL_Cached_checkAbsCtorSortsC mode fe ctx cs os) (\xr.
    CL_Cached_checkAbsCtorSortsAllC mode fe ctx css oss) /\
  (CL_Cached_checkAbsCtorSortsAllC : CL_CheckMode -> CL_FEnv -> CL_NestCtx -> (CL_ConstantVal # num) list list -> (CL_NestFieldKind list # CL_Expr) list list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    (ctx:CL_NestCtx)
    _
    _ =
    CL_StateT_pure ()
End

(* Lean: ConLeche.Expr.appHoleAt?  ConLeche/Cached/IndPositivity.lean:42-47 *)
Definition CL_Expr_appHoleAtQ_def:
  (CL_Expr_appHoleAtQ : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr option)
    f
    b
    (SUC k)
    a
    (CL_Expr_fvar j _) =
    (if j = b + k then case CL_Expr_phAppQ b a k of NONE => NONE | SOME p => f (FST p) (SND p) else NONE) /\
  (CL_Expr_appHoleAtQ : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr option)
    f
    b
    _
    a
    _ =
    NONE
End

(* Lean: ConLeche.Expr.constHoleAt?  ConLeche/Cached/IndPositivity.lean:49-54 *)
Definition CL_Expr_constHoleAtQ_def:
  (CL_Expr_constHoleAtQ : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> CL_Name -> CL_Level list -> CL_Expr option)
    f
    0
    c
    us =
    f c us /\
  (CL_Expr_constHoleAtQ : (CL_Name -> CL_Level list -> CL_Expr option) -> num -> CL_Name -> CL_Level list -> CL_Expr option)
    f
    (SUC _)
    c
    us =
    NONE
End

(* Lean: ConLeche.Expr.replaceAppsP  ConLeche/Cached/IndPositivity.lean:56-67 *)
Definition CL_Expr_replaceAppsP_def:
  CL_Expr_replaceAppsP f b n (CL_Expr_app a x) =
    CL_Option_getD (CL_Expr_appHoleAtQ f b n a x)
      (CL_Expr_mkApp (CL_Expr_replaceAppsP f b n a) (CL_Expr_replaceAppsP f b n x)) /\
  CL_Expr_replaceAppsP f b n (CL_Expr_const c us) =
    CL_Option_getD (CL_Expr_constHoleAtQ f n c us) (CL_Expr_const c us) /\
  CL_Expr_replaceAppsP f b n (CL_Expr_lam ty body) =
    CL_Expr_mkLam (CL_Expr_replaceAppsP f b n ty) (CL_Expr_replaceAppsP f b n body) /\
  CL_Expr_replaceAppsP f b n (CL_Expr_forallE ty body) =
    CL_Expr_mkForallE (CL_Expr_replaceAppsP f b n ty) (CL_Expr_replaceAppsP f b n body) /\
  CL_Expr_replaceAppsP f b n (CL_Expr_letE ty vall body) =
    CL_Expr_mkLetE (CL_Expr_replaceAppsP f b n ty) (CL_Expr_replaceAppsP f b n vall)
      (CL_Expr_replaceAppsP f b n body) /\
  CL_Expr_replaceAppsP f b n (CL_Expr_proj sn i sub) = CL_Expr_mkProj sn i (CL_Expr_replaceAppsP f b n sub) /\
  CL_Expr_replaceAppsP f b n (CL_Expr_bvar i) = CL_Expr_bvar i /\
  CL_Expr_replaceAppsP f b n (CL_Expr_fvar idx type) = CL_Expr_fvar idx type /\
  CL_Expr_replaceAppsP f b n (CL_Expr_sort u) = CL_Expr_sort u /\
  CL_Expr_replaceAppsP f b n (CL_Expr_lit l) = CL_Expr_lit l
End

(* Lean: ConLeche.Expr.replaceAppsC  ConLeche/Cached/IndPositivity.lean:117-119 *)
Definition CL_Expr_replaceAppsC_def:
  CL_Expr_replaceAppsC f b n e = CL_Expr_replaceAppsP f b n e
End

(* Lean: ConLeche.Cached.nestCanonCrestC  ConLeche/Cached/IndPositivity.lean:212-215 *)
Definition CL_Cached_nestCanonCrestC_def:
  CL_Cached_nestCanonCrestC names us n cty =
    OPTION_MAP (CL_Expr_replaceAppsC (CL_nestCanonSub names us n) 0 n)
      (CL_Expr_instPisWithC (CL_nestPhs n) cty)
End

(* Lean: ConLeche.Cached.nestCrestC  ConLeche/Cached/IndPositivity.lean:217-220 *)
Definition CL_Cached_nestCrestC_def:
  CL_Cached_nestCrestC names us ds holes cty =
    OPTION_MAP (CL_Expr_replaceFVarsC (CL_nestKeyMap ds holes))
      (CL_Cached_nestCanonCrestC names us (LENGTH ds) cty)
End

(* Lean: ConLeche.Cached.nestHoleImgC  ConLeche/Cached/IndPositivity.lean:198-210 *)
Definition CL_Cached_nestHoleImgC_def:
  CL_Cached_nestHoleImgC (ctx:CL_NestCtx) [] i =
    (if ctx.nP <= i /\ i < CL_NestCtx_hiAt ctx 0 then
       SOME
         (CL_Expr_mkAppN
            (CL_Expr_const (CL_List_getD ctx.names (i - ctx.nP) CL_Name_anonymous)
               (MAP CL_Level_param ctx.lps))
            ctx.params)
     else
       NONE) /\
  CL_Cached_nestHoleImgC (ctx:CL_NestCtx) ((h:CL_NestHole) :: (prog:CL_NestHole list)) i =
    (if i = CL_NestCtx_hiAt ctx (LENGTH prog) then
       SOME
         (CL_Expr_mkAppN (CL_Expr_const h.key.cname h.key.lvls)
            (MAP (CL_Expr_replaceFVarsC (CL_Cached_nestHoleImgC ctx prog)) h.key.ds))
     else
       CL_Cached_nestHoleImgC ctx prog i)
End

(* Lean: ConLeche.Cached.nestCtorNfC  ConLeche/Cached/IndPositivity.lean:273-278 *)
Definition CL_Cached_nestCtorNfC_def:
  CL_Cached_nestCtorNfC (ctx:CL_NestCtx) (prog:CL_NestHole list) us ds (cv:CL_ConstantVal) tel =
    (<| ctor := cv.name ; lvls := us ; ds := MAP (CL_Expr_replaceFVarsC (CL_Cached_nestHoleImgC ctx prog)) ds ; ty := CL_Expr_replaceFVarsC (CL_Cached_nestHoleImgC ctx prog) tel |> : CL_NestCtorNf)
End

(* Lean: ConLeche.Cached.nestFieldsC  ConLeche/Cached/IndPositivity.lean:256-271 *)
Definition CL_Cached_nestFieldsC_def:
  CL_Cached_nestFieldsC
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    base
    err
    0
    _
    cur
    st =
    CL_StateT_pure ([], ([], (cur, st))) /\
  CL_Cached_nestFieldsC
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    base
    err
    (SUC nF)
    j
    cur
    st =
    (case cur of
       CL_Expr_forallE a b =>
           CL_StateT_bind (rec prog (base + j) 0 a st) (\xx.
           let (k, (nd, st1)) = xx in
           CL_StateT_bind (CL_Cached_nestFieldsC rec prog base err nF (j + 1)
                (CL_Expr_instantiate1C b (CL_Expr_fvar (base + j) a) 0)
                st1) (\xx1.
           let (ks, (nds, (res, st2))) = xx1 in CL_StateT_pure (k :: ks, (nd :: nds, (res, st2)))))
     | _ => CL_StateT_throw err)
End

(* Lean: ConLeche.Cached.structUsedLaterC  ConLeche/Cached/IndPositivity.lean:280-284 *)
Definition CL_Cached_structUsedLaterC_def:
  CL_Cached_structUsedLaterC cty nP j <=>
    case CL_Expr_stripPis (nP + j + 1) cty of SOME (_, rest) => CL_Expr_hasLooseBVarBC 0 rest | NONE => F
End

(* Lean: ConLeche.Cached.nestCtorsC  ConLeche/Cached/IndPositivity.lean:286-327 *)
Definition CL_Cached_nestCtorsC_def:
  CL_Cached_nestCtorsC mode (ctx:CL_NestCtx) (fe:CL_FEnv) fuelOf
    (rec:num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    hi
    us
    ds
    names
    holes
    []
    st =
    CL_StateT_pure ([], st) /\
  CL_Cached_nestCtorsC mode (ctx:CL_NestCtx) (fe:CL_FEnv) fuelOf
    (rec:num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    hi
    us
    ds
    names
    holes
    (((cv:CL_ConstantVal), nF) :: (cs:(CL_ConstantVal # num) list))
    st =
    (let xdo_jp = (\xr.
              CL_StateT_bind (CL_unwrapOr
                   (CL_Cached_nestCrestC names us ds holes
                      (CL_Expr_instLevelParams cv.levelParams us cv.type))
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)"))) (\crest.
              CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F hi crest) (\ty.
              CL_StateT_bind (CL_Cached_ensureSortI mode fe F CL_checkFuel hi ty) (\xx.
              let FF = fuelOf crest in
              CL_StateT_bind (CL_Cached_nestFieldsC (rec FF) prog hi
                   (CL_CheckError_invalid
                      (CL_Str
                         "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)"))
                   nF
                   0
                   crest
                   st) (\xx1.
              let (ks, (nds, (cur, st1))) = xx1 in
              let tel = CL_Expr_closeTelescopeC nds hi cur in
              let xdo_jp = (\xr1.
                       let xdo_jp = (\xr2.
                                let st2 = <| keys := st1.keys ;
                                         active := st1.active ;
                                         ctorNfs := SNOC (CL_Cached_nestCtorNfC ctx prog us ds cv tel)
                                                    st1.ctorNfs |> in
                                CL_StateT_bind (CL_Cached_nestCtorsC mode ctx fe fuelOf rec prog hi us ds names holes cs
                                     st2) (\xx2.
                                let (os, st3) = xx2 in CL_StateT_pure ((ks, tel) :: os, st3))) in
                       if CL_nestResHead cur /\
                          EVERY (\x. ~CL_Expr_nestOccC ctx.names ctx.nP hi x) (CL_Expr_getAppArgsC cur) then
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
                                  CL_Char_ofNat 107])) (\xr2.
                         xdo_jp xr2)) in
              if EXISTS
                   (\i.
                      CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                      CL_Cached_structUsedLaterC tel 0 i)
                   (COUNT_LIST nF) then
                CL_StateT_bind (CL_StateT_throw
                     (CL_CheckError_invalid
                        (CL_Str
                           "nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)"))) (\xr1.
                xdo_jp xr1)
              else
                xdo_jp ()))))) in
     if CL_Name_nodup cv.levelParams then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str
                  "nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)"))) (\xr.
       xdo_jp xr))
End

(* Lean: ConLeche.Cached.familyKeyChecksC  ConLeche/Cached/IndPositivity.lean:185-191 *)
Definition CL_Cached_familyKeyChecksC_def:
  (CL_Cached_familyKeyChecksC : CL_CheckMode -> CL_FEnv -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    findQ
    d
    us
    ds
    [] =
    CL_StateT_pure () /\
  (CL_Cached_familyKeyChecksC : CL_CheckMode -> CL_FEnv -> (CL_Name -> CL_ConstantInfo option) -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    findQ
    d
    us
    ds
    (c :: cs) =
    CL_StateT_bind (CL_Cached_familyKeyCheckC mode fe findQ d c us ds) (\xr.
    CL_Cached_familyKeyChecksC mode fe findQ d us ds cs)
End

(* Lean: ConLeche.Cached.nestFrameC  ConLeche/Cached/IndPositivity.lean:337-349 *)
Definition CL_Cached_nestFrameC_def:
  CL_Cached_nestFrameC mode (ctx:CL_NestCtx) (fe:CL_FEnv)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    hi
    us
    ds
    nPc
    grp
    st =
    CL_StateT_bind (CL_Cached_familyKeyChecksC mode fe ctx.findQ hi us ds (MAP (\x. FST x) grp)) (\xr.
    let prog' = REVERSE
            (MAPi
               (\x x1.
                  let (c, ty) = x1 in
                  (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
               grp) ++
            prog in
    CL_StateT_bind (CL_nestGroupCtors ctx nPc (MAP (\x. FST x) grp)) (\(ctors:(CL_ConstantVal # num) list).
    CL_StateT_bind (CL_Cached_nestCtorsC mode ctx fe (\x. 0) (\x. rec) prog' (hi + LENGTH grp) us ds (MAP (\x. FST x) grp)
         (MAPi (\i x. let (_, ty) = x in CL_Expr_fvar (hi + i) ty) grp)
         ctors
         st) (\xx.
    let (_, st1) = xx in CL_StateT_pure st1)))
End

(* Lean: ConLeche.Cached.nestInstTypeC  ConLeche/Cached/IndPositivity.lean:222-254 *)
Definition CL_Cached_nestInstTypeC_def:
  CL_Cached_nestInstTypeC mode (ctx:CL_NestCtx) (fe:CL_FEnv) hi (key:CL_NestKey) =
    CL_StateT_bind (CL_unwrapOr
         (case ctx.findQ key.cname of SOME (CL_ConstantInfo_indInfo cv caps) => SOME (cv, caps) | _ => NONE)
         (CL_CheckError_internal (CL_Str "nested positivity: container vanished"))) (\(xx:CL_ConstantVal # CL_IndCaps).
    let ((cvC:CL_ConstantVal), (capsC:CL_IndCaps)) = xx in
    let xdo_jp = (\xr.
             CL_StateT_bind (CL_Cached_familyTelescopeC mode fe cvC capsC) (\tyC.
             let xdo_jp = (\xr1.
                      CL_StateT_bind (CL_unwrapOr
                           (CL_Expr_instPisWithC key.ds
                              (CL_Expr_instLevelParams cvC.levelParams key.lvls tyC))
                           (CL_CheckError_invalid
                              (CL_Str
                                 "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"))) (\ty.
                      let pb = CL_Expr_piBinders ty in
                      CL_StateT_bind (CL_unwrapOr (case SND pb of CL_Expr_sort s => SOME s | _ => NONE)
                           (CL_CheckError_invalid
                              (CL_Str
                                 "nested positivity: invalid nested inductive datatype, its type is not a telescope ending in a sort (official: type expected)"))) (\s.
                      let xdo_jp = (\xr2.
                               CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv s ctx.sort)) (\r.
                               let xdo_jp = (\xr3. CL_StateT_pure (LENGTH (FST pb), ty)) in
                               if r then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (CL_Str
                                            "nested positivity: mutually inductive types must live in the same universe"))) (\xr3.
                                 xdo_jp xr3))) in
                      if EXISTS (\b. CL_Expr_nestOccC ctx.names ctx.nP hi b) (FST pb) then
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "nested positivity: a container's index telescope mentions the block (official: unknown constant)"))) (\xr2.
                        xdo_jp xr2)
                      else
                        xdo_jp ()))) in
             if IS_SOME (CL_Expr_stripPis (LENGTH key.ds) tyC) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "nested positivity: invalid nested inductive datatype, its type does not bind its parameters (official: ill-formed inductive type)"))) (\xr1.
               xdo_jp xr1))) in
    if LENGTH key.lvls = LENGTH cvC.levelParams then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str
                 "nested positivity: incorrect number of universe levels for a nested inductive datatype (official: incorrect number of universe levels)"))) (\xr.
      xdo_jp xr))
End

(* Lean: ConLeche.Cached.nestGrowGroupC  ConLeche/Cached/IndPositivity.lean:329-335 *)
Definition CL_Cached_nestGrowGroupC_def:
  CL_Cached_nestGrowGroupC mode (ctx:CL_NestCtx) (fe:CL_FEnv) hi us ds [] grp = CL_StateT_pure grp /\
  CL_Cached_nestGrowGroupC mode (ctx:CL_NestCtx) (fe:CL_FEnv) hi us ds (c :: cs) grp =
    CL_StateT_bind (CL_Cached_nestInstTypeC mode ctx fe hi (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey)) (\xx.
    let (_, cty) = xx in CL_Cached_nestGrowGroupC mode ctx fe hi us ds cs (grp ++ [(c, cty)]))
End

(* Lean: ConLeche.Cached.nestContNewC  ConLeche/Cached/IndPositivity.lean:351-367 *)
Definition CL_Cached_nestContNewC_def:
  CL_Cached_nestContNewC mode (ctx:CL_NestCtx) (fe:CL_FEnv)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    kb
    n
    us
    ds
    nPc
    cty
    st =
    let wp = CL_nestWalkStack ctx prog ds in
    CL_StateT_bind (CL_Cached_nestGrowGroupC mode ctx fe (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds (CL_nestFrameMates ctx n)
         [(n, cty)]) (\grp.
    let act = st.active in
    let st1 = <| keys := st.keys ;
             active := (MAP (\p. (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey)) grp ++ act) ;
             ctorNfs := st.ctorNfs |> in
    CL_StateT_bind (CL_Cached_nestFrameC mode ctx fe rec wp (CL_NestCtx_hiAt ctx (LENGTH wp)) us ds nPc grp st1) (\st2.
    CL_StateT_pure
      (CL_NestFieldKind_nested (kb <> 0),
       <| keys := (if EVERY (\x. CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds then
                   CL_nestAcceptGroup us ds grp st2.keys
                 else
                   st2.keys) ;
          active := act ;
          ctorNfs := st2.ctorNfs |>)))
End

(* Lean: ConLeche.Cached.nestContKeyC  ConLeche/Cached/IndPositivity.lean:369-380 *)
Definition CL_Cached_nestContKeyC_def:
  CL_Cached_nestContKeyC mode (ctx:CL_NestCtx) (fe:CL_FEnv)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    kb
    n
    us
    ds
    nPc
    cty
    st =
    if MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.active then
      CL_StateT_throw
        (CL_CheckError_invalid
           (CL_Str
              "nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)"))
    else if EVERY (\x. CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds /\
       MEM (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) st.keys then
      CL_StateT_pure (CL_NestFieldKind_nested (kb <> 0), st)
    else
      CL_Cached_nestContNewC mode ctx fe rec prog kb n us ds nPc cty st
End

(* Lean: ConLeche.Cached.nestContC  ConLeche/Cached/IndPositivity.lean:382-400 *)
Definition CL_Cached_nestContC_def:
  CL_Cached_nestContC mode (ctx:CL_NestCtx) (fe:CL_FEnv)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (prog:CL_NestHole list)
    kb
    n
    us
    args
    st =
    CL_StateT_bind (CL_unwrapOr (CL_nestContainer ctx n) CL_nestNonValid) (\(q:num # (CL_ConstantVal # num) list).
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               CL_StateT_bind (CL_Cached_nestInstTypeC mode ctx fe (CL_NestCtx_hiAt ctx (LENGTH prog))
                                    (<| cname := n ; lvls := us ; ds := TAKE (FST q) args |> : CL_NestKey)) (\ni.
                               let xdo_jp = (\xr3.
                                        CL_Cached_nestContKeyC mode ctx fe rec prog kb n us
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
                                            "nested positivity: type expected (a container instance that is not fully applied)"))) (\xr3.
                                 xdo_jp xr3))) in
                      if EVERY
                           (\x. CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog))
                           (TAKE (FST q) args) then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "nested positivity: nested inductive datatypes parameters cannot contain local variables"))) (\xr2.
                        xdo_jp xr2)) in
             if n = CL_quotName then
               CL_StateT_bind (CL_StateT_throw CL_nestNonValid) (\xr1. xdo_jp xr1)
             else
               xdo_jp ()) in
    if LENGTH args < FST q \/
       ~EVERY (\x. ~CL_Expr_nestOccC ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
          (DROP (FST q) args) then
      CL_StateT_bind (CL_StateT_throw CL_nestNonValid) (\xr. xdo_jp xr)
    else
      xdo_jp ())
End

(* Lean: ConLeche.Cached.nestPosC  ConLeche/Cached/IndPositivity.lean:402-438 *)
Definition CL_Cached_nestPosC_def:
  CL_Cached_nestPosC mode (fe:CL_FEnv) (ctx:CL_NestCtx) 0 _ _ _ _ _ =
    CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "nested positivity: fuel")) /\
  CL_Cached_nestPosC mode (fe:CL_FEnv) (ctx:CL_NestCtx) (SUC fuel) (prog:CL_NestHole list) dep kb e st =
    (let hi = CL_NestCtx_hiAt ctx (LENGTH prog) in
     CL_StateT_bind (CL_Cached_whnfI mode fe F CL_checkFuel dep e) (\w.
     if ~CL_Expr_nestOccC ctx.names ctx.nP hi w then
       CL_StateT_pure
         (CL_NestFieldKind_ordinary, (if CL_Expr_nestOccC ctx.names ctx.nP hi e then w else e, st))
     else
       case w of
         CL_Expr_forallE a b =>
             (let xdo_jp = (\xr.
                       CL_StateT_bind (CL_Cached_nestPosC mode fe ctx fuel prog (dep + 1) (kb + 1)
                            (CL_Expr_instantiate1C b (CL_Expr_fvar dep a) 0)
                            st) (\xx.
                       let (k, (nb, st1)) = xx in
                       CL_StateT_pure (k, (CL_Expr_forallE a (CL_Expr_abstract1C nb dep 0), st1)))) in
              if CL_Expr_nestOccC ctx.names ctx.nP hi a then
                CL_StateT_bind (CL_StateT_throw
                     (CL_CheckError_invalid
                        (CL_Str "nested positivity: non positive occurrence of the datatypes being declared"))) (\xr.
                xdo_jp xr)
              else
                xdo_jp ())
       | _ =>
             (let args = CL_Expr_getAppArgsC w in
              case CL_Expr_getAppFn w of
                CL_Expr_fvar i _ =>
                    (case CL_nestHoleAt ctx prog i of
                       SOME (h:CL_NestHole) =>
                           (if EVERY (\x. ~CL_Expr_nestOccC ctx.names ctx.nP hi x) args /\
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
                    (let xdo_jp = (\xr.
                              CL_StateT_bind (CL_Cached_nestContC mode ctx fe (CL_Cached_nestPosC mode fe ctx fuel) prog
                                   kb
                                   n
                                   us
                                   args
                                   st) (\xx.
                              let (k, st1) = xx in CL_StateT_pure (k, (w, st1)))) in
                     if MEM n ctx.names then
                       CL_StateT_bind (CL_StateT_throw CL_nestNonValid) (\xr. xdo_jp xr)
                     else
                       xdo_jp ())
              | _ => CL_StateT_throw CL_nestNonValid)))
End

(* Lean: ConLeche.Cached.whnfWalkFuelC  ConLeche/Cached/IndPositivity.lean:195-196 *)
Definition CL_Cached_whnfWalkFuelC_def:
  CL_Cached_whnfWalkFuelC e = CL_Expr_depthC e + CL_fuelSlack
End

(* Lean: ConLeche.Cached.nestRootC  ConLeche/Cached/IndPositivity.lean:473-482 *)
Definition CL_Cached_nestRootC_def:
  CL_Cached_nestRootC mode (fe:CL_FEnv) (ctx:CL_NestCtx) holes [] st = CL_StateT_pure ([], st) /\
  CL_Cached_nestRootC mode (fe:CL_FEnv) (ctx:CL_NestCtx) holes
    ((cs:(CL_ConstantVal # num) list) :: (css:(CL_ConstantVal # num) list list))
    st =
    CL_StateT_bind (CL_Cached_nestCtorsC mode ctx fe CL_Cached_whnfWalkFuelC (CL_Cached_nestPosC mode fe ctx) []
         (CL_NestCtx_hiAt ctx 0)
         (MAP CL_Level_param ctx.lps)
         ctx.params
         ctx.names
         holes
         cs
         st) (\xx.
    let (oo, st1) = xx in
    CL_StateT_bind (CL_Cached_nestRootC mode fe ctx holes css st1) (\xx1.
    let (os, st2) = xx1 in CL_StateT_pure (oo :: os, st2)))
End

(* Lean: ConLeche.Cached.nestRootCanonC  ConLeche/Cached/IndPositivity.lean:447-450 *)
Definition CL_Cached_nestRootCanonC_def:
  CL_Cached_nestRootCanonC (ctx:CL_NestCtx) (cv:CL_ConstantVal) =
    CL_Cached_nestCanonCrestC ctx.names (MAP CL_Level_param ctx.lps) ctx.nP
      (CL_Expr_instLevelParams cv.levelParams (MAP CL_Level_param ctx.lps) cv.type)
End

(* Lean: ConLeche.Cached.piDomsOccC  ConLeche/Cached/IndPositivity.lean:452-456 *)
Definition CL_Cached_piDomsOccC_def:
  (CL_Cached_piDomsOccC names lo hi 0 _ <=> F) /\
  (CL_Cached_piDomsOccC names lo hi (SUC n) (CL_Expr_forallE d b) <=>
     CL_Expr_nestOccC names lo hi d \/ CL_Cached_piDomsOccC names lo hi n b) /\
  (CL_Cached_piDomsOccC names lo hi (SUC _) _ <=> F)
End

(* Lean: ConLeche.Cached.nestUniformOkC  ConLeche/Cached/IndPositivity.lean:458-463 *)
Definition CL_Cached_nestUniformOkC_def:
  CL_Cached_nestUniformOkC (ctx:CL_NestCtx) (cv:CL_ConstantVal) <=>
    ~CL_Cached_piDomsOccC ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) ctx.nP cv.type /\
    (case CL_Cached_nestRootCanonC ctx cv of
       SOME crest => ~CL_Expr_nestOccC ctx.names 0 0 crest
     | NONE => F)
End

(* Lean: ConLeche.Cached.nestUniformC  ConLeche/Cached/IndPositivity.lean:465-471 *)
Definition CL_Cached_nestUniformC_def:
  (CL_Cached_nestUniformC : CL_NestCtx -> (CL_ConstantVal # num) list list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    (ctorss:(CL_ConstantVal # num) list list) =
    case CL_List_findSomeQ (\(x:(CL_ConstantVal # num) list). FIND (\(x1:CL_ConstantVal # num). ~CL_Cached_nestUniformOkC ctx (FST x1)) x) ctorss of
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

(* Lean: ConLeche.Cached.checkBlockPositivityC  ConLeche/Cached/IndPositivity.lean:563-571 *)
Definition CL_Cached_checkBlockPositivityC_def:
  CL_Cached_checkBlockPositivityC mode (fe:CL_FEnv) findQ (p:CL_BlockShape) =
    CL_StateT_bind (CL_Cached_blockNestCtxC p findQ) (\(xx:CL_NestCtx # CL_Expr list).
    let ((ctx:CL_NestCtx), holes) = xx in
    CL_StateT_bind (CL_Cached_nestUniformC ctx (CL_BlockShape_memberCtors p)) (\xr.
    CL_StateT_bind (CL_Cached_nestRootC mode fe ctx holes (CL_BlockShape_memberCtors p)
         <| keys := [] ; active := [] ; ctorNfs := [] |>) (\xx1.
    let (outs, st) = xx1 in
    CL_StateT_bind (CL_Cached_checkAbsCtorSortsAllC mode fe ctx (CL_BlockShape_memberCtors p) outs) (\xr1.
    CL_StateT_pure (outs, st)))))
End

(* Lean: ConLeche.Cached.nestSeedOfC  ConLeche/Cached/IndPositivity.lean:484-490 *)
Definition CL_Cached_nestSeedOfC_def:
  (CL_Cached_nestSeedOfC : CL_NestCtx -> CL_Expr list -> CL_Name -> CL_Level list -> CL_Expr list -> num -> CL_NestKey # num)
    (ctx:CL_NestCtx)
    holes
    II
    us
    ds
    nPc =
    ((<| cname := II ; lvls := us ; ds := MAP (\x. CL_Expr_replaceFVarsC (CL_nestKeyMap ctx.params holes) (CL_Expr_replaceAppsC (CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP) 0 ctx.nP x)) ds |> : CL_NestKey),
     nPc)
End

(* Lean: ConLeche.Cached.classSeedsC  ConLeche/Cached/IndPositivity.lean:557-561 *)
Definition CL_Cached_classSeedsC_def:
  CL_Cached_classSeedsC (ctx:CL_NestCtx) holes (Ms:CL_TargetMajor list) =
    CL_List_filterMap
      (\(M:CL_TargetMajor).
         if IS_NONE M.member then SOME (CL_Cached_nestSeedOfC ctx holes M.ind M.lvls M.ds M.nPc) else NONE)
      Ms
End

(* Lean: ConLeche.Cached.nestSeedsC  ConLeche/Cached/IndPositivity.lean:492-501 *)
Definition CL_Cached_nestSeedsC_def:
  CL_Cached_nestSeedsC mode (fe:CL_FEnv) (ctx:CL_NestCtx) [] st = CL_StateT_pure st /\
  CL_Cached_nestSeedsC mode (fe:CL_FEnv) (ctx:CL_NestCtx)
    (((key:CL_NestKey), nPc) :: (ks:(CL_NestKey # num) list))
    st =
    (let FF = FOLDL (\a d. MAX a (CL_Cached_whnfWalkFuelC d)) CL_fuelSlack key.ds in
     CL_StateT_bind (CL_Cached_nestInstTypeC mode ctx fe (CL_NestCtx_hiAt ctx 0) key) (\xx.
     let (_, cty) = xx in
     CL_StateT_bind (CL_Cached_nestContKeyC mode ctx fe (CL_Cached_nestPosC mode fe ctx FF) [] 0 key.cname key.lvls key.ds
          nPc
          cty
          st) (\xx1.
     let (_, st1) = xx1 in CL_Cached_nestSeedsC mode fe ctx ks st1)))
End
