Theory CLT3_Kernel_Inductives_Positivity
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.NestCtorNf  ConLeche/Kernel/Inductives/Positivity.lean:354-374 *)
Datatype:
  CL_NestCtorNf = <|
    ctor : CL_Name ;
    lvls : CL_Level list ;
    ds : CL_Expr list ;
    ty : CL_Expr
  |>
End

(* Lean: ConLeche.NestFieldKind  ConLeche/Kernel/Inductives/Positivity.lean:331-341 *)
Datatype:
  CL_NestFieldKind =
    CL_NestFieldKind_ordinary
  | CL_NestFieldKind_recursive num
  | CL_NestFieldKind_reflexive num
  | CL_NestFieldKind_inProgress
  | CL_NestFieldKind_nested bool
End

(* Lean: ConLeche.NestCtx  ConLeche/Kernel/Inductives/Positivity.lean:376-389 *)
Datatype:
  CL_NestCtx = <|
    names : CL_Name list ;
    lps : CL_Name list ;
    nP : num ;
    nIdxs : num list ;
    params : CL_Expr list ;
    sort : CL_Level ;
    findQ : CL_Name -> CL_ConstantInfo option ;
    formers : CL_ConstantVal list
  |>
End

(* Lean: ConLeche.nestCtorEntry  ConLeche/Kernel/Inductives/Positivity.lean:419-430 *)
Definition CL_nestCtorEntry_def:
  CL_nestCtorEntry CC (CL_ConstantInfo_ctorInfo cv nPc nF _) =
    (case CL_Expr_stripPis (nPc + nF) cv.type of
       SOME (_, body) =>
           (case CL_Expr_getAppFn body of
              CL_Expr_const n _ => (if n = CC then SOME (cv, (nPc, nF)) else NONE)
            | _ => NONE)
     | NONE => NONE) /\
  CL_nestCtorEntry CC _ = NONE
End

(* Lean: ConLeche.nestContainer  ConLeche/Kernel/Inductives/Positivity.lean:432-447 *)
Definition CL_nestContainer_def:
  CL_nestContainer (ctx:CL_NestCtx) CC =
    case ctx.findQ CC of
      SOME (CL_ConstantInfo_indInfo _ caps) =>
          (let cs = CL_List_filterMap (\n. case ctx.findQ n of NONE => NONE | SOME v => CL_nestCtorEntry CC v)
                   caps.ctors in
           case cs of
             [] => SOME (caps.nparams, [])
           | (_, (nPc, _)) :: _ =>
                 SOME (nPc, MAP (\(c:CL_ConstantVal # (num # num)). (FST c, SND (SND c))) cs))
    | _ => NONE
End

(* Lean: ConLeche.NestCtx.hiAt  ConLeche/Kernel/Inductives/Positivity.lean:453-456 *)
Definition CL_NestCtx_hiAt_def:
  CL_NestCtx_hiAt (ctx:CL_NestCtx) nff = ctx.nP + LENGTH ctx.names + nff
End

(* Lean: ConLeche.Expr.phApp?  ConLeche/Kernel/Inductives/Positivity.lean:527-533 *)
Definition CL_Expr_phAppQ_def:
  CL_Expr_phAppQ b (CL_Expr_const c us) 0 = SOME (c, us) /\
  CL_Expr_phAppQ b (CL_Expr_app f (CL_Expr_fvar j _)) (SUC n) =
    (if j = b + n then CL_Expr_phAppQ b f n else NONE) /\
  CL_Expr_phAppQ b _ _ = NONE
End

(* Lean: ConLeche.nestCanonSub  ConLeche/Kernel/Inductives/Positivity.lean:562-568 *)
Definition CL_nestCanonSub_def:
  (CL_nestCanonSub : CL_Name list -> CL_Level list -> num -> CL_Name -> CL_Level list -> CL_Expr option)
    names
    us
    n
    c
    v =
    if v = us then
      OPTION_MAP (\m. CL_Expr_fvar (n + m) (CL_Expr_sort CL_Level_zero))
        (CL_List_findIdxQ (\x. x = c) names)
    else
      NONE
End

(* Lean: ConLeche.nestPhs  ConLeche/Kernel/Inductives/Positivity.lean:559-560 *)
Definition CL_nestPhs_def:
  CL_nestPhs n = MAP (\i. CL_Expr_fvar i (CL_Expr_sort CL_Level_zero)) (COUNT_LIST n)
End

(* Lean: ConLeche.nestKeyMap  ConLeche/Kernel/Inductives/Positivity.lean:577-581 *)
Definition CL_nestKeyMap_def:
  (CL_nestKeyMap : CL_Expr list -> CL_Expr list -> num -> CL_Expr option) ds holes i =
    if i < LENGTH ds then oEL i ds else oEL (i - LENGTH ds) holes
End

(* Lean: ConLeche.NestKey  ConLeche/Kernel/Inductives/Positivity.lean:279-286 *)
Datatype:
  CL_NestKey = <|
    cname : CL_Name ;
    lvls : CL_Level list ;
    ds : CL_Expr list
  |>
End

(* Lean: ConLeche.NestHole  ConLeche/Kernel/Inductives/Positivity.lean:288-296 *)
Datatype:
  CL_NestHole = <|
    key : CL_NestKey ;
    base : num ;
    nIdx : num
  |>
End

(* Lean: ConLeche.NestState  ConLeche/Kernel/Inductives/Positivity.lean:391-403 *)
Datatype:
  CL_NestState = <|
    keys : CL_NestKey list ;
    active : CL_NestKey list ;
    ctorNfs : CL_NestCtorNf list
  |>
End

(* Lean: ConLeche.nestResHead  ConLeche/Kernel/Inductives/Positivity.lean:635-642 *)
Definition CL_nestResHead_def:
  CL_nestResHead e <=> case CL_Expr_getAppFn e of CL_Expr_fvar _ _ => T | _ => F
End

(* Lean: ConLeche.nestNonValid  ConLeche/Kernel/Inductives/Positivity.lean:449-451 *)
Definition CL_nestNonValid_def:
  CL_nestNonValid =
    CL_CheckError_invalid (CL_Str "nested positivity: non valid occurrence of the datatypes being declared")
End

(* Lean: ConLeche.nestGroupCtors  ConLeche/Kernel/Inductives/Positivity.lean:739-751 *)
Definition CL_nestGroupCtors_def:
  (CL_nestGroupCtors : CL_NestCtx -> num -> CL_Name list -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # num) list # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    nPc
    [] =
    CL_StateT_pure [] /\
  (CL_nestGroupCtors : CL_NestCtx -> num -> CL_Name list -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # num) list # CL_Cached_CState) CL_Except)
    (ctx:CL_NestCtx)
    nPc
    (c :: cs) =
    CL_StateT_bind (CL_unwrapOr (CL_nestContainer ctx c) CL_nestNonValid) (\(q:num # (CL_ConstantVal # num) list).
    let (nPc', (ctors:(CL_ConstantVal # num) list)) = q in
    let xdo_jp = (\xr.
             CL_StateT_bind (CL_nestGroupCtors ctx nPc cs) (\(rest:(CL_ConstantVal # num) list).
             CL_StateT_pure (ctors ++ rest))) in
    if nPc' = nPc \/ NULL ctors then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str
                 "nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)"))) (\xr.
      xdo_jp xr))
End

(* Lean: ConLeche.nestAcceptGroup  ConLeche/Kernel/Inductives/Positivity.lean:777-784 *)
Definition CL_nestAcceptGroup_def:
  (CL_nestAcceptGroup : CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> CL_NestKey list -> CL_NestKey list)
    us
    ds
    []
    (keys:CL_NestKey list) =
    keys /\
  (CL_nestAcceptGroup : CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> CL_NestKey list -> CL_NestKey list)
    us
    ds
    ((c, _) :: rest)
    (keys:CL_NestKey list) =
    CL_nestAcceptGroup us ds rest
      (if MEM (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) keys then
         keys
       else
         SNOC (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) keys)
End

(* Lean: ConLeche.nestBlockOf  ConLeche/Kernel/Inductives/Positivity.lean:753-758 *)
Definition CL_nestBlockOf_def:
  CL_nestBlockOf (ctx:CL_NestCtx) CC =
    case ctx.findQ CC of SOME (CL_ConstantInfo_indInfo _ caps) => caps.all | _ => []
End

(* Lean: ConLeche.nestFrameMates  ConLeche/Kernel/Inductives/Positivity.lean:760-766 *)
Definition CL_nestFrameMates_def:
  CL_nestFrameMates (ctx:CL_NestCtx) CC = FILTER (\x. x <> CC) (CL_List_eraseDups (CL_nestBlockOf ctx CC))
End

(* Lean: ConLeche.nestWalkStack  ConLeche/Kernel/Inductives/Positivity.lean:810-814 *)
Definition CL_nestWalkStack_def:
  CL_nestWalkStack (ctx:CL_NestCtx) (prog:CL_NestHole list) ds =
    if EVERY (\x. CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds then [] else prog
End

(* Lean: ConLeche.NestCtx.rootHoles  ConLeche/Kernel/Inductives/Positivity.lean:458-462 *)
Definition CL_NestCtx_rootHoles_def:
  CL_NestCtx_rootHoles (ctx:CL_NestCtx) =
    MAPi
      (\t n.
         (<| key := (<| cname := n ; lvls := MAP CL_Level_param ctx.lps ; ds := ctx.params |> : CL_NestKey) ; base := ctx.nP ; nIdx := CL_List_getD ctx.nIdxs t 0 |> : CL_NestHole))
      ctx.names
End

(* Lean: ConLeche.nestHoleAt  ConLeche/Kernel/Inductives/Positivity.lean:464-469 *)
Definition CL_nestHoleAt_def:
  CL_nestHoleAt (ctx:CL_NestCtx) (prog:CL_NestHole list) i =
    if ctx.nP <= i then oEL (i - ctx.nP) (CL_NestCtx_rootHoles ctx ++ REVERSE prog) else NONE
End

(* Lean: ConLeche.fuelSlack  ConLeche/Kernel/Inductives/Positivity.lean:313-314 *)
Definition CL_fuelSlack_def:
  CL_fuelSlack = 1024
End

(* Lean: ConLeche.NestFieldKind.flat  ConLeche/Kernel/Inductives/Positivity.lean:343-346 *)
Definition CL_NestFieldKind_flat_def:
  (CL_NestFieldKind_flat CL_NestFieldKind_ordinary <=> T) /\
  (CL_NestFieldKind_flat (CL_NestFieldKind_recursive _) <=> T) /\
  (CL_NestFieldKind_flat (CL_NestFieldKind_reflexive _) <=> T) /\
  (CL_NestFieldKind_flat _ <=> F)
End

(* Lean: ConLeche.nestKindsFlat  ConLeche/Kernel/Inductives/Positivity.lean:348-352 *)
Definition CL_nestKindsFlat_def:
  CL_nestKindsFlat ks <=> EVERY (\x. EVERY (\x1. EVERY CL_NestFieldKind_flat x1) x) ks
End

(* Lean: ConLeche.memberIdxAt?  ConLeche/Kernel/Inductives/Positivity.lean:41-47 *)
Definition CL_memberIdxAtQ_def:
  CL_memberIdxAtQ names lvls (CL_Expr_const n us) =
    (if us = lvls then CL_List_findIdxQ (\x. x = n) names else NONE) /\
  CL_memberIdxAtQ names lvls _ = NONE
End
