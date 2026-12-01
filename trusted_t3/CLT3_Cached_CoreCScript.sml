Theory CLT3_Cached_CoreC
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Name CLT3_Kernel_PropRead CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Kernel_PropRead CLT_Kernel_PropWhen
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.memoEI  ConLeche/Cached/CoreC.lean:369-387 *)
Definition CL_Cached_memoEI_def:
  CL_Cached_memoEI (get':CL_Cached_CState -> (CL_Expr |-> CL_Expr))
    (set':CL_Cached_CState -> (CL_Expr |-> CL_Expr) -> CL_Cached_CState)
    (f:num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    d
    e =
    CL_StateT_bind CL_StateT_get (\(r:CL_Cached_CState).
    case FLOOKUP (get' r) e of
      SOME r1 => CL_StateT_pure r1
    | NONE =>
          CL_StateT_bind (f d e) (\r1.
          CL_StateT_bind (CL_StateT_modify
               (\(st:CL_Cached_CState).
                  let mp = get' st in let st1 = set' st FEMPTY in set' st1 (mp |+ (e, r1)))) (\xr.
          CL_StateT_pure r1)))
End

(* Lean: ConLeche.Cached.unfoldDefinitionI  ConLeche/Cached/CoreC.lean:40-56 *)
Definition CL_Cached_unfoldDefinitionI_def:
  CL_Cached_unfoldDefinitionI (fe:CL_FEnv) e =
    case CL_Expr_getAppFn e of
      CL_Expr_const n us =>
          CL_StateT_bind (CL_StateT_pure n) (\nm.
          case CL_FEnv_findQ fe nm of
            SOME (CL_ConstantInfo_defnInfo cv _ _) =>
                (if LENGTH us = LENGTH cv.levelParams then
                   CL_StateT_bind (CL_Cached_constValAtM fe n nm us) (\v.
                   CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
                   CL_StateT_bind (CL_Cached_mkAppNM v args) (\r. CL_StateT_pure (SOME r))))
                 else
                   CL_StateT_pure NONE)
          | _ => CL_StateT_pure NONE)
    | _ => CL_StateT_pure NONE
End

(* Lean: ConLeche.Cached.pushKey  ConLeche/Cached/CoreC.lean:338-341 *)
Definition CL_Cached_pushKey_def:
  (CL_Cached_pushKey : bool -> CL_Expr -> CL_Expr list -> CL_Expr list) b e pend =
    if b then e :: pend else pend
End

(* Lean: ConLeche.Cached.pushCheapKey  ConLeche/Cached/CoreC.lean:343-347 *)
Definition CL_Cached_pushCheapKey_def:
  (CL_Cached_pushCheapKey : bool -> bool -> CL_Expr -> CL_Expr list -> CL_Expr list) safe b e pendC =
    if safe then CL_Cached_pushKey b e pendC else []
End

(* Lean: ConLeche.Cached.storeChain  ConLeche/Cached/CoreC.lean:326-336 *)
Definition CL_Cached_storeChain_def:
  CL_Cached_storeChain (st:CL_Cached_CState) pend pendC v =
    let mp = st.whnfCoreC in
    let st1 = (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := FEMPTY ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := st.inferC ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState) in
    let st2 = (<| constTyAt := st1.constTyAt ; constValAt := st1.constValAt ; ruleBodyAt := st1.ruleBodyAt ; whnfCoreC := FOLDL (\m k. m |+ (k, v)) mp pend ; whnfCoreCheapC := st1.whnfCoreCheapC ; whnfC := st1.whnfC ; inferC := st1.inferC ; inferIOC := st1.inferIOC ; defeqC := st1.defeqC ; lsimpC := st1.lsimpC ; lnzC := st1.lnzC ; eqvC := st1.eqvC ; instC := st1.instC ; eagerMemos := st1.eagerMemos ; maxNatSize := st1.maxNatSize |> : CL_Cached_CState) in
    let mc = st2.whnfCoreCheapC in
    let st3 = (<| constTyAt := st2.constTyAt ; constValAt := st2.constValAt ; ruleBodyAt := st2.ruleBodyAt ; whnfCoreC := st2.whnfCoreC ; whnfCoreCheapC := FEMPTY ; whnfC := st2.whnfC ; inferC := st2.inferC ; inferIOC := st2.inferIOC ; defeqC := st2.defeqC ; lsimpC := st2.lsimpC ; lnzC := st2.lnzC ; eqvC := st2.eqvC ; instC := st2.instC ; eagerMemos := st2.eagerMemos ; maxNatSize := st2.maxNatSize |> : CL_Cached_CState) in
    (<| constTyAt := st3.constTyAt ; constValAt := st3.constValAt ; ruleBodyAt := st3.ruleBodyAt ; whnfCoreC := st3.whnfCoreC ; whnfCoreCheapC := FOLDL (\m k. m |+ (k, v)) mc pendC ; whnfC := st3.whnfC ; inferC := st3.inferC ; inferIOC := st3.inferIOC ; defeqC := st3.defeqC ; lsimpC := st3.lsimpC ; lnzC := st3.lnzC ; eqvC := st3.eqvC ; instC := st3.instC ; eagerMemos := st3.eagerMemos ; maxNatSize := st3.maxNatSize |> : CL_Cached_CState)
End

(* Lean: ConLeche.Cached.storeChainI  ConLeche/Cached/CoreC.lean:349-353 *)
Definition CL_Cached_storeChainI_def:
  (CL_Cached_storeChainI : bool -> CL_Expr list -> CL_Expr list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    cheap
    pend
    pendC
    v =
    if cheap \/ NULL pend then
      CL_StateT_pure ()
    else
      CL_StateT_modify (\(st:CL_Cached_CState). CL_Cached_storeChain st pend pendC v)
End

(* Lean: ConLeche.Cached.isStuckHeadC  ConLeche/Cached/CoreC.lean:208-212 *)
Definition CL_Cached_isStuckHeadC_def:
  (CL_Cached_isStuckHeadC (CL_Expr_sort _) <=> T) /\
  (CL_Cached_isStuckHeadC (CL_Expr_fvar _ _) <=> T) /\
  (CL_Cached_isStuckHeadC (CL_Expr_forallE _ _) <=> T) /\
  (CL_Cached_isStuckHeadC (CL_Expr_const _ _) <=> T) /\
  (CL_Cached_isStuckHeadC (CL_Expr_lit _) <=> T) /\
  (CL_Cached_isStuckHeadC _ <=> F)
End

(* Lean: ConLeche.Cached.whnfCoreCheapSafeC  ConLeche/Cached/CoreC.lean:312-324 *)
Definition CL_Cached_whnfCoreCheapSafeC_def:
  (CL_Cached_whnfCoreCheapSafeC h (CL_Expr_app _ _) <=>
     (case h of CL_Expr_lam _ _ => T | h1 => CL_Cached_isStuckHeadC h1)) /\
  (CL_Cached_whnfCoreCheapSafeC h (CL_Expr_letE _ _ _) <=> T) /\
  (CL_Cached_whnfCoreCheapSafeC h _ <=> F)
End

(* Lean: ConLeche.Cached.whnfCoreEasy  ConLeche/Cached/CoreC.lean:279-287 *)
Definition CL_Cached_whnfCoreEasy_def:
  (CL_Cached_whnfCoreEasy (CL_Expr_sort _) <=> T) /\
  (CL_Cached_whnfCoreEasy (CL_Expr_fvar _ _) <=> T) /\
  (CL_Cached_whnfCoreEasy (CL_Expr_forallE _ _) <=> T) /\
  (CL_Cached_whnfCoreEasy (CL_Expr_lam _ _) <=> T) /\
  (CL_Cached_whnfCoreEasy (CL_Expr_const _ _) <=> T) /\
  (CL_Cached_whnfCoreEasy (CL_Expr_lit _) <=> T) /\
  (CL_Cached_whnfCoreEasy _ <=> F)
End

(* Lean: ConLeche.Cached.whnfCoreKeyC  ConLeche/Cached/CoreC.lean:289-300 *)
Definition CL_Cached_whnfCoreKeyC_def:
  (CL_Cached_whnfCoreKeyC h (CL_Expr_app _ _) <=> ~CL_Cached_isStuckHeadC h) /\
  (CL_Cached_whnfCoreKeyC h (CL_Expr_proj _ _ _) <=> T) /\
  (CL_Cached_whnfCoreKeyC h (CL_Expr_letE _ _ _) <=> T) /\
  (CL_Cached_whnfCoreKeyC h _ <=> F)
End

(* Lean: ConLeche.Cached.whnfCoreLookupI  ConLeche/Cached/CoreC.lean:355-359 *)
Definition CL_Cached_whnfCoreLookupI_def:
  (CL_Cached_whnfCoreLookupI : bool -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except)
    cheap
    e =
    CL_StateT_bind CL_StateT_get (\(st:CL_Cached_CState).
    if cheap then CL_StateT_pure (FLOOKUP st.whnfCoreCheapC e) else CL_StateT_pure (FLOOKUP st.whnfCoreC e))
End

(* Lean: ConLeche.Cached.getAppArgsArrGo  ConLeche/Cached/CoreC.lean:173-177 *)
Definition CL_Cached_getAppArgsArrGo_def:
  CL_Cached_getAppArgsArrGo (CL_Expr_app f a) (SUC i) acc = CL_Cached_getAppArgsArrGo f i (LUPDATE a i acc) /\
  CL_Cached_getAppArgsArrGo _ _ acc = acc
End

(* Lean: ConLeche.Cached.iotaNumArgs  ConLeche/Cached/CoreC.lean:138-142 *)
Definition CL_Cached_iotaNumArgs_def:
  CL_Cached_iotaNumArgs (CL_Expr_app f _) n = CL_Cached_iotaNumArgs f (n + 1) /\
  CL_Cached_iotaNumArgs _ n = n
End

(* Lean: ConLeche.Cached.getAppArgsArr  ConLeche/Cached/CoreC.lean:179-183 *)
Definition CL_Cached_getAppArgsArr_def:
  CL_Cached_getAppArgsArr e =
    CL_Cached_getAppArgsArrGo e (CL_Cached_iotaNumArgs e 0) (REPLICATE (CL_Cached_iotaNumArgs e 0) e)
End

(* Lean: ConLeche.Cached.projCertF  ConLeche/Cached/CoreC.lean:242-246 *)
Definition CL_Cached_projCertF_def:
  (CL_Cached_projCertF : CL_FEnv -> CL_Name -> CL_Expr list -> bool) (fe:CL_FEnv) c args <=>
    case CL_FEnv_findQ fe c of
      SOME (CL_ConstantInfo_ctorInfo cvC _ _ _) => CL_teleArityOk cvC.type args
    | _ => F
End

(* Lean: ConLeche.Cached.projCertAtF  ConLeche/Cached/CoreC.lean:248-251 *)
Definition CL_Cached_projCertAtF_def:
  (CL_Cached_projCertAtF : CL_FEnv -> bool -> CL_Name -> CL_Expr list -> bool) (fe:CL_FEnv) verified c args <=>
    if verified then CL_Cached_projCertF fe c args else T
End

(* Lean: ConLeche.Cached.mkAppRange  ConLeche/Cached/CoreC.lean:188-192 *)
Definition CL_Cached_mkAppRange_def:
  CL_Cached_mkAppRange f args i j =
    if i < j /\ i < LENGTH args then CL_Cached_mkAppRange (CL_Expr_app f (EL i args)) args (i + 1) j else f
Termination
  WF_REL_TAC ‘measure (\(f, args, i, j). j - i)’ >> rw []
End

(* Lean: ConLeche.Cached.betaPeelI  ConLeche/Cached/CoreC.lean:1107-1131 *)
Definition CL_Cached_betaPeelI_def:
  (CL_Cached_betaPeelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> num -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except)
    mode
    (fe:CL_FEnv)
    eager
    lv
    depth
    t
    s
    args
    i =
    if i < LENGTH args then
      case t of
        CL_Expr_lam _ body => CL_Cached_betaPeelI mode fe eager lv depth body s args (i + 1)
      | _ =>
            CL_StateT_bind (CL_StateT_pure (CL_Expr_instantiateRevRange t args s i 0)) (\e'.
            CL_StateT_pure (CL_WhnfStep_cont (CL_Cached_mkAppRange e' args i (LENGTH args))))
    else
      CL_StateT_bind (CL_StateT_pure (CL_Expr_instantiateRevRange t args s i 0)) (\e'.
      CL_StateT_pure (CL_WhnfStep_cont e'))
Termination
  WF_REL_TAC ‘measure (\(mode, fe, eager, lv, depth, t, s, args, i). LENGTH args - i)’ >> rw []
End

(* Lean: ConLeche.Cached.MajorView  ConLeche/Cached/CoreC.lean:214-221 *)
Datatype:
  CL_Cached_MajorView =
    CL_Cached_MajorView_ctor CL_Expr CL_Name (CL_Level list) CL_ConstantVal num num CL_Name
  | CL_Cached_MajorView_stuck CL_Expr
End

(* Lean: ConLeche.Cached.certAtI  ConLeche/Cached/CoreC.lean:84-87 *)
Definition CL_Cached_certAtI_def:
  CL_Cached_certAtI mode (c:CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) =
    if CL_CheckMode_verifiedChecks mode then c else CL_StateT_pure T
End

(* Lean: ConLeche.Cached.ctorHeadAgainstC  ConLeche/Cached/CoreC.lean:163-171 *)
Definition CL_Cached_ctorHeadAgainstC_def:
  CL_Cached_ctorHeadAgainstC (fe:CL_FEnv) c w =
    case CL_Expr_getAppFn w of
      CL_Expr_const d _ =>
          (if d = c then
             SOME T
           else
             case CL_FEnv_findQ fe d of SOME (CL_ConstantInfo_ctorInfo _ _ _ _) => SOME F | _ => NONE)
    | _ => NONE
End

(* Lean: ConLeche.Cached.ctorTargetC  ConLeche/Cached/CoreC.lean:144-157 *)
Definition CL_Cached_ctorTargetC_def:
  CL_Cached_ctorTargetC (fe:CL_FEnv) e =
    if CL_Expr_hasFvar e then
      NONE
    else
      case CL_Expr_getAppFn e of
        CL_Expr_const c _ =>
            (case CL_FEnv_findQ fe c of
               SOME (CL_ConstantInfo_ctorInfo _ cnP cnF TT) =>
                   (if TT <> CL_natName /\ CL_Cached_iotaNumArgs e 0 = cnP + cnF then
                      case CL_FEnv_findQ fe TT of
                        SOME (CL_ConstantInfo_indInfo _ caps) =>
                            (if caps.neverZero /\ ~caps.eta then SOME c else NONE)
                      | _ => NONE
                    else
                      NONE)
             | _ => NONE)
      | _ => NONE
End

(* Lean: ConLeche.Cached.ctorTargetForC  ConLeche/Cached/CoreC.lean:159-161 *)
Definition CL_Cached_ctorTargetForC_def:
  CL_Cached_ctorTargetForC (fe:CL_FEnv) eager oo e =
    if eager \/ ~CL_Expr_hasFvar oo then CL_Cached_ctorTargetC fe e else NONE
End

(* Lean: ConLeche.Cached.projNodesI  ConLeche/Cached/CoreC.lean:94-101 *)
Definition CL_Cached_projNodesI_def:
  (CL_Cached_projNodesI : CL_Name -> CL_Expr -> num list -> CL_Cached_CState -> (CL_CheckError, CL_Expr list # CL_Cached_CState) CL_Except)
    TT
    b
    [] =
    CL_StateT_pure [] /\
  (CL_Cached_projNodesI : CL_Name -> CL_Expr -> num list -> CL_Cached_CState -> (CL_CheckError, CL_Expr list # CL_Cached_CState) CL_Except)
    TT
    b
    (i :: rest) =
    CL_StateT_bind (CL_StateT_pure (CL_Expr_proj TT i b)) (\r.
    CL_StateT_bind (CL_Cached_projNodesI TT b rest) (\rs. CL_StateT_pure (r :: rs)))
End

(* Lean: ConLeche.Cached.unitLikeShapeF  ConLeche/Cached/CoreC.lean:103-124 *)
Definition CL_Cached_unitLikeShapeF_def:
  CL_Cached_unitLikeShapeF (fe:CL_FEnv) w =
    case CL_Expr_getAppFn w of
      CL_Expr_const SS us =>
          (case CL_FEnv_findQ fe SS of
             SOME (CL_ConstantInfo_indInfo cvS caps) =>
                 (if caps.eta /\ LENGTH us = LENGTH cvS.levelParams then
                    case CL_FEnv_findTableQ fe SS of
                      SOME (tbl:CL_ProjTable) =>
                          (if LENGTH (CL_Expr_getAppArgsC w) = tbl.numParams then
                             case CL_FEnv_findQ fe tbl.ctor of
                               SOME (CL_ConstantInfo_ctorInfo cvC _ _ _) =>
                                   OPTION_MAP
                                     (\body.
                                        (CL_Expr_instantiateRev body (CL_Expr_getAppArgsC w) 0,
                                         tbl.numFields))
                                     (CL_Expr_peelPis tbl.numParams
                                        (CL_Expr_instLevelParams cvC.levelParams us cvC.type))
                             | _ => NONE
                           else
                             NONE)
                    | NONE => NONE
                  else
                    NONE)
           | _ => NONE)
    | _ => NONE
End

(* Lean: ConLeche.Cached.memoBI  ConLeche/Cached/CoreC.lean:389-402 *)
Definition CL_Cached_memoBI_def:
  CL_Cached_memoBI
    (f:num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    d
    a
    b =
    CL_StateT_bind CL_StateT_get (\(r:CL_Cached_CState).
    case FLOOKUP r.defeqC (a, b) of
      SOME r1 => CL_StateT_pure r1
    | NONE =>
          CL_StateT_bind (f d a b) (\r1.
          CL_StateT_bind (CL_StateT_modify
               (\(st:CL_Cached_CState).
                  let mp = st.defeqC in
                  let st1 = (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := st.inferC ; inferIOC := st.inferIOC ; defeqC := FEMPTY ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState) in
                  (<| constTyAt := st1.constTyAt ; constValAt := st1.constValAt ; ruleBodyAt := st1.ruleBodyAt ; whnfCoreC := st1.whnfCoreC ; whnfCoreCheapC := st1.whnfCoreCheapC ; whnfC := st1.whnfC ; inferC := st1.inferC ; inferIOC := st1.inferIOC ; defeqC := (mp |+ ((a, b), r1)) ; lsimpC := st1.lsimpC ; lnzC := st1.lnzC ; eqvC := st1.eqvC ; instC := st1.instC ; eagerMemos := st1.eagerMemos ; maxNatSize := st1.maxNatSize |> : CL_Cached_CState))) (\xr.
          CL_StateT_pure r1)))
End

(* Lean: ConLeche.Cached.pushRange  ConLeche/Cached/CoreC.lean:194-197 *)
Definition CL_Cached_pushRange_def:
  (CL_Cached_pushRange : CL_Expr list -> CL_Expr list -> num -> num -> CL_Expr list) acc args i j =
    if i < j /\ i < LENGTH args then CL_Cached_pushRange (SNOC (EL i args) acc) args (i + 1) j else acc
Termination
  WF_REL_TAC ‘measure (\(acc, args, i, j). j - i)’ >> rw []
End

(* Lean: ConLeche.Cached.iotaVals  ConLeche/Cached/CoreC.lean:199-206 *)
Definition CL_Cached_iotaVals_def:
  (CL_Cached_iotaVals : CL_Expr list -> num -> CL_Expr list -> num -> CL_Expr list) args p margs q =
    CL_Cached_pushRange (CL_Cached_pushRange [] args 0 p) margs q (LENGTH margs)
End

(* Lean: ConLeche.Cached.pinArgsI  ConLeche/Cached/CoreC.lean:126-136 *)
Definition CL_Cached_pinArgsI_def:
  (CL_Cached_pinArgsI : CL_Name list -> CL_Level list -> CL_Expr list -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr list # CL_Cached_CState) CL_Except)
    lps
    us
    args
    t
    [] =
    CL_StateT_pure [] /\
  (CL_Cached_pinArgsI : CL_Name list -> CL_Level list -> CL_Expr list -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr list # CL_Cached_CState) CL_Except)
    lps
    us
    args
    t
    (p :: ps) =
    CL_StateT_bind (CL_StateT_pure p) (\praw.
    CL_StateT_bind (CL_Cached_instLevelParamsM lps us praw) (\pi.
    CL_StateT_bind (CL_Cached_instSpineM args t pi) (\r.
    CL_StateT_bind (CL_Cached_pinArgsI lps us args t ps) (\rs. CL_StateT_pure (r :: rs)))))
End

(* Lean: ConLeche.Cached.MajorView.expr  ConLeche/Cached/CoreC.lean:223-226 *)
Definition CL_Cached_MajorView_expr_def:
  CL_Cached_MajorView_expr (CL_Cached_MajorView_ctor e _ _ _ _ _ _) = e /\
  CL_Cached_MajorView_expr (CL_Cached_MajorView_stuck e) = e
End

(* Lean: ConLeche.Cached.MajorView.isCtor  ConLeche/Cached/CoreC.lean:228-231 *)
Definition CL_Cached_MajorView_isCtor_def:
  (CL_Cached_MajorView_isCtor (CL_Cached_MajorView_ctor _ _ _ _ _ _ _) <=> T) /\
  (CL_Cached_MajorView_isCtor (CL_Cached_MajorView_stuck _) <=> F)
End

(* Lean: ConLeche.Cached.litToCtorIfNatI  ConLeche/Cached/CoreC.lean:58-64 *)
Definition CL_Cached_litToCtorIfNatI_def:
  (CL_Cached_litToCtorIfNatI : CL_FEnv -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    (CL_Expr_lit (CL_Literal_natVal n)) =
    (if fe.natLit then
       CL_StateT_pure (CL_natLitToConstructor n)
     else
       CL_StateT_pure (CL_Expr_lit (CL_Literal_natVal n))) /\
  (CL_Cached_litToCtorIfNatI : CL_FEnv -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    e =
    CL_StateT_pure e
End

(* Lean: ConLeche.Cached.ctorViewC  ConLeche/Cached/CoreC.lean:233-240 *)
Definition CL_Cached_ctorViewC_def:
  CL_Cached_ctorViewC (fe:CL_FEnv) e =
    case CL_Expr_getAppFn e of
      CL_Expr_const cj usj =>
          (case CL_FEnv_findQ fe cj of
             SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) =>
                 CL_Cached_MajorView_ctor e cj usj cvj nP nF induct
           | _ => CL_Cached_MajorView_stuck e)
    | _ => CL_Cached_MajorView_stuck e
End

(* Lean: ConLeche.Cached.spineArg  ConLeche/Cached/CoreC.lean:185-186 *)
Definition CL_Cached_spineArg_def:
  CL_Cached_spineArg args i = CL_List_getD args i (CL_Expr_mkBvar 0)
End

(* Lean: ConLeche.Cached.whnfCoreStoresDone  ConLeche/Cached/CoreC.lean:302-310 *)
Definition CL_Cached_whnfCoreStoresDone_def:
  (CL_Cached_whnfCoreStoresDone key (CL_Expr_app f a) v <=> key /\ ~(v = CL_Expr_app f a)) /\
  (CL_Cached_whnfCoreStoresDone key _ v <=> key)
End

(* Lean: ConLeche.Cached.whnfEasy  ConLeche/Cached/CoreC.lean:361-367 *)
Definition CL_Cached_whnfEasy_def:
  (CL_Cached_whnfEasy (CL_Expr_sort _) <=> T) /\
  (CL_Cached_whnfEasy (CL_Expr_fvar _ _) <=> T) /\
  (CL_Cached_whnfEasy (CL_Expr_forallE _ _) <=> T) /\
  (CL_Cached_whnfEasy (CL_Expr_lit _) <=> T) /\
  (CL_Cached_whnfEasy _ <=> F)
End

(* Lean: ConLeche.Cached.inferLamsOutI  ConLeche/Cached/CoreC.lean:253-264 *)
Definition CL_Cached_inferLamsOutI_def:
  (CL_Cached_inferLamsOutI : num -> CL_Expr list -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    d
    []
    _
    cur =
    CL_StateT_pure cur /\
  (CL_Cached_inferLamsOutI : num -> CL_Expr list -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    d
    (tyo :: rest)
    j
    cur =
    CL_StateT_bind (CL_Cached_abstractRangeM tyo d j) (\tyAbs.
    CL_StateT_bind (CL_StateT_pure (CL_Expr_forallE tyAbs cur)) (\node.
    CL_Cached_inferLamsOutI d rest (j - 1) node))
End

(* Lean: ConLeche.Cached.inferPisOutI  ConLeche/Cached/CoreC.lean:266-277 *)
Definition CL_Cached_inferPisOutI_def:
  (CL_Cached_inferPisOutI : CL_Level list -> CL_Level -> CL_Cached_CState -> (CL_CheckError, CL_Level # CL_Cached_CState) CL_Except)
    []
    v =
    CL_StateT_pure v /\
  (CL_Cached_inferPisOutI : CL_Level list -> CL_Level -> CL_Cached_CState -> (CL_CheckError, CL_Level # CL_Cached_CState) CL_Except)
    (u :: rest)
    v =
    CL_StateT_bind (CL_StateT_pure (CL_Level_imax u v)) (\v'. CL_Cached_inferPisOutI rest v')
End

(* The five entry points of the mutual block at one fuel level (scaffolding of the stratified definition) *)
Datatype:
  CL_Cached_Knot = <|
    whnfCore : bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    whnf : num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    infer : bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    defeq : num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except ;
    defeqE : num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except
  |>
End

(* Lean: ConLeche.Cached.reduceNatI  ConLeche/Cached/CoreC.lean:446-500 *)
Definition CL_Cached_reduceNatI_open_def:
  CL_Cached_reduceNatI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    case e of
      CL_Expr_app f1 b =>
          (case f1 of
             CL_Expr_const c us =>
                 (case us of
                    _ :: _ => CL_StateT_pure NONE
                  | [] =>
                        CL_StateT_bind (CL_StateT_pure c) (\cn.
                        if cn = CL_natSuccName /\ fe.natLit then
                          CL_StateT_bind ((KK eager).whnf depth b) (\w.
                          CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w)) (\r.
                          case r of
                            SOME n =>
                                CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                                let xdo_jp = (\xr.
                                         CL_StateT_bind (CL_StateT_pure (CL_Expr_lit (CL_Literal_natVal (n + 1)))) (\r1.
                                         CL_StateT_pure (SOME r1))) in
                                if CL_Cached_natSizeBytes (n + 1) > maxNatSize then
                                  CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr.
                                  xdo_jp xr)
                                else
                                  xdo_jp ())
                          | NONE => CL_StateT_pure NONE))
                        else
                          CL_StateT_pure NONE))
           | CL_Expr_app f2 a =>
                 (case f2 of
                    CL_Expr_const c us =>
                        (case us of
                           _ :: _ => CL_StateT_pure NONE
                         | [] =>
                               (case CL_Cached_NatBinOp_ofNameQ c of
                                  SOME opp =>
                                      CL_StateT_bind ((KK eager).whnf depth a) (\w1.
                                      CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w1)) (\r.
                                      case r of
                                        SOME n1 =>
                                            CL_StateT_bind ((KK eager).whnf depth b) (\w2.
                                            CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w2)) (\r1.
                                            case r1 of
                                              SOME n2 =>
                                                  CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                                                  case CL_Cached_natOpRefusal maxNatSize opp n1 n2 of
                                                    SOME err => CL_StateT_throw err
                                                  | NONE =>
                                                        CL_StateT_bind (CL_StateT_pure
                                                             (CL_Cached_NatBinOp_result opp n1 n2)) (\x.
                                                        let xdo_jp = (\xr. CL_StateT_pure (SOME x)) in
                                                        if CL_Cached_natResultRefused maxNatSize opp x then
                                                          CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr.
                                                          xdo_jp xr)
                                                        else
                                                          xdo_jp ()))
                                            | NONE => CL_StateT_pure NONE))
                                      | NONE => CL_StateT_pure NONE))
                                | NONE => CL_StateT_pure NONE))
                  | _ => CL_StateT_pure NONE)
           | _ => CL_StateT_pure NONE)
    | _ => CL_StateT_pure NONE
End

(* Lean: ConLeche.Cached.iotaCertsFullIAux  ConLeche/Cached/CoreC.lean:502-526 *)
Definition CL_Cached_iotaCertsFullIAux_open_def:
  CL_Cached_iotaCertsFullIAux_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    case (x, x1, x2) of
      (_, _, []) => CL_StateT_pure T
    | (ty, acc, arg :: rest) =>
          (case ty of
             CL_Expr_forallE dom body =>
                 CL_StateT_bind (CL_Cached_instListM dom acc 0) (\dom'.
                 CL_StateT_bind ((KK eager).infer F depth arg) (\ta.
                 CL_StateT_bind ((KK eager).defeq depth ta dom') (\r.
                 if r then
                   CL_Cached_iotaCertsFullIAux_open KK mode fe eager lv depth body (arg :: acc) rest
                 else
                   CL_StateT_pure F)))
           | CL_Expr_bvar _ =>
                 (case acc of
                    [] => CL_StateT_pure F
                  | _ :: _ =>
                        CL_StateT_bind (CL_Cached_instListM ty acc 0) (\ty'.
                        CL_Cached_iotaCertsFullIAux_open KK mode fe eager lv depth ty' [] (arg :: rest)))
           | _ => CL_StateT_pure F)
Termination
  WF_REL_TAC ‘measure (\(KK, mode, fe, eager, lv, depth, ty, acc, args). 2 * LENGTH args + LENGTH acc)’ >> rw []
End

(* Lean: ConLeche.Cached.iotaCertsFullI  ConLeche/Cached/CoreC.lean:528-532 *)
Definition CL_Cached_iotaCertsFullI_open_def:
  CL_Cached_iotaCertsFullI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth ty args =
    CL_Cached_iotaCertsFullIAux_open KK mode fe eager lv depth ty [] args
End

(* Lean: ConLeche.Cached.defEqListI  ConLeche/Cached/CoreC.lean:534-543 *)
Definition CL_Cached_defEqListI_open_def:
  CL_Cached_defEqListI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth x x1 =
    case (x, x1) of
      ([], []) => CL_StateT_pure T
    | (a :: ass, b :: bs) =>
          CL_StateT_bind ((KK eager).defeq depth a b) (\r.
          if r then CL_Cached_defEqListI_open KK mode fe eager lv depth ass bs else CL_StateT_pure F)
    | (_, _) => CL_StateT_pure F
End

(* Lean: ConLeche.Cached.iotaIndexOkI  ConLeche/Cached/CoreC.lean:545-556 *)
Definition CL_Cached_iotaIndexOkI_open_def:
  CL_Cached_iotaIndexOkI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth mI rP cnP tyCtor
    margs
    idx =
    if mI = rP then
      CL_StateT_pure T
    else
      CL_StateT_bind (CL_Cached_piResidualM tyCtor margs) (\r.
      case r of
        SOME residual =>
            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC residual)) (\resArgs.
            CL_Cached_defEqListI_open KK mode fe eager lv depth (DROP cnP resArgs) idx)
      | NONE => CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.defeqSpineI  ConLeche/Cached/CoreC.lean:558-575 *)
Definition CL_Cached_defeqSpineI_open_def:
  CL_Cached_defeqSpineI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    case CL_Expr_getAppFn a of
      CL_Expr_const n us =>
          (case CL_Expr_getAppFn b of
             CL_Expr_const n' us' =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\bargs.
                 if n = n' /\ LENGTH aargs = LENGTH bargs then
                   CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                   case r of
                     SOME T =>
                         CL_Cached_defEqListI_open KK mode fe eager lv depth (REVERSE aargs) (REVERSE bargs)
                   | _ => CL_StateT_pure F)
                 else
                   CL_StateT_pure F))
           | _ => CL_StateT_pure F)
    | _ => CL_StateT_pure F
End

(* Lean: ConLeche.Cached.proofIrrelI  ConLeche/Cached/CoreC.lean:577-597 *)
Definition CL_Cached_proofIrrelI_open_def:
  CL_Cached_proofIrrelI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind ((KK eager).infer T depth a) (\ta.
    CL_StateT_bind ((KK eager).infer T depth ta) (\tta.
    CL_StateT_bind ((KK eager).whnf depth tta) (\wtta.
    case wtta of
      CL_Expr_sort uT =>
          CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
          CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
          CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
          CL_StateT_bind ((KK eager).infer T depth b) (\tb.
          CL_StateT_bind ((KK eager).infer T depth tb) (\ttb.
          CL_StateT_bind ((KK eager).whnf depth ttb) (\wttb.
          case wttb of
            CL_Expr_sort vT =>
                CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                CL_StateT_pure (okA /\ okB))))
          | _ => CL_StateT_pure F))))))
    | _ => CL_StateT_pure F)))
End

(* Lean: ConLeche.Cached.propIrrelI  ConLeche/Cached/CoreC.lean:599-626 *)
Definition CL_Cached_propIrrelI_open_def:
  CL_Cached_propIrrelI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    if CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a \/
       CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
      CL_StateT_pure F
    else if CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a /\
       CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
      CL_StateT_pure T
    else
      CL_StateT_bind ((KK eager).infer T depth a) (\ta.
      CL_StateT_bind ((KK eager).infer T depth ta) (\tta.
      CL_StateT_bind ((KK eager).whnf depth tta) (\wtta.
      case wtta of
        CL_Expr_sort uT =>
            CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
            CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
            CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
            CL_StateT_bind ((KK eager).infer T depth b) (\tb.
            CL_StateT_bind ((KK eager).infer T depth tb) (\ttb.
            CL_StateT_bind ((KK eager).whnf depth ttb) (\wttb.
            case wttb of
              CL_Expr_sort vT =>
                  CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                  CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                  CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                  CL_StateT_pure (okA /\ okB))))
            | _ => CL_StateT_pure F))))))
      | _ => CL_StateT_pure F)))
End

(* Lean: ConLeche.Cached.structEtaCertWithI  ConLeche/Cached/CoreC.lean:628-666 *)
Definition CL_Cached_structEtaCertWithI_open_def:
  CL_Cached_structEtaCertWithI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b wtb =
    case CL_Expr_getAppFn a of
      CL_Expr_const c us =>
          CL_StateT_bind (CL_StateT_pure c) (\cn.
          case CL_FEnv_findQ fe cn of
            SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF _) =>
                CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                if LENGTH aargs = cnP + cnF then
                  case CL_Expr_getAppFn wtb of
                    CL_Expr_const TT us' =>
                        CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                        case CL_FEnv_findQ fe Tn of
                          SOME (CL_ConstantInfo_indInfo cvT caps) =>
                              (case CL_FEnv_findTableQ fe Tn of
                                 SOME (tbl:CL_ProjTable) =>
                                     CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC wtb)) (\targs.
                                     if caps.eta /\
                                        tbl.ctor = cn /\
                                        LENGTH targs = tbl.numParams /\
                                        LENGTH us' = LENGTH cvT.levelParams /\
                                        cvc.levelParams = cvT.levelParams then
                                       CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                                       CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
                                       if r1 then
                                         CL_StateT_bind (CL_Cached_defEqListI_open KK mode fe eager lv depth
                                              (TAKE tbl.numParams aargs)
                                              targs) (\r2.
                                         if r2 then
                                           CL_StateT_bind (CL_Cached_projNodesI TT b (COUNT_LIST tbl.numFields)) (\projs.
                                           CL_Cached_defEqListI_open KK mode fe eager lv depth
                                             (DROP tbl.numParams aargs)
                                             projs)
                                         else
                                           CL_StateT_pure F)
                                       else
                                         CL_StateT_pure F))
                                     else
                                       CL_StateT_pure F)
                               | NONE => CL_StateT_pure F)
                        | _ => CL_StateT_pure F)
                  | _ => CL_StateT_pure F
                else
                  CL_StateT_pure F)
          | _ => CL_StateT_pure F)
    | _ => CL_StateT_pure F
End

(* Lean: ConLeche.Cached.structEtaFullI  ConLeche/Cached/CoreC.lean:668-678 *)
Definition CL_Cached_structEtaFullI_open_def:
  CL_Cached_structEtaFullI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
    if sh then
      CL_StateT_bind ((KK eager).infer T depth b) (\tb.
      CL_StateT_bind ((KK eager).whnf depth tb) (\wtb.
      CL_Cached_structEtaCertWithI_open KK mode fe eager lv depth a b wtb))
    else
      CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.structEtaExpandI  ConLeche/Cached/CoreC.lean:680-689 *)
Definition CL_Cached_structEtaExpandI_open_def:
  CL_Cached_structEtaExpandI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv x x1 x2 x3 x4 =
    case (x, x1, x2, x3, x4) of
      (0, depth, a, b, _) => CL_Cached_structEtaFullI_open KK mode fe eager lv depth a b
    | (SUC k, depth, a, b, CL_Expr_forallE dom body) =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth dom)) (\fv.
          CL_StateT_bind (CL_Cached_inst1M body fv 0) (\body'.
          CL_Cached_structEtaExpandI_open KK mode fe eager lv k (depth + 1) (CL_Expr_app a fv)
            (CL_Expr_app b fv)
            body'))
    | (SUC _, _, _, _, _) => CL_StateT_pure F
End

(* Lean: ConLeche.Cached.structEtaCertI  ConLeche/Cached/CoreC.lean:691-704 *)
Definition CL_Cached_structEtaCertI_open_def:
  CL_Cached_structEtaCertI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
    if sh then
      CL_Cached_structEtaFullI_open KK mode fe eager lv depth a b
    else
      case CL_Cached_etaCtorPartialC fe a of
        SOME k =>
            (if ~CL_Expr_ioNeutral b then
               CL_StateT_pure F
             else
               CL_StateT_bind ((KK eager).infer T depth a) (\ta.
               CL_StateT_bind ((KK eager).infer T depth b) (\tb.
               CL_StateT_bind ((KK eager).defeq depth tb ta) (\r.
               if r then
                 CL_Cached_structEtaExpandI_open KK mode fe eager lv k depth a b ta
               else
                 CL_StateT_pure F))))
      | NONE => CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.isPropTypeI  ConLeche/Cached/CoreC.lean:706-715 *)
Definition CL_Cached_isPropTypeI_open_def:
  CL_Cached_isPropTypeI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth TT =
    CL_StateT_bind ((KK eager).infer T depth TT) (\tt.
    CL_StateT_bind ((KK eager).whnf depth tt) (\w.
    case w of
      CL_Expr_sort u =>
          CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
          CL_StateT_bind (CL_Cached_isEquivLM u z) (\r. CL_liftFueled (CL_Str "level comparison") r))
    | _ => CL_StateT_pure F))
End

(* Lean: ConLeche.Cached.unitLikeFieldsI  ConLeche/Cached/CoreC.lean:717-731 ; ConLeche.Cached.unitLikeStructI  ConLeche/Cached/CoreC.lean:733-739 ; ConLeche.Cached.unitLikeLoopI  ConLeche/Cached/CoreC.lean:741-751 *)
Definition CL_Cached_unitLikeFieldsI_open_def:
  CL_Cached_unitLikeFieldsI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv ulf x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_pure T
     | (SUC n, depth, CL_Expr_forallE dom body) =>
           CL_StateT_bind (CL_Cached_isPropTypeI_open KK mode fe eager lv depth dom) (\r.
           if r then
             CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
             CL_Cached_unitLikeFieldsI_open KK mode fe eager lv ulf n (depth + 1) body')
           else
             CL_StateT_bind (CL_Cached_unitLikeLoopI_open KK mode fe eager lv ulf depth dom) (\r1.
             if r1 then
               CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
               CL_Cached_unitLikeFieldsI_open KK mode fe eager lv ulf n (depth + 1) body')
             else
               CL_StateT_pure F))
     | (SUC _, _, _) => CL_StateT_pure F) /\
  CL_Cached_unitLikeStructI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv ulf depth w =
    (case CL_Cached_unitLikeShapeF fe w of
       SOME (tele, n) => CL_Cached_unitLikeFieldsI_open KK mode fe eager lv ulf n depth tele
     | NONE => CL_StateT_pure F) /\
  CL_Cached_unitLikeLoopI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_pure F
     | (SUC fuel, depth, TT) =>
           CL_StateT_bind ((KK eager).whnf depth TT) (\w.
           case w of
             CL_Expr_forallE dom body =>
                 CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
                 CL_Cached_unitLikeLoopI_open KK mode fe eager lv fuel (depth + 1) body')
           | _ => CL_Cached_unitLikeStructI_open KK mode fe eager lv fuel depth w))
Termination
  WF_REL_TAC ‘inv_image (measure I LEX measure I) (\x. case x of
      INL (KK, mode, fe, eager, lv, ulf, n, depth, t) => (2 * ulf, n + 1)
    | INR (INL (KK, mode, fe, eager, lv, ulf, depth, w)) => (2 * ulf + 1, 0)
    | INR (INR (KK, mode, fe, eager, lv, f, depth, t)) => (2 * f, 0))’ >> rw []
End

(* Lean: ConLeche.Cached.structUnitCertI  ConLeche/Cached/CoreC.lean:753-765 *)
Definition CL_Cached_structUnitCertI_open_def:
  CL_Cached_structUnitCertI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind ((KK eager).infer T depth a) (\ta.
    CL_StateT_bind ((KK eager).whnf depth ta) (\wta.
    if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
      CL_StateT_pure F
    else
      CL_StateT_bind (CL_Cached_unitLikeLoopI_open KK mode fe eager lv CL_unitLikeFuel depth wta) (\r.
      if r then
        CL_StateT_bind ((KK eager).infer T depth b) (\tb.
        CL_StateT_bind ((KK eager).whnf depth tb) (\wtb.
        if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then
          CL_StateT_pure F
        else
          (KK eager).defeq depth wta wtb))
      else
        CL_StateT_pure F)))
End

(* Lean: ConLeche.Cached.etaCertI  ConLeche/Cached/CoreC.lean:767-791 *)
Definition CL_Cached_etaCertI_open_def:
  CL_Cached_etaCertI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth ty1 body1 b =
    if ~CL_Expr_ioNeutral b then
      CL_StateT_pure F
    else
      CL_StateT_bind ((KK eager).infer T depth b) (\tb.
      CL_StateT_bind ((KK eager).whnf depth tb) (\wtb.
      case wtb of
        CL_Expr_forallE ty2 cod2 =>
            CL_StateT_bind ((KK eager).defeq depth ty2 ty1) (\r.
            if r then
              CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty1)) (\fv.
              CL_StateT_bind (CL_Cached_inst1M body1 fv 0) (\b1.
              CL_StateT_bind (CL_StateT_pure (CL_Expr_app b fv)) (\ba.
              CL_StateT_bind ((KK eager).defeq (depth + 1) b1 ba) (\r1.
              if r1 then
                let xdo_jp = (\xr. CL_StateT_pure T) in
                if CL_CheckMode_verifiedChecks mode then
                  CL_StateT_bind ((KK eager).infer F (depth + 1) b1) (\t1.
                  CL_StateT_bind (CL_Cached_inst1M cod2 fv 0) (\t2.
                  CL_StateT_bind ((KK eager).defeq (depth + 1) t1 t2) (\r2.
                  if r2 then xdo_jp () else CL_StateT_pure F)))
                else
                  xdo_jp ()
              else
                CL_StateT_pure F))))
            else
              CL_StateT_pure F)
      | _ => CL_StateT_pure F))
End

(* Lean: ConLeche.Cached.stuckIrrelI  ConLeche/Cached/CoreC.lean:793-800 *)
Definition CL_Cached_stuckIrrelI_open_def:
  CL_Cached_stuckIrrelI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_structEtaCertI_open KK mode fe eager lv depth a b) (\r.
    if r then
      CL_StateT_pure T
    else
      CL_StateT_bind (CL_Cached_structEtaCertI_open KK mode fe eager lv depth b a) (\r1.
      if r1 then
        CL_StateT_pure T
      else
        CL_StateT_bind (CL_Cached_structUnitCertI_open KK mode fe eager lv depth a b) (\r2.
        if r2 then CL_StateT_pure T else CL_Cached_proofIrrelI_open KK mode fe eager lv depth a b)))
End

(* Lean: ConLeche.Cached.formerSortLoopI  ConLeche/Cached/CoreC.lean:802-816 *)
Definition CL_Cached_formerSortLoopI_open_def:
  CL_Cached_formerSortLoopI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv x x1 x2 =
    case (x, x1, x2) of
      (d, 0, e) =>
          CL_StateT_bind ((KK eager).whnf d e) (\w.
          case w of CL_Expr_sort s => CL_StateT_pure (SOME s) | _ => CL_StateT_pure NONE)
    | (d, SUC n, e) =>
          CL_StateT_bind ((KK eager).whnf d e) (\w.
          case w of
            CL_Expr_forallE dom b =>
                CL_StateT_bind (CL_Cached_inst1M b (CL_Expr_fvar d dom) 0) (\b'.
                CL_Cached_formerSortLoopI_open KK mode fe eager lv (d + 1) n b')
          | _ => CL_StateT_pure NONE)
End

(* Lean: ConLeche.Cached.formerNeverZeroI  ConLeche/Cached/CoreC.lean:818-829 *)
Definition CL_Cached_formerNeverZeroI_open_def:
  CL_Cached_formerNeverZeroI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    us =
    case CL_formerResSort cvT.type of
      SOME _ => CL_StateT_pure (CL_formerNeverZero cvT us)
    | NONE =>
          CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
          CL_StateT_bind (CL_Cached_formerSortLoopI_open KK mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
          case oo of
            SOME s => CL_StateT_pure (CL_PropWhen_isNever (CL_Level_zeronessOf s))
          | NONE => CL_StateT_pure F))
End

(* Lean: ConLeche.Cached.familyNeverZeroI  ConLeche/Cached/CoreC.lean:831-835 *)
Definition CL_Cached_familyNeverZeroI_open_def:
  CL_Cached_familyNeverZeroI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    us =
    if caps.neverZero then
      CL_StateT_pure T
    else
      CL_Cached_formerNeverZeroI_open KK mode fe eager lv cvT caps us
End

(* Lean: ConLeche.Cached.iotaCase3I  ConLeche/Cached/CoreC.lean:837-848 *)
Definition CL_Cached_iotaCase3I_open_def:
  CL_Cached_iotaCase3I_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv findQ isK induct us =
    if isK then
      CL_StateT_pure F
    else
      case CL_ctorFamily findQ induct of
        SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
            (if LENGTH cvT.levelParams = LENGTH us then
               CL_StateT_bind (CL_Cached_formerNeverZeroI_open KK mode fe eager lv cvT caps us) (\nz.
               CL_StateT_pure (~nz))
             else
               CL_StateT_pure T)
      | NONE => CL_StateT_pure T
End

(* Lean: ConLeche.Cached.majorToCtorI  ConLeche/Cached/CoreC.lean:850-953 *)
Definition CL_Cached_majorToCtorI_open_def:
  CL_Cached_majorToCtorI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth xrecName isK
    (rules:CL_RecRule list)
    major =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_ctorViewC fe major)) (\v.
    if CL_Cached_MajorView_isCtor v then
      CL_StateT_pure v
    else
      case rules of
        [(rl:CL_RecRule)] =>
            (case CL_FEnv_findQ fe rl.ctor of
               SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                   (case CL_FEnv_findQ fe TT of
                      SOME (CL_ConstantInfo_indInfo cvT caps) =>
                          (if isK then
                             CL_StateT_bind ((KK eager).infer T depth major) (\tmaj0.
                             CL_StateT_bind ((KK eager).whnf depth tmaj0) (\tmaj.
                             case CL_Expr_getAppFn tmaj of
                               CL_Expr_const T' ust =>
                                   CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                   if r /\ LENGTH cvj.levelParams = LENGTH ust then
                                     CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                     if cnP <= LENGTH margs then
                                       CL_StateT_bind (CL_StateT_pure rl.ctor) (\ctorI.
                                       CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                       CL_StateT_bind (CL_Cached_mkAppNM h (TAKE cnP margs)) (\fab.
                                       CL_StateT_bind (CL_StateT_pure
                                            ((CL_Expr_wscopedBC depth fab /\
                                              CL_Expr_looseBVarsBounded 0 fab) /\
                                             CL_Expr_leafGuard fab major)) (\r1.
                                       if r1 then
                                         CL_StateT_bind ((KK eager).infer T depth fab) (\tfab.
                                         CL_StateT_bind ((KK eager).defeq depth tmaj tfab) (\r2.
                                         if r2 then
                                           CL_StateT_bind (CL_Cached_certAtI mode
                                                (CL_Cached_proofIrrelI_open KK mode fe eager lv depth fab
                                                   major)) (\r3.
                                           if r3 then
                                             CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                           else
                                             CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                         else
                                           CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                       else
                                         CL_StateT_pure (CL_Cached_MajorView_stuck major)))))
                                     else
                                       CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                   else
                                     CL_StateT_pure (CL_Cached_MajorView_stuck major))
                             | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                           else
                             case CL_etaRescueTableQ (CL_FEnv_findTableQ fe TT) rl.ctor cvj cvT caps of
                               SOME (tbl:CL_ProjTable) =>
                                   CL_StateT_bind ((KK eager).infer T depth major) (\tmaj0.
                                   CL_StateT_bind ((KK eager).whnf depth tmaj0) (\tmaj.
                                   case CL_Expr_getAppFn tmaj of
                                     CL_Expr_const T' ust =>
                                         CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                         CL_StateT_bind (CL_StateT_pure ust) (\ustL.
                                         CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                         if r /\
                                            LENGTH margs = tbl.numParams /\
                                            LENGTH ust = LENGTH cvT.levelParams then
                                           CL_StateT_bind (CL_Cached_familyNeverZeroI_open KK mode fe eager lv cvT caps
                                                ustL) (\r1.
                                           if r1 then
                                             CL_StateT_bind (CL_StateT_pure TT) (\TI.
                                             CL_StateT_bind (CL_Cached_projNodesI TI major (COUNT_LIST tbl.numFields)) (\projs.
                                             CL_StateT_bind (CL_StateT_pure tbl.ctor) (\ctorI.
                                             CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                             CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\fab.
                                             CL_StateT_bind (CL_StateT_pure
                                                  ((CL_Expr_wscopedBC depth fab /\
                                                    CL_Expr_looseBVarsBounded 0 fab) /\
                                                   CL_Expr_leafGuard fab major)) (\r2.
                                             if r2 then
                                               CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                             else
                                               CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
                                           else
                                             CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                         else
                                           CL_StateT_pure (CL_Cached_MajorView_stuck major))))
                                   | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                             | NONE =>
                                   (if TT = CL_andName then
                                      CL_StateT_bind ((KK eager).infer T depth major) (\tmaj0.
                                      CL_StateT_bind ((KK eager).whnf depth tmaj0) (\tmaj.
                                      case CL_Expr_getAppFn tmaj of
                                        CL_Expr_const T' ust =>
                                            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                            CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                            if r /\
                                               LENGTH margs = cnP /\
                                               LENGTH cvj.levelParams = LENGTH ust /\
                                               CL_FEnv_andRescueSlotsF fe rl.ctor cnP then
                                              CL_StateT_bind (CL_StateT_pure TT) (\TI.
                                              CL_StateT_bind (CL_Cached_projNodesI TI major [0; 1]) (\projs.
                                              CL_StateT_bind (CL_StateT_pure rl.ctor) (\ctorI.
                                              CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                              CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\fab.
                                              CL_StateT_bind (CL_StateT_pure
                                                   ((CL_Expr_wscopedBC depth fab /\
                                                     CL_Expr_looseBVarsBounded 0 fab) /\
                                                    CL_Expr_leafGuard fab major)) (\r1.
                                              if r1 then
                                                CL_StateT_bind ((KK eager).infer T depth fab) (\tfab.
                                                CL_StateT_bind ((KK eager).defeq depth tmaj tfab) (\r2.
                                                if r2 then
                                                  CL_StateT_bind (CL_Cached_certAtI mode
                                                       (CL_Cached_proofIrrelI_open KK mode fe eager lv depth
                                                          fab
                                                          major)) (\r3.
                                                  if r3 then
                                                    CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                                  else
                                                    CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                                else
                                                  CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                              else
                                                CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
                                            else
                                              CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                      | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                    else
                                      CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                    | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
             | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
      | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
End

(* Lean: ConLeche.Cached.litMajorToCtorI  ConLeche/Cached/CoreC.lean:955-965 *)
Definition CL_Cached_litMajorToCtorI_open_def:
  CL_Cached_litMajorToCtorI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    case e of
      CL_Expr_lit (CL_Literal_strVal s) =>
          (if fe.strLit then
             CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x. (KK eager).whnf depth x)
           else
             CL_StateT_pure e)
    | _ => CL_Cached_litToCtorIfNatI fe e
End

(* Lean: ConLeche.Cached.projLitToCtorI  ConLeche/Cached/CoreC.lean:967-977 *)
Definition CL_Cached_projLitToCtorI_open_def:
  CL_Cached_projLitToCtorI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    case e of
      CL_Expr_lit (CL_Literal_strVal s) =>
          (if fe.strLit then
             CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x. (KK eager).whnf depth x)
           else
             CL_StateT_pure e)
    | _ => CL_StateT_pure e
End

(* Lean: ConLeche.Cached.prepareMajorI  ConLeche/Cached/CoreC.lean:979-1000 *)
Definition CL_Cached_prepareMajorI_open_def:
  CL_Cached_prepareMajorI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth recName isK
    (rules:CL_RecRule list)
    major =
    if isK then
      CL_Cached_majorToCtorI_open KK mode fe eager lv depth recName isK rules major
    else
      let xdo_jp = (\vE.
               if CL_Cached_MajorView_isCtor vE /\ ~CL_Expr_isNatSuccApp (CL_Cached_MajorView_expr vE) then
                 CL_StateT_pure vE
               else
                 CL_StateT_bind ((KK eager).whnf depth (CL_Cached_MajorView_expr vE)) (\major0.
                 CL_StateT_bind (CL_Cached_litMajorToCtorI_open KK mode fe eager lv depth major0) (\major1.
                 CL_Cached_majorToCtorI_open KK mode fe eager lv depth recName isK rules major1))) in
      if CL_Expr_isStrLit major then
        CL_StateT_bind (CL_StateT_pure (CL_Cached_MajorView_stuck major)) (\vE. xdo_jp vE)
      else
        CL_StateT_bind (CL_Cached_majorToCtorI_open KK mode fe eager lv depth recName isK rules major) (\vE.
        xdo_jp vE)
End

(* Lean: ConLeche.Cached.iotaRecI  ConLeche/Cached/CoreC.lean:1002-1080 *)
Definition CL_Cached_iotaRecI_open_def:
  CL_Cached_iotaRecI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth c us
    (cv:CL_ConstantVal)
    mI
    rP
    isK
    (rules:CL_RecRule list)
    args =
    if IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
      CL_StateT_bind (CL_Cached_prepareMajorI_open KK mode fe eager lv depth c isK rules (CL_Cached_spineArg args mI)) (\r.
      case r of
        CL_Cached_MajorView_ctor major cj usj cvj cnP _ induct =>
            (case FIND (\(r':CL_RecRule). r'.ctor = cj) rules of
               SOME (rl:CL_RecRule) =>
                   CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr major)) (\margs.
                   if LENGTH margs = cnP + rl.nfields then
                     CL_StateT_bind (CL_Cached_certAtI mode
                          (if CL_iotaNoCert (CL_FEnv_findQ fe) isK induct
                                (CL_recFireLevelCount rl cvj.levelParams) then
                             CL_StateT_pure T
                           else
                             let xdo_jp = (\cmpLvls.
                                      CL_StateT_bind (CL_Cached_iotaCase3I_open KK mode fe eager lv (CL_FEnv_findQ fe) isK
                                           induct
                                           cmpLvls) (\r1.
                                      if r1 then
                                        CL_StateT_bind (CL_Cached_isEquivListLM usj cmpLvls) (\oL.
                                        CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") oL) (\r2.
                                        if r2 then
                                          CL_StateT_bind (CL_StateT_pure (TAKE (mI + 1) args)) (\argsL.
                                          CL_StateT_bind (CL_StateT_pure margs) (\margsL.
                                          let xdo_jp = (\cmpArgs.
                                                   CL_StateT_bind (CL_Cached_defEqListI_open KK mode fe eager lv depth
                                                        (TAKE cnP margsL)
                                                        cmpArgs) (\r3.
                                                   if r3 then
                                                     CL_StateT_bind (CL_Cached_constTyAtM fe cj cj usj) (\tyCtor.
                                                     CL_StateT_bind (CL_Cached_iotaCertsFullI_open KK mode fe eager lv
                                                          depth
                                                          tyCtor
                                                          margsL) (\r4.
                                                     if r4 then
                                                       CL_Cached_iotaIndexOkI_open KK mode fe eager lv depth
                                                         mI
                                                         rP
                                                         cnP
                                                         tyCtor
                                                         margsL
                                                         (DROP rP (TAKE mI argsL))
                                                     else
                                                       CL_StateT_pure F))
                                                   else
                                                     CL_StateT_pure F)) in
                                          case rl.fire of
                                            CL_RecRuleFire_nested _ pins =>
                                                CL_StateT_bind (CL_Cached_pinArgsI cv.levelParams us (TAKE rP argsL)
                                                     (rP - 1)
                                                     pins) (\cmpArgs.
                                                xdo_jp cmpArgs)
                                          | CL_RecRuleFire_plain =>
                                                CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                xdo_jp cmpArgs)
                                          | CL_RecRuleFire_levels _ =>
                                                CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                xdo_jp cmpArgs)))
                                        else
                                          CL_StateT_pure F))
                                      else
                                        CL_StateT_pure T)) in
                             case rl.fire of
                               CL_RecRuleFire_nested lvls _ =>
                                   CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\cmpLvls.
                                   xdo_jp cmpLvls)
                             | CL_RecRuleFire_plain =>
                                   CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us
                                        (MAP CL_Level_param cvj.levelParams)) (\cmpLvls.
                                   xdo_jp cmpLvls)
                             | CL_RecRuleFire_levels lvls =>
                                   CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\cmpLvls.
                                   xdo_jp cmpLvls))) (\r1.
                     if r1 then
                       CL_StateT_bind (CL_Cached_ruleBodyAtM fe c cj c cj us) (\body.
                       CL_StateT_pure
                         (SOME
                            (CL_Expr_instantiateRev body
                               (CL_Cached_iotaVals args (MIN rP (mI + 1)) margs cnP)
                               0)))
                     else
                       CL_StateT_pure NONE)
                   else
                     CL_StateT_pure NONE)
             | NONE => CL_StateT_pure NONE)
      | CL_Cached_MajorView_stuck _ => CL_StateT_pure NONE)
    else
      CL_StateT_pure NONE
End

(* Lean: ConLeche.Cached.reduceProjCoreI  ConLeche/Cached/CoreC.lean:1082-1105 *)
Definition CL_Cached_reduceProjCoreI_open_def:
  CL_Cached_reduceProjCoreI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth sn i c =
    CL_StateT_bind (CL_Cached_projLitToCtorI_open KK mode fe eager lv depth c) (\e'.
    CL_StateT_bind (CL_StateT_pure sn) (\snn.
    case CL_FEnv_findProjQ fe snn i of
      SOME (entry:CL_ProjEntry) =>
          (case CL_Expr_getAppFn e' of
             CL_Expr_const k us =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e')) (\args.
                 CL_StateT_bind (CL_StateT_pure (k = entry.ctor)) (\r.
                 if r /\
                    i < entry.numFields /\
                    LENGTH args = entry.numParams + entry.numFields /\
                    LENGTH us = LENGTH entry.levelParams then
                   CL_StateT_bind (CL_StateT_pure (CL_Expr_mkBvar 0)) (\bvar0.
                   let arg = CL_List_getD args (entry.numParams + i) bvar0 in
                   if CL_Cached_projCertAtF fe (CL_CheckMode_verifiedChecks mode) k args then
                     CL_StateT_pure (SOME arg)
                   else
                     CL_StateT_pure NONE)
                 else
                   CL_StateT_pure NONE))
           | _ => CL_StateT_pure NONE)
    | NONE => CL_StateT_pure NONE))
End

(* Lean: ConLeche.Cached.whnfAppI  ConLeche/Cached/CoreC.lean:1133-1167 *)
Definition CL_Cached_whnfAppI_open_def:
  CL_Cached_whnfAppI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth v args i =
    if i < LENGTH args then
      case v of
        CL_Expr_lam _ body => CL_Cached_betaPeelI mode fe eager lv depth body i args (i + 1)
      | _ =>
            CL_StateT_bind (CL_StateT_pure (CL_Expr_app v (EL i args))) (\fa.
            case CL_Expr_getAppFn fa of
              CL_Expr_const c us =>
                  (case CL_FEnv_findQ fe c of
                     SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                         (if CL_Cached_iotaNumArgs fa 0 = mI + 1 /\ LENGTH us = LENGTH cv.levelParams then
                            CL_StateT_bind (CL_Cached_iotaRecI_open KK mode fe eager lv depth c us cv mI rP isK rules
                                 (CL_Cached_getAppArgsArr fa)) (\r.
                            case r of
                              SOME e'' =>
                                  CL_StateT_pure
                                    (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (i + 1) (LENGTH args)))
                            | NONE => CL_Cached_whnfAppI_open KK mode fe eager lv depth fa args (i + 1))
                          else
                            CL_Cached_whnfAppI_open KK mode fe eager lv depth fa args (i + 1))
                   | _ => CL_Cached_whnfAppI_open KK mode fe eager lv depth fa args (i + 1))
            | _ => CL_Cached_whnfAppI_open KK mode fe eager lv depth fa args (i + 1))
    else
      CL_StateT_pure (CL_WhnfStep_done v)
Termination
  WF_REL_TAC ‘measure (\(KK, mode, fe, eager, lv, depth, v, args, i). LENGTH args - i)’ >> rw []
End

(* Lean: ConLeche.Cached.whnfStuckI  ConLeche/Cached/CoreC.lean:1169-1190 *)
Definition CL_Cached_whnfStuckI_open_def:
  CL_Cached_whnfStuckI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth h e =
    case h of
      CL_Expr_const c us =>
          (case CL_FEnv_findQ fe c of
             SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                 (if LENGTH us = LENGTH cv.levelParams /\ mI + 1 <= CL_Cached_iotaNumArgs e 0 then
                    CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
                    CL_StateT_bind (CL_Cached_iotaRecI_open KK mode fe eager lv depth c us cv mI rP isK rules args) (\r.
                    case r of
                      SOME e'' =>
                          CL_StateT_pure
                            (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (mI + 1) (LENGTH args)))
                    | NONE => CL_StateT_pure (CL_WhnfStep_done e)))
                  else
                    CL_StateT_pure (CL_WhnfStep_done e))
           | _ => CL_StateT_pure (CL_WhnfStep_done e))
    | _ => CL_StateT_pure (CL_WhnfStep_done e)
End

(* Lean: ConLeche.Cached.whnfCoreStepI  ConLeche/Cached/CoreC.lean:1192-1233 *)
Definition CL_Cached_whnfCoreStepI_open_def:
  CL_Cached_whnfCoreStepI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv cheap depth h e =
    case e of
      CL_Expr_sort _ => CL_StateT_pure (CL_WhnfStep_done e)
    | CL_Expr_fvar _ _ => CL_StateT_pure (CL_WhnfStep_done e)
    | CL_Expr_forallE _ _ => CL_StateT_pure (CL_WhnfStep_done e)
    | CL_Expr_lam _ _ => CL_StateT_pure (CL_WhnfStep_done e)
    | CL_Expr_const _ _ => CL_StateT_pure (CL_WhnfStep_done e)
    | CL_Expr_lit _ => CL_StateT_pure (CL_WhnfStep_done e)
    | CL_Expr_app _ _ =>
          (if CL_Cached_isStuckHeadC h then
             CL_Cached_whnfStuckI_open KK mode fe eager lv depth h e
           else
             CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
             CL_StateT_bind ((KK eager).whnfCore cheap depth h) (\v.
             CL_Cached_whnfAppI_open KK mode fe eager lv depth v args 0)))
    | CL_Expr_proj sn i pe =>
          (let xdo_jp = (\c.
                    CL_StateT_bind (CL_Cached_reduceProjCoreI_open KK mode fe eager lv depth sn i c) (\r.
                    case r of
                      SOME m' => CL_StateT_pure (CL_WhnfStep_cont m')
                    | NONE => CL_StateT_pure (CL_WhnfStep_done e))) in
           if cheap then
             CL_StateT_bind ((KK eager).whnfCore T depth pe) (\c. xdo_jp c)
           else
             CL_StateT_bind ((KK eager).whnf depth pe) (\c. xdo_jp c))
    | CL_Expr_letE _ v b =>
          CL_StateT_bind (CL_Cached_inst1M b v 0) (\e'. CL_StateT_pure (CL_WhnfStep_cont e'))
    | CL_Expr_bvar _ =>
          CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment"))
End

(* Lean: ConLeche.Cached.whnfCoreLoopI  ConLeche/Cached/CoreC.lean:1235-1281 *)
Definition CL_Cached_whnfCoreLoopI_open_def:
  CL_Cached_whnfCoreLoopI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv cheap depth x x1 x2 x3 =
    case (x, x1, x2, x3) of
      (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore loop"))
    | (SUC n, pend, pendC, e) =>
          (if CL_Cached_whnfCoreEasy e then
             CL_StateT_bind (CL_Cached_storeChainI cheap pend pendC e) (\xr. CL_StateT_pure e)
           else
             let h = CL_Expr_getAppFn e in
             let key = CL_Cached_whnfCoreKeyC h e in
             CL_StateT_bind (if key then CL_Cached_whnfCoreLookupI cheap e else CL_StateT_pure NONE) (\r.
             case r of
               SOME r1 => CL_StateT_bind (CL_Cached_storeChainI cheap pend [] r1) (\xr. CL_StateT_pure r1)
             | NONE =>
                   (let safe = CL_Cached_whnfCoreCheapSafeC h e in
                    CL_StateT_bind (CL_Cached_whnfCoreStepI_open KK mode fe eager lv cheap depth h e) (\r1.
                    case r1 of
                      CL_WhnfStep_done v =>
                          (let st = (~cheap /\ CL_Cached_whnfCoreStoresDone key e v) in
                           CL_StateT_bind (CL_Cached_storeChainI cheap (CL_Cached_pushKey st e pend)
                                (CL_Cached_pushCheapKey safe st e pendC)
                                v) (\xr.
                           CL_StateT_pure v))
                    | CL_WhnfStep_cont e' =>
                          (let st = (~cheap /\ key) in
                           CL_Cached_whnfCoreLoopI_open KK mode fe eager lv cheap depth n
                             (CL_Cached_pushKey st e pend)
                             (CL_Cached_pushCheapKey safe st e pendC)
                             e')))))
End

(* Lean: ConLeche.Cached.whnfCoreBodyI  ConLeche/Cached/CoreC.lean:1283-1287 *)
Definition CL_Cached_whnfCoreBodyI_open_def:
  CL_Cached_whnfCoreBodyI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv cheap depth e =
    CL_Cached_whnfCoreLoopI_open KK mode fe eager lv cheap depth CL_whnfCoreLoopFuel [] [] e
End

(* Lean: ConLeche.Cached.defeqArgI  ConLeche/Cached/CoreC.lean:1289-1293 *)
Definition CL_Cached_defeqArgI_open_def:
  CL_Cached_defeqArgI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a ta ty =
    if CL_Expr_isEagerReduce a then (KK eager).defeqE depth ta ty else (KK eager).defeq depth ta ty
End

(* Lean: ConLeche.Cached.inferSpineI  ConLeche/Cached/CoreC.lean:1295-1325 *)
Definition CL_Cached_inferSpineI_open_def:
  CL_Cached_inferSpineI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv io depth x x1 x2 =
    case (x, x1, x2) of
      (ty, acc, []) => CL_Cached_instListRevM ty acc 0
    | (ty, acc, a :: rest) =>
          (case ty of
             CL_Expr_forallE dom body =>
                 CL_StateT_bind (CL_Cached_instListRevM dom acc 0) (\dom'.
                 CL_StateT_bind ((KK eager).infer io depth a) (\ta.
                 CL_StateT_bind (CL_Cached_defeqArgI_open KK mode fe eager lv depth a ta dom') (\r.
                 let xdo_jp = (\xr. CL_Cached_inferSpineI_open KK mode fe eager lv io depth body (SNOC a acc) rest) in
                 if r then
                   xdo_jp ()
                 else
                   CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                   xdo_jp xr))))
           | _ =>
                 CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                 CL_StateT_bind ((KK eager).whnf depth ty') (\w.
                 case w of
                   CL_Expr_forallE dom body =>
                       CL_StateT_bind ((KK eager).infer io depth a) (\ta.
                       CL_StateT_bind (CL_Cached_defeqArgI_open KK mode fe eager lv depth a ta dom) (\r.
                       let xdo_jp = (\xr. CL_Cached_inferSpineI_open KK mode fe eager lv io depth body [a] rest) in
                       if r then
                         xdo_jp ()
                       else
                         CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                         xdo_jp xr)))
                 | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected")))))
End

(* Lean: ConLeche.Cached.inferSpineIOI  ConLeche/Cached/CoreC.lean:1327-1347 *)
Definition CL_Cached_inferSpineIOI_open_def:
  CL_Cached_inferSpineIOI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    case (x, x1, x2) of
      (ty, acc, []) => CL_Cached_instListRevM ty acc 0
    | (ty, acc, a :: rest) =>
          (case ty of
             CL_Expr_forallE _ body =>
                 CL_Cached_inferSpineIOI_open KK mode fe eager lv depth body (SNOC a acc) rest
           | _ =>
                 CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                 CL_StateT_bind ((KK eager).whnf depth ty') (\w.
                 case w of
                   CL_Expr_forallE _ body =>
                       CL_Cached_inferSpineIOI_open KK mode fe eager lv depth body [a] rest
                 | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected")))))
End

(* Lean: ConLeche.Cached.whnfLoopI  ConLeche/Cached/CoreC.lean:1349-1368 *)
Definition CL_Cached_whnfLoopI_open_def:
  CL_Cached_whnfLoopI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth x x1 =
    case (x, x1) of
      (0, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop"))
    | (SUC n, e) =>
          CL_StateT_bind ((KK eager).whnfCore F depth e) (\e1.
          CL_StateT_bind (CL_Cached_reduceNatI_open KK mode fe eager lv depth e1) (\r.
          case r of
            SOME e2 =>
                (if CL_Expr_isLit e2 then
                   CL_StateT_pure e2
                 else
                   CL_Cached_whnfLoopI_open KK mode fe eager lv depth n e2)
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe e1) (\r1.
                case r1 of
                  SOME e2 => CL_Cached_whnfLoopI_open KK mode fe eager lv depth n e2
                | NONE => CL_StateT_pure e1)))
End

(* Lean: ConLeche.Cached.whnfBodyI  ConLeche/Cached/CoreC.lean:1370-1373 *)
Definition CL_Cached_whnfBodyI_open_def:
  CL_Cached_whnfBodyI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    CL_Cached_whnfLoopI_open KK mode fe eager lv depth CL_whnfLoopFuel e
End

(* Lean: ConLeche.Cached.ensureSortI  ConLeche/Cached/CoreC.lean:1375-1381 *)
Definition CL_Cached_ensureSortI_open_def:
  CL_Cached_ensureSortI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    CL_StateT_bind ((KK eager).whnf depth e) (\w.
    case w of
      CL_Expr_sort u => CL_StateT_pure u
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))
End

(* Lean: ConLeche.Cached.checkGuardRowsI  ConLeche/Cached/CoreC.lean:1383-1396 *)
Definition CL_Cached_checkGuardRowsI_open_def:
  CL_Cached_checkGuardRowsI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv guardSort x =
    case x of
      [] => CL_StateT_pure ()
    | (d, dom) :: rest =>
          CL_StateT_bind ((KK eager).infer T d dom) (\t.
          CL_StateT_bind ((KK eager).whnf d t) (\w.
          case w of
            CL_Expr_sort u =>
                (let xdo_jp = (\xr. CL_Cached_checkGuardRowsI_open KK mode fe eager lv guardSort rest) in
                 if CL_Level_zeroWhereZero guardSort u then
                   xdo_jp ()
                 else
                   CL_StateT_bind (CL_StateT_throw
                        (CL_CheckError_invalid
                           (CL_Str "projection from a propositional structure must be a proposition"))) (\xr.
                   xdo_jp xr))
          | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
End

(* Lean: ConLeche.Cached.projGuardSortI  ConLeche/Cached/CoreC.lean:1398-1409 *)
Definition CL_Cached_projGuardSortI_open_def:
  CL_Cached_projGuardSortI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    us =
    case CL_formerResSort cvT.type of
      SOME s => CL_StateT_pure (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
    | NONE =>
          CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
          CL_StateT_bind (CL_Cached_formerSortLoopI_open KK mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
          case oo of
            SOME s => CL_StateT_pure (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
          | NONE =>
                CL_StateT_throw
                  (CL_CheckError_invalid (CL_Str "projection from a structure whose type reaches no sort"))))
End

(* Lean: ConLeche.Cached.checkProjRowsI  ConLeche/Cached/CoreC.lean:1411-1423 *)
Definition CL_Cached_checkProjRowsI_open_def:
  CL_Cached_checkProjRowsI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry)
    us
    guardSort =
    case CL_FEnv_findQ fe entry.ctor of
      SOME _ =>
          CL_StateT_bind (CL_Cached_constTyAtM fe entry.ctor entry.ctor us) (\cty.
          case CL_projGuardRowsC entry.numParams entry.idx cty of
            SOME rows => CL_Cached_checkGuardRowsI_open KK mode fe eager lv guardSort rows
          | NONE =>
                CL_StateT_throw
                  (CL_CheckError_invalid
                     (CL_Str "projection from a propositional structure must be a proposition")))
    | NONE =>
          CL_StateT_throw
            (CL_CheckError_invalid (CL_Str "projection from a propositional structure must be a proposition"))
End

(* Lean: ConLeche.Cached.checkProjGuardI  ConLeche/Cached/CoreC.lean:1425-1455 *)
Definition CL_Cached_checkProjGuardI_open_def:
  CL_Cached_checkProjGuardI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry)
    us =
    case CL_FEnv_findQ fe entry.structName of
      SOME (CL_ConstantInfo_indInfo cvT caps) =>
          CL_StateT_bind (CL_Cached_projGuardSortI_open KK mode fe eager lv cvT caps us) (\bQ.
          case bQ of
            NONE => CL_StateT_pure ()
          | SOME guardSort => CL_Cached_checkProjRowsI_open KK mode fe eager lv entry us guardSort)
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid (CL_Str "projection from a propositional structure must be a proposition"))
End

(* Lean: ConLeche.Cached.inferLamsLeafI  ConLeche/Cached/CoreC.lean:1457-1471 *)
Definition CL_Cached_inferLamsLeafI_open_def:
  CL_Cached_inferLamsLeafI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv io d t k fvs stk =
    CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
    CL_StateT_bind ((KK eager).infer io (d + k) ob) (\bt.
    CL_StateT_bind (CL_Cached_abstractRangeM bt d k) (\cur. CL_Cached_inferLamsOutI d stk (k - 1) cur)))
End

(* Lean: ConLeche.Cached.inferLamsI  ConLeche/Cached/CoreC.lean:1473-1494 *)
Definition CL_Cached_inferLamsI_open_def:
  CL_Cached_inferLamsI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
    case (x, x1, x2, x3, x4) of
      (SUC fuel, t, k, fvs, stk) =>
          (case t of
             CL_Expr_lam ty body =>
                 CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                 CL_StateT_bind ((KK eager).infer io (d + k) tyo) (\tty.
                 CL_StateT_bind ((KK eager).whnf (d + k) tty) (\wtty.
                 case wtty of
                   CL_Expr_sort _ =>
                       CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                       CL_Cached_inferLamsI_open KK mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs)
                         (tyo :: stk))
                 | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
           | _ => CL_Cached_inferLamsLeafI_open KK mode fe eager lv io d t k fvs stk)
    | (0, t, k, fvs, stk) => CL_Cached_inferLamsLeafI_open KK mode fe eager lv io d t k fvs stk
End

(* Lean: ConLeche.Cached.inferPisLeafI  ConLeche/Cached/CoreC.lean:1496-1508 *)
Definition CL_Cached_inferPisLeafI_open_def:
  CL_Cached_inferPisLeafI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv io d t k fvs stk =
    CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
    CL_StateT_bind ((KK eager).infer io (d + k) ob) (\bt.
    CL_StateT_bind ((KK eager).whnf (d + k) bt) (\wbt.
    case wbt of
      CL_Expr_sort v =>
          CL_StateT_bind (CL_Cached_inferPisOutI stk v) (\iv. CL_StateT_pure (CL_Expr_sort iv))
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
End

(* Lean: ConLeche.Cached.inferPisI  ConLeche/Cached/CoreC.lean:1510-1532 *)
Definition CL_Cached_inferPisI_open_def:
  CL_Cached_inferPisI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
    case (x, x1, x2, x3, x4) of
      (SUC fuel, t, k, fvs, stk) =>
          (case t of
             CL_Expr_forallE ty body =>
                 CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                 CL_StateT_bind ((KK eager).infer io (d + k) tyo) (\tty.
                 CL_StateT_bind ((KK eager).whnf (d + k) tty) (\wtty.
                 case wtty of
                   CL_Expr_sort u =>
                       CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                       CL_Cached_inferPisI_open KK mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs)
                         (u :: stk))
                 | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
           | _ => CL_Cached_inferPisLeafI_open KK mode fe eager lv io d t k fvs stk)
    | (0, t, k, fvs, stk) => CL_Cached_inferPisLeafI_open KK mode fe eager lv io d t k fvs stk
End

(* Lean: ConLeche.Cached.inferBodyI  ConLeche/Cached/CoreC.lean:1534-1640 *)
Definition CL_Cached_inferBodyI_open_def:
  CL_Cached_inferBodyI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv io depth e =
    case e of
      CL_Expr_sort u =>
          CL_StateT_bind (CL_StateT_pure (CL_Level_succ u)) (\su. CL_StateT_pure (CL_Expr_sort su))
    | CL_Expr_fvar idx ty =>
          (if idx < depth then
             CL_StateT_pure ty
           else
             CL_StateT_throw (CL_CheckError_invalid (CL_Str "free variable out of scope")))
    | CL_Expr_const n us =>
          CL_StateT_bind (CL_StateT_pure n) (\nm.
          case CL_FEnv_findQ fe nm of
            NONE => CL_StateT_throw (CL_unknownConstError nm)
          | SOME ci =>
                (let cv = CL_ConstantInfo_toConstantVal ci in
                 let xdo_jp = (\xr. CL_Cached_constTyAtM fe n nm us) in
                 if LENGTH us = LENGTH cv.levelParams then
                   xdo_jp ()
                 else
                   CL_StateT_bind (CL_StateT_throw
                        (CL_CheckError_invalid
                           (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render nm))) (\xr.
                   xdo_jp xr)))
    | CL_Expr_lit (CL_Literal_natVal n) =>
          (if fe.natLit then
             CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
             let xdo_jp = (\xr.
                      CL_StateT_bind (CL_StateT_pure CL_natName) (\ni. CL_StateT_pure (CL_Expr_const ni []))) in
             if CL_Cached_natSizeBytes n > maxNatSize then
               CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr. xdo_jp xr)
             else
               xdo_jp ())
           else
             CL_StateT_throw
               (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations")))
    | CL_Expr_lit (CL_Literal_strVal _) =>
          (if fe.strLit then
             CL_StateT_bind (CL_StateT_pure CL_stringName) (\si. CL_StateT_pure (CL_Expr_const si []))
           else
             CL_StateT_throw
               (CL_CheckError_notImplemented
                  (CL_Str "string literals before the String support declarations")))
    | CL_Expr_forallE ty body =>
          CL_StateT_bind ((KK eager).infer io depth ty) (\tty.
          CL_StateT_bind ((KK eager).whnf depth tty) (\wtty.
          case wtty of
            CL_Expr_sort u =>
                CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                CL_Cached_inferPisI_open KK mode fe eager lv io depth fuel body 1 [fv] [u]))
          | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
    | CL_Expr_lam ty body =>
          CL_StateT_bind ((KK eager).infer io depth ty) (\tty.
          CL_StateT_bind ((KK eager).whnf depth tty) (\wtty.
          case wtty of
            CL_Expr_sort _ =>
                CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                CL_Cached_inferLamsI_open KK mode fe eager lv io depth fuel body 1 [fv] [ty]))
          | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
    | CL_Expr_app _ _ =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
          CL_StateT_bind ((KK eager).infer io depth h) (\tf.
          CL_Cached_inferSpineI_open KK mode fe eager lv io depth tf [] args)))
    | CL_Expr_proj sn i pe =>
          CL_StateT_bind ((KK eager).infer io depth pe) (\tpe.
          CL_StateT_bind ((KK eager).whnf depth tpe) (\te.
          case CL_Expr_getAppFn te of
            CL_Expr_const TT us =>
                CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                case CL_FEnv_findProjQ fe Tn i of
                  SOME (entry:CL_ProjEntry) =>
                      CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC te)) (\targs.
                      let xdo_jp = (\xr.
                               let xdo_jp = (\xr1.
                                        if LENGTH us = LENGTH entry.levelParams then
                                          CL_StateT_bind (CL_Cached_checkProjGuardI_open KK mode fe eager lv entry us) (\xr2.
                                          CL_StateT_pure (CL_ProjEntry_typeAtI entry us targs pe))
                                        else
                                          CL_StateT_throw
                                            (CL_CheckError_notImplemented
                                               (CL_Str "projection without a native entry"))) in
                               if LENGTH targs = entry.numParams then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid (CL_Str "projection parameter mismatch"))) (\xr1.
                                 xdo_jp xr1)) in
                      if TT = sn then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str "invalid projection: the node names another structure"))) (\xr.
                        xdo_jp xr))
                | NONE =>
                      CL_StateT_throw
                        (CL_projMissError (CL_FEnv_findQ fe) (IS_SOME (CL_FEnv_findTableQ fe Tn)) Tn sn i
                           (LENGTH (CL_Expr_getAppArgsC te))))
          | _ =>
                CL_StateT_throw
                  (CL_CheckError_invalid
                     (CL_Str "invalid projection: not a structure-like type, or no such field"))))
    | CL_Expr_letE ty v b =>
          CL_StateT_bind ((KK eager).infer io depth ty) (\tty.
          CL_StateT_bind (CL_Cached_ensureSortI_open KK mode fe eager lv depth tty) (\xx.
          CL_StateT_bind ((KK eager).infer io depth v) (\tv.
          CL_StateT_bind ((KK eager).defeq depth tv ty) (\r.
          let xdo_jp = (\xr. CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob. (KK eager).infer io depth ob)) in
          if r then
            xdo_jp ()
          else
            CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "let value type mismatch"))) (\xr.
            xdo_jp xr)))))
    | CL_Expr_bvar _ =>
          CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

(* Lean: ConLeche.Cached.inferBodyIOI  ConLeche/Cached/CoreC.lean:1642-1692 *)
Definition CL_Cached_inferBodyIOI_open_def:
  CL_Cached_inferBodyIOI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    case e of
      CL_Expr_app _ _ =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
          CL_StateT_bind ((KK eager).infer T depth h) (\tf.
          CL_Cached_inferSpineIOI_open KK mode fe eager lv depth tf [] args)))
    | CL_Expr_forallE ty body =>
          CL_StateT_bind ((KK eager).infer T depth ty) (\tty.
          CL_StateT_bind ((KK eager).whnf depth tty) (\wtty.
          case wtty of
            CL_Expr_sort u =>
                CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
                CL_StateT_bind ((KK eager).infer T (depth + 1) ob) (\bt.
                CL_StateT_bind (CL_Cached_ensureSortI_open KK mode fe eager lv (depth + 1) bt) (\v.
                CL_StateT_bind (CL_StateT_pure (CL_Level_imax u v)) (\iu. CL_StateT_pure (CL_Expr_sort iu))))))
          | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
    | CL_Expr_lam ty body =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
          CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
          CL_StateT_bind ((KK eager).infer T (depth + 1) ob) (\bt.
          CL_StateT_bind (CL_Cached_abstract1M bt depth) (\bAbs. CL_StateT_pure (CL_Expr_forallE ty bAbs)))))
    | CL_Expr_letE _ v b => CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob. (KK eager).infer T depth ob)
    | _ => CL_Cached_inferBodyI_open KK mode fe eager lv T depth e
End

(* Lean: ConLeche.Cached.defeqBindersInnerI  ConLeche/Cached/CoreC.lean:1694-1703 *)
Definition CL_Cached_defeqBindersInnerI_open_def:
  CL_Cached_defeqBindersInnerI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv lam depth b1 b2 =
    CL_StateT_bind ((KK eager).defeq (depth + 1) b1 b2) (\r.
    if r then
      let xdo_jp = (\xr. CL_StateT_pure T) in
      if lam /\ CL_CheckMode_verifiedChecks mode then
        CL_StateT_bind ((KK eager).infer F (depth + 1) b1) (\t1.
        CL_StateT_bind ((KK eager).infer F (depth + 1) b2) (\t2.
        CL_StateT_bind ((KK eager).defeq (depth + 1) t1 t2) (\r1.
        if r1 then xdo_jp () else CL_StateT_pure F)))
      else
        xdo_jp ()
    else
      CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.defeqDomainI  ConLeche/Cached/CoreC.lean:1705-1711 *)
Definition CL_Cached_defeqDomainI_open_def:
  CL_Cached_defeqDomainI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth fvs ty1 ty2 dom2 =
    if ty1 = ty2 then
      CL_StateT_pure T
    else
      CL_StateT_bind (CL_Cached_instListRevM ty1 fvs 0) (\dom1. (KK eager).defeq depth dom1 dom2)
End

(* Lean: ConLeche.Cached.defeqBindersI  ConLeche/Cached/CoreC.lean:1713-1729 *)
Definition CL_Cached_defeqBindersI_open_def:
  CL_Cached_defeqBindersI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv lam x x1 x2 x3 x4 x5
    x6 =
    let (fuel, depth, fvs, ty1, body1, ty2, body2) = (x, x1, x2, x3, x4, x5, x6) in
    CL_StateT_bind (CL_Cached_instListRevM ty2 fvs 0) (\dom2.
    CL_StateT_bind (CL_Cached_defeqDomainI_open KK mode fe eager lv depth fvs ty1 ty2 dom2) (\r.
    if r then
      CL_StateT_bind (CL_StateT_pure (SNOC (CL_Expr_fvar depth dom2) fvs)) (\fvs'.
      case (fuel, CL_Expr_binderPairQ lam body1 body2) of
        (SUC fuel1, SOME (ty1', (body1', (ty2', body2')))) =>
            CL_Cached_defeqBindersI_open KK mode fe eager lv lam fuel1 (depth + 1) fvs' ty1' body1' ty2'
              body2'
      | (_, _) =>
            CL_StateT_bind (CL_Cached_instListRevM body1 fvs' 0) (\b1.
            CL_StateT_bind (CL_Cached_instListRevM body2 fvs' 0) (\b2.
            CL_Cached_defeqBindersInnerI_open KK mode fe eager lv lam depth b1 b2)))
    else
      CL_StateT_pure F))
Termination
  WF_REL_TAC ‘measure (\(KK, mode, fe, eager, lv, lam, fuel, depth, fvs, ty1, body1, ty2, body2). fuel)’ >> rw [] >> gvs []
End

(* Lean: ConLeche.Cached.quickDefEqI  ConLeche/Cached/CoreC.lean:1731-1747 *)
Definition CL_Cached_quickDefEqI_open_def:
  CL_Cached_quickDefEqI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    if a = b then
      CL_StateT_pure (SOME T)
    else
      case (a, b) of
        (CL_Expr_sort u, CL_Expr_sort v) =>
            CL_StateT_bind (CL_Cached_isEquivLM u v) (\r.
            CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\ok. CL_StateT_pure (SOME ok)))
      | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_StateT_pure (SOME (l1 = l2))
      | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
            CL_StateT_bind (CL_Cached_defeqBindersI_open KK mode fe eager lv F CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
            CL_StateT_pure (SOME ok))
      | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
            CL_StateT_bind (CL_Cached_defeqBindersI_open KK mode fe eager lv T CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
            CL_StateT_pure (SOME ok))
      | (_, _) => CL_StateT_pure NONE
End

(* Lean: ConLeche.Cached.defeqOffsetI  ConLeche/Cached/CoreC.lean:1749-1759 *)
Definition CL_Cached_defeqOffsetI_open_def:
  CL_Cached_defeqOffsetI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
      CL_StateT_pure (SOME T)
    else if CL_Expr_isLit a /\ CL_Expr_isLit b then
      CL_StateT_pure NONE
    else
      case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
        (SOME x, SOME y) => CL_StateT_bind ((KK eager).defeq depth x y) (\ok. CL_StateT_pure (SOME ok))
      | (_, _) => CL_StateT_pure NONE
End

(* Lean: ConLeche.Cached.tryUnfoldProjAppI  ConLeche/Cached/CoreC.lean:1761-1768 *)
Definition CL_Cached_tryUnfoldProjAppI_open_def:
  CL_Cached_tryUnfoldProjAppI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth e =
    if CL_Expr_headIsProj e then
      CL_StateT_bind ((KK eager).whnfCore F depth e) (\e'.
      if e' = e then CL_StateT_pure NONE else CL_StateT_pure (SOME e'))
    else
      CL_StateT_pure NONE
End

(* Lean: ConLeche.Cached.deltaQuickI  ConLeche/Cached/CoreC.lean:1770-1776 *)
Definition CL_Cached_deltaQuickI_open_def:
  CL_Cached_deltaQuickI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_quickDefEqI_open KK mode fe eager lv depth a b) (\r.
    case r of
      SOME T => CL_StateT_pure CL_DeltaStep_eq
    | SOME F => CL_StateT_pure CL_DeltaStep_diff
    | NONE => CL_StateT_pure (CL_DeltaStep_cont a b))
End

(* Lean: ConLeche.Cached.lazyDeltaStepI  ConLeche/Cached/CoreC.lean:1778-1826 *)
Definition CL_Cached_lazyDeltaStepI_open_def:
  CL_Cached_lazyDeltaStepI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe a)) (\r.
    CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe b)) (\r1.
    case (r, r1) of
      (F, F) => CL_StateT_pure CL_DeltaStep_unknown
    | (T, F) =>
          CL_StateT_bind (CL_Cached_tryUnfoldProjAppI_open KK mode fe eager lv depth b) (\r2.
          case r2 of
            SOME b2 => CL_Cached_deltaQuickI_open KK mode fe eager lv depth a b2
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r3.
                case r3 of
                  SOME a2 =>
                      CL_StateT_bind ((KK eager).whnfCore T depth a2) (\a3.
                      CL_Cached_deltaQuickI_open KK mode fe eager lv depth a3 b)
                | NONE => CL_StateT_pure CL_DeltaStep_unknown))
    | (F, T) =>
          CL_StateT_bind (CL_Cached_tryUnfoldProjAppI_open KK mode fe eager lv depth a) (\r2.
          case r2 of
            SOME a2 => CL_Cached_deltaQuickI_open KK mode fe eager lv depth a2 b
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r3.
                case r3 of
                  SOME b2 =>
                      CL_StateT_bind ((KK eager).whnfCore T depth b2) (\b3.
                      CL_Cached_deltaQuickI_open KK mode fe eager lv depth a b3)
                | NONE => CL_StateT_pure CL_DeltaStep_unknown))
    | (T, T) =>
          CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe a)) (\(ha:CL_ReducibilityHint).
          CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe b)) (\(hb:CL_ReducibilityHint).
          if CL_ReducibilityHint_lt hb ha then
            CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r2.
            case r2 of
              SOME a2 =>
                  CL_StateT_bind ((KK eager).whnfCore T depth a2) (\a3.
                  CL_Cached_deltaQuickI_open KK mode fe eager lv depth a3 b)
            | NONE => CL_StateT_pure CL_DeltaStep_unknown)
          else if CL_ReducibilityHint_lt ha hb then
            CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r2.
            case r2 of
              SOME b2 =>
                  CL_StateT_bind ((KK eager).whnfCore T depth b2) (\b3.
                  CL_Cached_deltaQuickI_open KK mode fe eager lv depth a b3)
            | NONE => CL_StateT_pure CL_DeltaStep_unknown)
          else
            CL_StateT_bind (CL_StateT_pure (CL_Cached_sameConstHeadsC a b)) (\r2.
            CL_StateT_bind (if CL_ReducibilityHint_sameRegular ha hb /\ r2 then
                 CL_Cached_defeqSpineI_open KK mode fe eager lv depth a b
               else
                 CL_StateT_pure F) (\r3.
            if r3 then
              CL_StateT_pure CL_DeltaStep_eq
            else
              CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r4.
              CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r5.
              case (r4, r5) of
                (SOME a2, SOME b2) =>
                    CL_StateT_bind ((KK eager).whnfCore T depth a2) (\a3.
                    CL_StateT_bind ((KK eager).whnfCore T depth b2) (\b3.
                    CL_Cached_deltaQuickI_open KK mode fe eager lv depth a3 b3))
              | (_, _) => CL_StateT_pure CL_DeltaStep_unknown))))))))
End

(* Lean: ConLeche.Cached.lazyDeltaReductionI  ConLeche/Cached/CoreC.lean:1828-1853 *)
Definition CL_Cached_lazyDeltaReductionI_open_def:
  CL_Cached_lazyDeltaReductionI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    case (x, x1, x2) of
      (0, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop"))
    | (SUC n, a, b) =>
          CL_StateT_bind (CL_Cached_defeqOffsetI_open KK mode fe eager lv depth a b) (\r.
          case r of
            SOME v => CL_StateT_pure (CL_LazyRes_verdict v)
          | NONE =>
                CL_StateT_bind (CL_StateT_pure (eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b)) (\fold.
                CL_StateT_bind (if fold then
                     CL_Cached_reduceNatI_open KK mode fe eager lv depth a
                   else
                     CL_StateT_pure NONE) (\r1.
                case r1 of
                  SOME a2 =>
                      CL_StateT_bind ((KK eager).defeq depth a2 b) (\v.
                      CL_StateT_pure (CL_LazyRes_verdict v))
                | NONE =>
                      CL_StateT_bind (if fold then
                           CL_Cached_reduceNatI_open KK mode fe eager lv depth b
                         else
                           CL_StateT_pure NONE) (\r2.
                      case r2 of
                        SOME b2 =>
                            CL_StateT_bind ((KK eager).defeq depth a b2) (\v.
                            CL_StateT_pure (CL_LazyRes_verdict v))
                      | NONE =>
                            CL_StateT_bind (CL_Cached_lazyDeltaStepI_open KK mode fe eager lv depth a b) (\r3.
                            case r3 of
                              CL_DeltaStep_cont a' b' =>
                                  CL_Cached_lazyDeltaReductionI_open KK mode fe eager lv depth n a' b'
                            | CL_DeltaStep_eq => CL_StateT_pure (CL_LazyRes_verdict T)
                            | CL_DeltaStep_diff => CL_StateT_pure (CL_LazyRes_verdict F)
                            | CL_DeltaStep_unknown => CL_StateT_pure (CL_LazyRes_unknown a b))))))
End

(* Lean: ConLeche.Cached.lazyDeltaProjReductionI  ConLeche/Cached/CoreC.lean:1855-1870 *)
Definition CL_Cached_lazyDeltaProjReductionI_open_def:
  CL_Cached_lazyDeltaProjReductionI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth sn i x
    x1
    x2 =
    case (x, x1, x2) of
      (0, _, _) =>
          CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop"))
    | (SUC n, a, b) =>
          CL_StateT_bind (CL_Cached_lazyDeltaStepI_open KK mode fe eager lv depth a b) (\r.
          case r of
            CL_DeltaStep_cont a' b' =>
                CL_Cached_lazyDeltaProjReductionI_open KK mode fe eager lv depth sn i n a' b'
          | CL_DeltaStep_eq => CL_StateT_pure T
          | CL_DeltaStep_diff =>
                CL_StateT_bind (CL_Cached_reduceProjCoreI_open KK mode fe eager lv depth sn i a) (\r1.
                case r1 of
                  SOME x3 =>
                      CL_StateT_bind (CL_Cached_reduceProjCoreI_open KK mode fe eager lv depth sn i b) (\r2.
                      case r2 of SOME y => (KK eager).defeq depth x3 y | NONE => (KK eager).defeq depth a b)
                | NONE => (KK eager).defeq depth a b)
          | CL_DeltaStep_unknown =>
                CL_StateT_bind (CL_Cached_reduceProjCoreI_open KK mode fe eager lv depth sn i a) (\r1.
                case r1 of
                  SOME x3 =>
                      CL_StateT_bind (CL_Cached_reduceProjCoreI_open KK mode fe eager lv depth sn i b) (\r2.
                      case r2 of SOME y => (KK eager).defeq depth x3 y | NONE => (KK eager).defeq depth a b)
                | NONE => (KK eager).defeq depth a b))
End

(* Lean: ConLeche.Cached.defeqProjPairI  ConLeche/Cached/CoreC.lean:1872-1881 *)
Definition CL_Cached_defeqProjPairI_open_def:
  CL_Cached_defeqProjPairI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    case (a, b) of
      (CL_Expr_proj s1 i1 e1, CL_Expr_proj s2 i2 e2) =>
          (if s1 = s2 /\ i1 = i2 then
             CL_Cached_lazyDeltaProjReductionI_open KK mode fe eager lv depth s1 i1 CL_defeqLoopFuel e1 e2
           else
             CL_StateT_pure F)
    | (_, _) => CL_StateT_pure F
End

(* Lean: ConLeche.Cached.defeqStuckI  ConLeche/Cached/CoreC.lean:1883-1931 *)
Definition CL_Cached_defeqStuckI_open_def:
  CL_Cached_defeqStuckI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    case (a, b) of
      (CL_Expr_lit l, CL_Expr_app fO _) =>
          (case (l, fO) of
             (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                 CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                 if r /\ usO = [] /\ fe.strLit then
                   CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                   (KK eager).defeq depth sc b)
                 else
                   CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
           | (_, _) => CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
    | (CL_Expr_app fO _, CL_Expr_lit l) =>
          (case (l, fO) of
             (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                 CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                 if r /\ usO = [] /\ fe.strLit then
                   CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                   (KK eager).defeq depth a sc)
                 else
                   CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
           | (_, _) => CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
    | (CL_Expr_fvar i _, CL_Expr_fvar j _) =>
          (if i = j then CL_StateT_pure T else CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
    | (CL_Expr_const n us, CL_Expr_const n' us') =>
          (if n = n' then
             CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
             if r1 then CL_StateT_pure T else CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b))
           else
             CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
    | (CL_Expr_app _ _, CL_Expr_app _ _) =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\as1.
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\as2.
          if LENGTH as1 = LENGTH as2 then
            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn a)) (\h1.
            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn b)) (\h2.
            CL_StateT_bind ((KK eager).defeq depth h1 h2) (\r.
            if r then
              CL_StateT_bind (CL_Cached_defEqListI_open KK mode fe eager lv depth as1 as2) (\r1.
              if r1 then CL_StateT_pure T else CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
            else
              CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)))
          else
            CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b))
    | (CL_Expr_lam ty1 body1, _) =>
          CL_StateT_bind (CL_Cached_etaCertI_open KK mode fe eager lv depth ty1 body1 b) (\r.
          if r then CL_StateT_pure T else CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
    | (_, CL_Expr_lam ty2 body2) =>
          CL_StateT_bind (CL_Cached_etaCertI_open KK mode fe eager lv depth ty2 body2 a) (\r.
          if r then CL_StateT_pure T else CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b)
    | (_, _) => CL_Cached_stuckIrrelI_open KK mode fe eager lv depth a b
End

(* Lean: ConLeche.Cached.defeqLazyI  ConLeche/Cached/CoreC.lean:1933-1955 *)
Definition CL_Cached_defeqLazyI_open_def:
  CL_Cached_defeqLazyI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_quickDefEqI_open KK mode fe eager lv depth a b) (\r.
    case r of
      SOME v => CL_StateT_pure v
    | NONE =>
          CL_StateT_bind (CL_Cached_propIrrelI_open KK mode fe eager lv depth a b) (\r1.
          if r1 then
            CL_StateT_pure T
          else
            CL_StateT_bind ((KK eager).whnfCore T depth a) (\a'.
            CL_StateT_bind ((KK eager).whnfCore T depth b) (\b'.
            CL_StateT_bind (CL_Cached_quickDefEqI_open KK mode fe eager lv depth a' b') (\r2.
            case r2 of
              SOME v => CL_StateT_pure v
            | NONE =>
                  CL_StateT_bind (CL_Cached_lazyDeltaReductionI_open KK mode fe eager lv depth CL_defeqLoopFuel a' b') (\r3.
                  case r3 of
                    CL_LazyRes_verdict v => CL_StateT_pure v
                  | CL_LazyRes_unknown a1 b1 =>
                        CL_StateT_bind (CL_Cached_defeqProjPairI_open KK mode fe eager lv depth a1 b1) (\r4.
                        if r4 then
                          CL_StateT_pure T
                        else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
                          CL_Cached_defeqStuckI_open KK mode fe eager lv depth a1 b1
                        else
                          CL_StateT_bind ((KK eager).whnfCore F depth a1) (\a2.
                          CL_StateT_bind ((KK eager).whnfCore F depth b1) (\b2.
                          if a2 = a1 /\ b2 = b1 then
                            CL_Cached_defeqStuckI_open KK mode fe eager lv depth a1 b1
                          else
                            (KK eager).defeq depth a2 b2)))))))))
End

(* Lean: ConLeche.Cached.defeqBodyI  ConLeche/Cached/CoreC.lean:1957-1977 *)
Definition CL_Cached_defeqBodyI_open_def:
  CL_Cached_defeqBodyI_open (KK:bool -> CL_Cached_Knot) mode (fe:CL_FEnv) eager lv depth a b =
    if a = b then
      CL_StateT_pure T
    else
      case CL_Cached_ctorTargetForC fe eager a b of
        SOME c =>
            CL_StateT_bind ((KK eager).whnf depth a) (\w.
            case CL_Cached_ctorHeadAgainstC fe c w of
              SOME T => CL_Cached_defeqLazyI_open KK mode fe eager lv depth w b
            | SOME F => CL_StateT_pure F
            | NONE => CL_Cached_defeqLazyI_open KK mode fe eager lv depth a b)
      | NONE =>
            (case CL_Cached_ctorTargetForC fe eager b a of
               SOME c =>
                   CL_StateT_bind ((KK eager).whnf depth b) (\w.
                   case CL_Cached_ctorHeadAgainstC fe c w of
                     SOME T => CL_Cached_defeqLazyI_open KK mode fe eager lv depth a w
                   | SOME F => CL_StateT_pure F
                   | NONE => CL_Cached_defeqLazyI_open KK mode fe eager lv depth a b)
             | NONE => CL_Cached_defeqLazyI_open KK mode fe eager lv depth a b)
End

(* The entry points at every fuel level: at `SUC lv` they run the bodies over the entry points at `lv` *)
Definition CL_Cached_knot_def:
  CL_Cached_knot mode fe 0 =
    (\eager.
       <| whnfCore := (\x x1 x2. CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))) ;
          whnf := (\x x1. CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))) ;
          infer := (\x x1 x2. CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))) ;
          defeq := (\x x1 x2. CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))) ;
          defeqE := (\x x1 x2. CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))) |>) /\
  CL_Cached_knot mode fe (SUC lv) =
    (\eager.
       <| whnfCore := (\c d e.
                       CL_Cached_whnfCoreBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv c d e) ;
          whnf := (\d e.
                   if CL_Cached_whnfEasy e then
                     CL_StateT_pure e
                   else
                     CL_Cached_memoEI (\(x:CL_Cached_CState). x.whnfC)
                       (\(st:CL_Cached_CState) mp.
                          (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := mp ; inferC := st.inferC ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                       (\d1 e1. CL_Cached_whnfBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv d1 e1)
                       d
                       e) ;
          infer := (\io d e.
                    if io then
                      CL_Cached_memoEI (\(x:CL_Cached_CState). x.inferIOC)
                        (\(st:CL_Cached_CState) mp.
                           (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := st.inferC ; inferIOC := mp ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                        (\d1 e1.
                           CL_Cached_inferBodyIOI_open (CL_Cached_knot mode fe lv) mode fe eager lv d1 e1)
                        d
                        e
                    else
                      CL_Cached_memoEI (\(x:CL_Cached_CState). x.inferC)
                        (\(st:CL_Cached_CState) mp.
                           (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := mp ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                        (\d1 e1.
                           CL_Cached_inferBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv F d1 e1)
                        d
                        e) ;
          defeq := (\d a b.
                    CL_Cached_memoBI
                      (\d1 a1 b1.
                         CL_Cached_defeqBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv d1 a1 b1)
                      d
                      a
                      b) ;
          defeqE := (\d a b.
                     CL_Cached_withEagerMemos eager
                       (CL_Cached_memoBI
                          (\d1 a1 b1.
                             CL_Cached_defeqBodyI_open (CL_Cached_knot mode fe lv) mode fe T lv d1 a1 b1)
                          d
                          a
                          b)) |>)
End

Definition CL_Cached_reduceNatI_viaKnot:
  (CL_Cached_reduceNatI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_reduceNatI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_iotaCertsFullIAux_viaKnot:
  (CL_Cached_iotaCertsFullIAux : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_iotaCertsFullIAux_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_iotaCertsFullI_viaKnot:
  (CL_Cached_iotaCertsFullI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_iotaCertsFullI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defEqListI_viaKnot:
  (CL_Cached_defEqListI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defEqListI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_iotaIndexOkI_viaKnot:
  (CL_Cached_iotaIndexOkI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_iotaIndexOkI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqSpineI_viaKnot:
  (CL_Cached_defeqSpineI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqSpineI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_proofIrrelI_viaKnot:
  (CL_Cached_proofIrrelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_proofIrrelI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_propIrrelI_viaKnot:
  (CL_Cached_propIrrelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_propIrrelI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_structEtaCertWithI_viaKnot:
  (CL_Cached_structEtaCertWithI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_structEtaCertWithI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_structEtaFullI_viaKnot:
  (CL_Cached_structEtaFullI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_structEtaFullI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_structEtaExpandI_viaKnot:
  (CL_Cached_structEtaExpandI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_structEtaExpandI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_structEtaCertI_viaKnot:
  (CL_Cached_structEtaCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_structEtaCertI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_isPropTypeI_viaKnot:
  (CL_Cached_isPropTypeI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_isPropTypeI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_unitLikeFieldsI_viaKnot:
  (CL_Cached_unitLikeFieldsI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_unitLikeFieldsI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_unitLikeStructI_viaKnot:
  (CL_Cached_unitLikeStructI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_unitLikeStructI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_unitLikeLoopI_viaKnot:
  (CL_Cached_unitLikeLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_unitLikeLoopI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_structUnitCertI_viaKnot:
  (CL_Cached_structUnitCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_structUnitCertI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_etaCertI_viaKnot:
  (CL_Cached_etaCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_etaCertI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_stuckIrrelI_viaKnot:
  (CL_Cached_stuckIrrelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_stuckIrrelI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_formerSortLoopI_viaKnot:
  (CL_Cached_formerSortLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Level option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_formerSortLoopI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_formerNeverZeroI_viaKnot:
  (CL_Cached_formerNeverZeroI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_formerNeverZeroI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_familyNeverZeroI_viaKnot:
  (CL_Cached_familyNeverZeroI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_familyNeverZeroI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_iotaCase3I_viaKnot:
  (CL_Cached_iotaCase3I : CL_CheckMode -> CL_FEnv -> bool -> num -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_iotaCase3I_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_majorToCtorI_viaKnot:
  (CL_Cached_majorToCtorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_majorToCtorI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_litMajorToCtorI_viaKnot:
  (CL_Cached_litMajorToCtorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_litMajorToCtorI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_projLitToCtorI_viaKnot:
  (CL_Cached_projLitToCtorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_projLitToCtorI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_prepareMajorI_viaKnot:
  (CL_Cached_prepareMajorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_prepareMajorI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_iotaRecI_viaKnot:
  (CL_Cached_iotaRecI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> CL_Level list -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_iotaRecI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_reduceProjCoreI_viaKnot:
  (CL_Cached_reduceProjCoreI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_reduceProjCoreI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfAppI_viaKnot:
  (CL_Cached_whnfAppI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfAppI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfStuckI_viaKnot:
  (CL_Cached_whnfStuckI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfStuckI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfCoreStepI_viaKnot:
  (CL_Cached_whnfCoreStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfCoreStepI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfCoreLoopI_viaKnot:
  (CL_Cached_whnfCoreLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr list -> CL_Expr list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfCoreLoopI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfCoreBodyI_viaKnot:
  (CL_Cached_whnfCoreBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfCoreBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqArgI_viaKnot:
  (CL_Cached_defeqArgI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqArgI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferSpineI_viaKnot:
  (CL_Cached_inferSpineI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferSpineI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferSpineIOI_viaKnot:
  (CL_Cached_inferSpineIOI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferSpineIOI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfLoopI_viaKnot:
  (CL_Cached_whnfLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfLoopI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfBodyI_viaKnot:
  (CL_Cached_whnfBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_whnfBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_ensureSortI_viaKnot:
  (CL_Cached_ensureSortI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Level # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_ensureSortI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_checkGuardRowsI_viaKnot:
  (CL_Cached_checkGuardRowsI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_Level -> (num # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_checkGuardRowsI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_projGuardSortI_viaKnot:
  (CL_Cached_projGuardSortI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Level option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_projGuardSortI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_checkProjRowsI_viaKnot:
  (CL_Cached_checkProjRowsI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ProjEntry -> CL_Level list -> CL_Level -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_checkProjRowsI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_checkProjGuardI_viaKnot:
  (CL_Cached_checkProjGuardI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ProjEntry -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_checkProjGuardI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferLamsLeafI_viaKnot:
  (CL_Cached_inferLamsLeafI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferLamsLeafI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferLamsI_viaKnot:
  (CL_Cached_inferLamsI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferLamsI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferPisLeafI_viaKnot:
  (CL_Cached_inferPisLeafI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferPisLeafI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferPisI_viaKnot:
  (CL_Cached_inferPisI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferPisI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferBodyI_viaKnot:
  (CL_Cached_inferBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_inferBodyIOI_viaKnot:
  (CL_Cached_inferBodyIOI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_inferBodyIOI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqBindersInnerI_viaKnot:
  (CL_Cached_defeqBindersInnerI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqBindersInnerI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqDomainI_viaKnot:
  (CL_Cached_defeqDomainI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqDomainI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqBindersI_viaKnot:
  (CL_Cached_defeqBindersI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqBindersI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_quickDefEqI_viaKnot:
  (CL_Cached_quickDefEqI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_quickDefEqI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqOffsetI_viaKnot:
  (CL_Cached_defeqOffsetI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqOffsetI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_tryUnfoldProjAppI_viaKnot:
  (CL_Cached_tryUnfoldProjAppI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_tryUnfoldProjAppI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_deltaQuickI_viaKnot:
  (CL_Cached_deltaQuickI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_DeltaStep # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_deltaQuickI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_lazyDeltaStepI_viaKnot:
  (CL_Cached_lazyDeltaStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_DeltaStep # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_lazyDeltaStepI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_lazyDeltaReductionI_viaKnot:
  (CL_Cached_lazyDeltaReductionI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_lazyDeltaReductionI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_lazyDeltaProjReductionI_viaKnot:
  (CL_Cached_lazyDeltaProjReductionI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_lazyDeltaProjReductionI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqProjPairI_viaKnot:
  (CL_Cached_defeqProjPairI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqProjPairI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqStuckI_viaKnot:
  (CL_Cached_defeqStuckI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqStuckI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqLazyI_viaKnot:
  (CL_Cached_defeqLazyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqLazyI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_defeqBodyI_viaKnot:
  (CL_Cached_defeqBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    CL_Cached_defeqBodyI_open (CL_Cached_knot mode fe lv) mode fe eager lv
End

Definition CL_Cached_whnfCoreI_viaKnot:
  (CL_Cached_whnfCoreI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    (CL_Cached_knot mode fe lv eager).whnfCore
End

Definition CL_Cached_whnfI_viaKnot:
  (CL_Cached_whnfI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    (CL_Cached_knot mode fe lv eager).whnf
End

Definition CL_Cached_inferI_viaKnot:
  (CL_Cached_inferI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except) mode fe eager lv =
    (CL_Cached_knot mode fe lv eager).infer
End

Definition CL_Cached_defeqI_viaKnot:
  (CL_Cached_defeqI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    (CL_Cached_knot mode fe lv eager).defeq
End

Definition CL_Cached_defeqEI_viaKnot:
  (CL_Cached_defeqEI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except) mode fe eager lv =
    (CL_Cached_knot mode fe lv eager).defeqE
End

val CL_Cached_block_finals = [CL_Cached_reduceNatI_viaKnot, CL_Cached_iotaCertsFullIAux_viaKnot, CL_Cached_iotaCertsFullI_viaKnot, CL_Cached_defEqListI_viaKnot, CL_Cached_iotaIndexOkI_viaKnot, CL_Cached_defeqSpineI_viaKnot, CL_Cached_proofIrrelI_viaKnot, CL_Cached_propIrrelI_viaKnot, CL_Cached_structEtaCertWithI_viaKnot, CL_Cached_structEtaFullI_viaKnot, CL_Cached_structEtaExpandI_viaKnot, CL_Cached_structEtaCertI_viaKnot, CL_Cached_isPropTypeI_viaKnot, CL_Cached_unitLikeFieldsI_viaKnot, CL_Cached_unitLikeStructI_viaKnot, CL_Cached_unitLikeLoopI_viaKnot, CL_Cached_structUnitCertI_viaKnot, CL_Cached_etaCertI_viaKnot, CL_Cached_stuckIrrelI_viaKnot, CL_Cached_formerSortLoopI_viaKnot, CL_Cached_formerNeverZeroI_viaKnot, CL_Cached_familyNeverZeroI_viaKnot, CL_Cached_iotaCase3I_viaKnot, CL_Cached_majorToCtorI_viaKnot, CL_Cached_litMajorToCtorI_viaKnot, CL_Cached_projLitToCtorI_viaKnot, CL_Cached_prepareMajorI_viaKnot, CL_Cached_iotaRecI_viaKnot, CL_Cached_reduceProjCoreI_viaKnot, CL_Cached_whnfAppI_viaKnot, CL_Cached_whnfStuckI_viaKnot, CL_Cached_whnfCoreStepI_viaKnot, CL_Cached_whnfCoreLoopI_viaKnot, CL_Cached_whnfCoreBodyI_viaKnot, CL_Cached_defeqArgI_viaKnot, CL_Cached_inferSpineI_viaKnot, CL_Cached_inferSpineIOI_viaKnot, CL_Cached_whnfLoopI_viaKnot, CL_Cached_whnfBodyI_viaKnot, CL_Cached_ensureSortI_viaKnot, CL_Cached_checkGuardRowsI_viaKnot, CL_Cached_projGuardSortI_viaKnot, CL_Cached_checkProjRowsI_viaKnot, CL_Cached_checkProjGuardI_viaKnot, CL_Cached_inferLamsLeafI_viaKnot, CL_Cached_inferLamsI_viaKnot, CL_Cached_inferPisLeafI_viaKnot, CL_Cached_inferPisI_viaKnot, CL_Cached_inferBodyI_viaKnot, CL_Cached_inferBodyIOI_viaKnot, CL_Cached_defeqBindersInnerI_viaKnot, CL_Cached_defeqDomainI_viaKnot, CL_Cached_defeqBindersI_viaKnot, CL_Cached_quickDefEqI_viaKnot, CL_Cached_defeqOffsetI_viaKnot, CL_Cached_tryUnfoldProjAppI_viaKnot, CL_Cached_deltaQuickI_viaKnot, CL_Cached_lazyDeltaStepI_viaKnot, CL_Cached_lazyDeltaReductionI_viaKnot, CL_Cached_lazyDeltaProjReductionI_viaKnot, CL_Cached_defeqProjPairI_viaKnot, CL_Cached_defeqStuckI_viaKnot, CL_Cached_defeqLazyI_viaKnot, CL_Cached_defeqBodyI_viaKnot, CL_Cached_whnfCoreI_viaKnot, CL_Cached_whnfI_viaKnot, CL_Cached_inferI_viaKnot, CL_Cached_defeqI_viaKnot, CL_Cached_defeqEI_viaKnot];

(* Lean: ConLeche.Cached.reduceNatI  ConLeche/Cached/CoreC.lean:446-500 *)
Theorem CL_Cached_reduceNatI_def:
  CL_Cached_reduceNatI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_app f1 b =>
           (case f1 of
              CL_Expr_const c us =>
                  (case us of
                     _ :: _ => CL_StateT_pure NONE
                   | [] =>
                         CL_StateT_bind (CL_StateT_pure c) (\cn.
                         if cn = CL_natSuccName /\ fe.natLit then
                           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b) (\w.
                           CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w)) (\r.
                           case r of
                             SOME n =>
                                 CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                                 let xdo_jp = (\xr.
                                          CL_StateT_bind (CL_StateT_pure (CL_Expr_lit (CL_Literal_natVal (n + 1)))) (\r1.
                                          CL_StateT_pure (SOME r1))) in
                                 if CL_Cached_natSizeBytes (n + 1) > maxNatSize then
                                   CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr.
                                   xdo_jp xr)
                                 else
                                   xdo_jp ())
                           | NONE => CL_StateT_pure NONE))
                         else
                           CL_StateT_pure NONE))
            | CL_Expr_app f2 a =>
                  (case f2 of
                     CL_Expr_const c us =>
                         (case us of
                            _ :: _ => CL_StateT_pure NONE
                          | [] =>
                                (case CL_Cached_NatBinOp_ofNameQ c of
                                   SOME opp =>
                                       CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth a) (\w1.
                                       CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w1)) (\r.
                                       case r of
                                         SOME n1 =>
                                             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b) (\w2.
                                             CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w2)) (\r1.
                                             case r1 of
                                               SOME n2 =>
                                                   CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                                                   case CL_Cached_natOpRefusal maxNatSize opp n1 n2 of
                                                     SOME err => CL_StateT_throw err
                                                   | NONE =>
                                                         CL_StateT_bind (CL_StateT_pure
                                                              (CL_Cached_NatBinOp_result opp n1 n2)) (\x.
                                                         let xdo_jp = (\xr. CL_StateT_pure (SOME x)) in
                                                         if CL_Cached_natResultRefused maxNatSize opp x then
                                                           CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr.
                                                           xdo_jp xr)
                                                         else
                                                           xdo_jp ()))
                                             | NONE => CL_StateT_pure NONE))
                                       | NONE => CL_StateT_pure NONE))
                                 | NONE => CL_StateT_pure NONE))
                   | _ => CL_StateT_pure NONE)
            | _ => CL_StateT_pure NONE)
     | _ => CL_StateT_pure NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_reduceNatI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.iotaCertsFullIAux  ConLeche/Cached/CoreC.lean:502-526 *)
Theorem CL_Cached_iotaCertsFullIAux_def:
  CL_Cached_iotaCertsFullIAux mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    (case (x, x1, x2) of
       (_, _, []) => CL_StateT_pure T
     | (ty, acc, arg :: rest) =>
           (case ty of
              CL_Expr_forallE dom body =>
                  CL_StateT_bind (CL_Cached_instListM dom acc 0) (\dom'.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv F depth arg) (\ta.
                  CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth ta dom') (\r.
                  if r then
                    CL_Cached_iotaCertsFullIAux mode fe eager lv depth body (arg :: acc) rest
                  else
                    CL_StateT_pure F)))
            | CL_Expr_bvar _ =>
                  (case acc of
                     [] => CL_StateT_pure F
                   | _ :: _ =>
                         CL_StateT_bind (CL_Cached_instListM ty acc 0) (\ty'.
                         CL_Cached_iotaCertsFullIAux mode fe eager lv depth ty' [] (arg :: rest)))
            | _ => CL_StateT_pure F))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_iotaCertsFullIAux_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.iotaCertsFullI  ConLeche/Cached/CoreC.lean:528-532 *)
Theorem CL_Cached_iotaCertsFullI_def:
  CL_Cached_iotaCertsFullI mode (fe:CL_FEnv) eager lv depth ty args =
    CL_Cached_iotaCertsFullIAux mode fe eager lv depth ty [] args
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_iotaCertsFullI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defEqListI  ConLeche/Cached/CoreC.lean:534-543 *)
Theorem CL_Cached_defEqListI_def:
  CL_Cached_defEqListI mode (fe:CL_FEnv) eager lv depth x x1 =
    (case (x, x1) of
       ([], []) => CL_StateT_pure T
     | (a :: ass, b :: bs) =>
           CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a b) (\r.
           if r then CL_Cached_defEqListI mode fe eager lv depth ass bs else CL_StateT_pure F)
     | (_, _) => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defEqListI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.iotaIndexOkI  ConLeche/Cached/CoreC.lean:545-556 *)
Theorem CL_Cached_iotaIndexOkI_def:
  CL_Cached_iotaIndexOkI mode (fe:CL_FEnv) eager lv depth mI rP cnP tyCtor margs idx =
    (if mI = rP then
       CL_StateT_pure T
     else
       CL_StateT_bind (CL_Cached_piResidualM tyCtor margs) (\r.
       case r of
         SOME residual =>
             CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC residual)) (\resArgs.
             CL_Cached_defEqListI mode fe eager lv depth (DROP cnP resArgs) idx)
       | NONE => CL_StateT_pure F))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_iotaIndexOkI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqSpineI  ConLeche/Cached/CoreC.lean:558-575 *)
Theorem CL_Cached_defeqSpineI_def:
  CL_Cached_defeqSpineI mode (fe:CL_FEnv) eager lv depth a b =
    (case CL_Expr_getAppFn a of
       CL_Expr_const n us =>
           (case CL_Expr_getAppFn b of
              CL_Expr_const n' us' =>
                  CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                  CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\bargs.
                  if n = n' /\ LENGTH aargs = LENGTH bargs then
                    CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                    case r of
                      SOME T => CL_Cached_defEqListI mode fe eager lv depth (REVERSE aargs) (REVERSE bargs)
                    | _ => CL_StateT_pure F)
                  else
                    CL_StateT_pure F))
            | _ => CL_StateT_pure F)
     | _ => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqSpineI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.proofIrrelI  ConLeche/Cached/CoreC.lean:577-597 *)
Theorem CL_Cached_proofIrrelI_def:
  CL_Cached_proofIrrelI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth ta) (\tta.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tta) (\wtta.
    case wtta of
      CL_Expr_sort uT =>
          CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
          CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
          CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
          CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
          CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth tb) (\ttb.
          CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ttb) (\wttb.
          case wttb of
            CL_Expr_sort vT =>
                CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                CL_StateT_pure (okA /\ okB))))
          | _ => CL_StateT_pure F))))))
    | _ => CL_StateT_pure F)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_proofIrrelI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.propIrrelI  ConLeche/Cached/CoreC.lean:599-626 *)
Theorem CL_Cached_propIrrelI_def:
  CL_Cached_propIrrelI mode (fe:CL_FEnv) eager lv depth a b =
    (if CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a \/
        CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
       CL_StateT_pure F
     else if CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a /\
        CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
       CL_StateT_pure T
     else
       CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
       CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth ta) (\tta.
       CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tta) (\wtta.
       case wtta of
         CL_Expr_sort uT =>
             CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
             CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
             CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
             CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth tb) (\ttb.
             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ttb) (\wttb.
             case wttb of
               CL_Expr_sort vT =>
                   CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                   CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                   CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                   CL_StateT_pure (okA /\ okB))))
             | _ => CL_StateT_pure F))))))
       | _ => CL_StateT_pure F))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_propIrrelI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.structEtaCertWithI  ConLeche/Cached/CoreC.lean:628-666 *)
Theorem CL_Cached_structEtaCertWithI_def:
  CL_Cached_structEtaCertWithI mode (fe:CL_FEnv) eager lv depth a b wtb =
    (case CL_Expr_getAppFn a of
       CL_Expr_const c us =>
           CL_StateT_bind (CL_StateT_pure c) (\cn.
           case CL_FEnv_findQ fe cn of
             SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF _) =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                 if LENGTH aargs = cnP + cnF then
                   case CL_Expr_getAppFn wtb of
                     CL_Expr_const TT us' =>
                         CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                         case CL_FEnv_findQ fe Tn of
                           SOME (CL_ConstantInfo_indInfo cvT caps) =>
                               (case CL_FEnv_findTableQ fe Tn of
                                  SOME (tbl:CL_ProjTable) =>
                                      CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC wtb)) (\targs.
                                      if caps.eta /\
                                         tbl.ctor = cn /\
                                         LENGTH targs = tbl.numParams /\
                                         LENGTH us' = LENGTH cvT.levelParams /\
                                         cvc.levelParams = cvT.levelParams then
                                        CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                                        CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
                                        if r1 then
                                          CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth
                                               (TAKE tbl.numParams aargs)
                                               targs) (\r2.
                                          if r2 then
                                            CL_StateT_bind (CL_Cached_projNodesI TT b (COUNT_LIST tbl.numFields)) (\projs.
                                            CL_Cached_defEqListI mode fe eager lv depth
                                              (DROP tbl.numParams aargs)
                                              projs)
                                          else
                                            CL_StateT_pure F)
                                        else
                                          CL_StateT_pure F))
                                      else
                                        CL_StateT_pure F)
                                | NONE => CL_StateT_pure F)
                         | _ => CL_StateT_pure F)
                   | _ => CL_StateT_pure F
                 else
                   CL_StateT_pure F)
           | _ => CL_StateT_pure F)
     | _ => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_structEtaCertWithI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.structEtaFullI  ConLeche/Cached/CoreC.lean:668-678 *)
Theorem CL_Cached_structEtaFullI_def:
  CL_Cached_structEtaFullI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
    if sh then
      CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
      CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tb) (\wtb.
      CL_Cached_structEtaCertWithI mode fe eager lv depth a b wtb))
    else
      CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_structEtaFullI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.structEtaExpandI  ConLeche/Cached/CoreC.lean:680-689 *)
Theorem CL_Cached_structEtaExpandI_def:
  CL_Cached_structEtaExpandI mode (fe:CL_FEnv) eager lv x x1 x2 x3 x4 =
    (case (x, x1, x2, x3, x4) of
       (0, depth, a, b, _) => CL_Cached_structEtaFullI mode fe eager lv depth a b
     | (SUC k, depth, a, b, CL_Expr_forallE dom body) =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth dom)) (\fv.
           CL_StateT_bind (CL_Cached_inst1M body fv 0) (\body'.
           CL_Cached_structEtaExpandI mode fe eager lv k (depth + 1) (CL_Expr_app a fv) (CL_Expr_app b fv)
             body'))
     | (SUC _, _, _, _, _) => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_structEtaExpandI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.structEtaCertI  ConLeche/Cached/CoreC.lean:691-704 *)
Theorem CL_Cached_structEtaCertI_def:
  CL_Cached_structEtaCertI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
    if sh then
      CL_Cached_structEtaFullI mode fe eager lv depth a b
    else
      case CL_Cached_etaCtorPartialC fe a of
        SOME k =>
            (if ~CL_Expr_ioNeutral b then
               CL_StateT_pure F
             else
               CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
               CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
               CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tb ta) (\r.
               if r then CL_Cached_structEtaExpandI mode fe eager lv k depth a b ta else CL_StateT_pure F))))
      | NONE => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_structEtaCertI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.isPropTypeI  ConLeche/Cached/CoreC.lean:706-715 *)
Theorem CL_Cached_isPropTypeI_def:
  CL_Cached_isPropTypeI mode (fe:CL_FEnv) eager lv depth TT =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth TT) (\tt.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tt) (\w.
    case w of
      CL_Expr_sort u =>
          CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
          CL_StateT_bind (CL_Cached_isEquivLM u z) (\r. CL_liftFueled (CL_Str "level comparison") r))
    | _ => CL_StateT_pure F))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_isPropTypeI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.unitLikeFieldsI  ConLeche/Cached/CoreC.lean:717-731 *)
Theorem CL_Cached_unitLikeFieldsI_def:
  CL_Cached_unitLikeFieldsI mode (fe:CL_FEnv) eager lv ulf x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_pure T
     | (SUC n, depth, CL_Expr_forallE dom body) =>
           CL_StateT_bind (CL_Cached_isPropTypeI mode fe eager lv depth dom) (\r.
           if r then
             CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
             CL_Cached_unitLikeFieldsI mode fe eager lv ulf n (depth + 1) body')
           else
             CL_StateT_bind (CL_Cached_unitLikeLoopI mode fe eager lv ulf depth dom) (\r1.
             if r1 then
               CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
               CL_Cached_unitLikeFieldsI mode fe eager lv ulf n (depth + 1) body')
             else
               CL_StateT_pure F))
     | (SUC _, _, _) => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_unitLikeFieldsI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.unitLikeStructI  ConLeche/Cached/CoreC.lean:733-739 *)
Theorem CL_Cached_unitLikeStructI_def:
  CL_Cached_unitLikeStructI mode (fe:CL_FEnv) eager lv ulf depth w =
    (case CL_Cached_unitLikeShapeF fe w of
       SOME (tele, n) => CL_Cached_unitLikeFieldsI mode fe eager lv ulf n depth tele
     | NONE => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_unitLikeFieldsI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.unitLikeLoopI  ConLeche/Cached/CoreC.lean:741-751 *)
Theorem CL_Cached_unitLikeLoopI_def:
  CL_Cached_unitLikeLoopI mode (fe:CL_FEnv) eager lv x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_pure F
     | (SUC fuel, depth, TT) =>
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth TT) (\w.
           case w of
             CL_Expr_forallE dom body =>
                 CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
                 CL_Cached_unitLikeLoopI mode fe eager lv fuel (depth + 1) body')
           | _ => CL_Cached_unitLikeStructI mode fe eager lv fuel depth w))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_unitLikeFieldsI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.structUnitCertI  ConLeche/Cached/CoreC.lean:753-765 *)
Theorem CL_Cached_structUnitCertI_def:
  CL_Cached_structUnitCertI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ta) (\wta.
    if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
      CL_StateT_pure F
    else
      CL_StateT_bind (CL_Cached_unitLikeLoopI mode fe eager lv CL_unitLikeFuel depth wta) (\r.
      if r then
        CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
        CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tb) (\wtb.
        if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then
          CL_StateT_pure F
        else
          CL_Cached_defeqI mode fe eager lv depth wta wtb))
      else
        CL_StateT_pure F)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_structUnitCertI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.etaCertI  ConLeche/Cached/CoreC.lean:767-791 *)
Theorem CL_Cached_etaCertI_def:
  CL_Cached_etaCertI mode (fe:CL_FEnv) eager lv depth ty1 body1 b =
    (if ~CL_Expr_ioNeutral b then
       CL_StateT_pure F
     else
       CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
       CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tb) (\wtb.
       case wtb of
         CL_Expr_forallE ty2 cod2 =>
             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth ty2 ty1) (\r.
             if r then
               CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty1)) (\fv.
               CL_StateT_bind (CL_Cached_inst1M body1 fv 0) (\b1.
               CL_StateT_bind (CL_StateT_pure (CL_Expr_app b fv)) (\ba.
               CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) b1 ba) (\r1.
               if r1 then
                 let xdo_jp = (\xr. CL_StateT_pure T) in
                 if CL_CheckMode_verifiedChecks mode then
                   CL_StateT_bind (CL_Cached_inferI mode fe eager lv F (depth + 1) b1) (\t1.
                   CL_StateT_bind (CL_Cached_inst1M cod2 fv 0) (\t2.
                   CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) t1 t2) (\r2.
                   if r2 then xdo_jp () else CL_StateT_pure F)))
                 else
                   xdo_jp ()
               else
                 CL_StateT_pure F))))
             else
               CL_StateT_pure F)
       | _ => CL_StateT_pure F)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_etaCertI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.stuckIrrelI  ConLeche/Cached/CoreC.lean:793-800 *)
Theorem CL_Cached_stuckIrrelI_def:
  CL_Cached_stuckIrrelI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_structEtaCertI mode fe eager lv depth a b) (\r.
    if r then
      CL_StateT_pure T
    else
      CL_StateT_bind (CL_Cached_structEtaCertI mode fe eager lv depth b a) (\r1.
      if r1 then
        CL_StateT_pure T
      else
        CL_StateT_bind (CL_Cached_structUnitCertI mode fe eager lv depth a b) (\r2.
        if r2 then CL_StateT_pure T else CL_Cached_proofIrrelI mode fe eager lv depth a b)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_stuckIrrelI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.formerSortLoopI  ConLeche/Cached/CoreC.lean:802-816 *)
Theorem CL_Cached_formerSortLoopI_def:
  CL_Cached_formerSortLoopI mode (fe:CL_FEnv) eager lv x x1 x2 =
    (case (x, x1, x2) of
       (d, 0, e) =>
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv d e) (\w.
           case w of CL_Expr_sort s => CL_StateT_pure (SOME s) | _ => CL_StateT_pure NONE)
     | (d, SUC n, e) =>
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv d e) (\w.
           case w of
             CL_Expr_forallE dom b =>
                 CL_StateT_bind (CL_Cached_inst1M b (CL_Expr_fvar d dom) 0) (\b'.
                 CL_Cached_formerSortLoopI mode fe eager lv (d + 1) n b')
           | _ => CL_StateT_pure NONE))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_formerSortLoopI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.formerNeverZeroI  ConLeche/Cached/CoreC.lean:818-829 *)
Theorem CL_Cached_formerNeverZeroI_def:
  CL_Cached_formerNeverZeroI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
    (case CL_formerResSort cvT.type of
       SOME _ => CL_StateT_pure (CL_formerNeverZero cvT us)
     | NONE =>
           CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
           CL_StateT_bind (CL_Cached_formerSortLoopI mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
           case oo of
             SOME s => CL_StateT_pure (CL_PropWhen_isNever (CL_Level_zeronessOf s))
           | NONE => CL_StateT_pure F)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_formerNeverZeroI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.familyNeverZeroI  ConLeche/Cached/CoreC.lean:831-835 *)
Theorem CL_Cached_familyNeverZeroI_def:
  CL_Cached_familyNeverZeroI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
    (if caps.neverZero then CL_StateT_pure T else CL_Cached_formerNeverZeroI mode fe eager lv cvT caps us)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_familyNeverZeroI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.iotaCase3I  ConLeche/Cached/CoreC.lean:837-848 *)
Theorem CL_Cached_iotaCase3I_def:
  CL_Cached_iotaCase3I mode (fe:CL_FEnv) eager lv findQ isK induct us =
    (if isK then
       CL_StateT_pure F
     else
       case CL_ctorFamily findQ induct of
         SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
             (if LENGTH cvT.levelParams = LENGTH us then
                CL_StateT_bind (CL_Cached_formerNeverZeroI mode fe eager lv cvT caps us) (\nz.
                CL_StateT_pure (~nz))
              else
                CL_StateT_pure T)
       | NONE => CL_StateT_pure T)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_iotaCase3I_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.majorToCtorI  ConLeche/Cached/CoreC.lean:850-953 *)
Theorem CL_Cached_majorToCtorI_def:
  CL_Cached_majorToCtorI mode (fe:CL_FEnv) eager lv depth xrecName isK (rules:CL_RecRule list) major =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_ctorViewC fe major)) (\v.
    if CL_Cached_MajorView_isCtor v then
      CL_StateT_pure v
    else
      case rules of
        [(rl:CL_RecRule)] =>
            (case CL_FEnv_findQ fe rl.ctor of
               SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                   (case CL_FEnv_findQ fe TT of
                      SOME (CL_ConstantInfo_indInfo cvT caps) =>
                          (if isK then
                             CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\tmaj0.
                             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                             case CL_Expr_getAppFn tmaj of
                               CL_Expr_const T' ust =>
                                   CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                   if r /\ LENGTH cvj.levelParams = LENGTH ust then
                                     CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                     if cnP <= LENGTH margs then
                                       CL_StateT_bind (CL_StateT_pure rl.ctor) (\ctorI.
                                       CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                       CL_StateT_bind (CL_Cached_mkAppNM h (TAKE cnP margs)) (\fab.
                                       CL_StateT_bind (CL_StateT_pure
                                            ((CL_Expr_wscopedBC depth fab /\
                                              CL_Expr_looseBVarsBounded 0 fab) /\
                                             CL_Expr_leafGuard fab major)) (\r1.
                                       if r1 then
                                         CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth fab) (\tfab.
                                         CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tmaj tfab) (\r2.
                                         if r2 then
                                           CL_StateT_bind (CL_Cached_certAtI mode
                                                (CL_Cached_proofIrrelI mode fe eager lv depth fab major)) (\r3.
                                           if r3 then
                                             CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                           else
                                             CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                         else
                                           CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                       else
                                         CL_StateT_pure (CL_Cached_MajorView_stuck major)))))
                                     else
                                       CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                   else
                                     CL_StateT_pure (CL_Cached_MajorView_stuck major))
                             | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                           else
                             case CL_etaRescueTableQ (CL_FEnv_findTableQ fe TT) rl.ctor cvj cvT caps of
                               SOME (tbl:CL_ProjTable) =>
                                   CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\tmaj0.
                                   CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                                   case CL_Expr_getAppFn tmaj of
                                     CL_Expr_const T' ust =>
                                         CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                         CL_StateT_bind (CL_StateT_pure ust) (\ustL.
                                         CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                         if r /\
                                            LENGTH margs = tbl.numParams /\
                                            LENGTH ust = LENGTH cvT.levelParams then
                                           CL_StateT_bind (CL_Cached_familyNeverZeroI mode fe eager lv cvT caps ustL) (\r1.
                                           if r1 then
                                             CL_StateT_bind (CL_StateT_pure TT) (\TI.
                                             CL_StateT_bind (CL_Cached_projNodesI TI major (COUNT_LIST tbl.numFields)) (\projs.
                                             CL_StateT_bind (CL_StateT_pure tbl.ctor) (\ctorI.
                                             CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                             CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\fab.
                                             CL_StateT_bind (CL_StateT_pure
                                                  ((CL_Expr_wscopedBC depth fab /\
                                                    CL_Expr_looseBVarsBounded 0 fab) /\
                                                   CL_Expr_leafGuard fab major)) (\r2.
                                             if r2 then
                                               CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                             else
                                               CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
                                           else
                                             CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                         else
                                           CL_StateT_pure (CL_Cached_MajorView_stuck major))))
                                   | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                             | NONE =>
                                   (if TT = CL_andName then
                                      CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\tmaj0.
                                      CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                                      case CL_Expr_getAppFn tmaj of
                                        CL_Expr_const T' ust =>
                                            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                            CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                            if r /\
                                               LENGTH margs = cnP /\
                                               LENGTH cvj.levelParams = LENGTH ust /\
                                               CL_FEnv_andRescueSlotsF fe rl.ctor cnP then
                                              CL_StateT_bind (CL_StateT_pure TT) (\TI.
                                              CL_StateT_bind (CL_Cached_projNodesI TI major [0; 1]) (\projs.
                                              CL_StateT_bind (CL_StateT_pure rl.ctor) (\ctorI.
                                              CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                              CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\fab.
                                              CL_StateT_bind (CL_StateT_pure
                                                   ((CL_Expr_wscopedBC depth fab /\
                                                     CL_Expr_looseBVarsBounded 0 fab) /\
                                                    CL_Expr_leafGuard fab major)) (\r1.
                                              if r1 then
                                                CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth fab) (\tfab.
                                                CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tmaj tfab) (\r2.
                                                if r2 then
                                                  CL_StateT_bind (CL_Cached_certAtI mode
                                                       (CL_Cached_proofIrrelI mode fe eager lv depth fab
                                                          major)) (\r3.
                                                  if r3 then
                                                    CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                                  else
                                                    CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                                else
                                                  CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                              else
                                                CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
                                            else
                                              CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                      | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                    else
                                      CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                    | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
             | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
      | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_majorToCtorI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.litMajorToCtorI  ConLeche/Cached/CoreC.lean:955-965 *)
Theorem CL_Cached_litMajorToCtorI_def:
  CL_Cached_litMajorToCtorI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_lit (CL_Literal_strVal s) =>
           (if fe.strLit then
              CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x.
              CL_Cached_whnfI mode fe eager lv depth x)
            else
              CL_StateT_pure e)
     | _ => CL_Cached_litToCtorIfNatI fe e)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_litMajorToCtorI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.projLitToCtorI  ConLeche/Cached/CoreC.lean:967-977 *)
Theorem CL_Cached_projLitToCtorI_def:
  CL_Cached_projLitToCtorI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_lit (CL_Literal_strVal s) =>
           (if fe.strLit then
              CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x.
              CL_Cached_whnfI mode fe eager lv depth x)
            else
              CL_StateT_pure e)
     | _ => CL_StateT_pure e)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_projLitToCtorI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.prepareMajorI  ConLeche/Cached/CoreC.lean:979-1000 *)
Theorem CL_Cached_prepareMajorI_def:
  CL_Cached_prepareMajorI mode (fe:CL_FEnv) eager lv depth recName isK (rules:CL_RecRule list) major =
    (if isK then
       CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major
     else
       let xdo_jp = (\vE.
                if CL_Cached_MajorView_isCtor vE /\ ~CL_Expr_isNatSuccApp (CL_Cached_MajorView_expr vE) then
                  CL_StateT_pure vE
                else
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth (CL_Cached_MajorView_expr vE)) (\major0.
                  CL_StateT_bind (CL_Cached_litMajorToCtorI mode fe eager lv depth major0) (\major1.
                  CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major1))) in
       if CL_Expr_isStrLit major then
         CL_StateT_bind (CL_StateT_pure (CL_Cached_MajorView_stuck major)) (\vE. xdo_jp vE)
       else
         CL_StateT_bind (CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major) (\vE.
         xdo_jp vE))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_prepareMajorI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.iotaRecI  ConLeche/Cached/CoreC.lean:1002-1080 *)
Theorem CL_Cached_iotaRecI_def:
  CL_Cached_iotaRecI mode (fe:CL_FEnv) eager lv depth c us (cv:CL_ConstantVal) mI rP isK
    (rules:CL_RecRule list)
    args =
    (if IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
       CL_StateT_bind (CL_Cached_prepareMajorI mode fe eager lv depth c isK rules (CL_Cached_spineArg args mI)) (\r.
       case r of
         CL_Cached_MajorView_ctor major cj usj cvj cnP _ induct =>
             (case FIND (\(r':CL_RecRule). r'.ctor = cj) rules of
                SOME (rl:CL_RecRule) =>
                    CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr major)) (\margs.
                    if LENGTH margs = cnP + rl.nfields then
                      CL_StateT_bind (CL_Cached_certAtI mode
                           (if CL_iotaNoCert (CL_FEnv_findQ fe) isK induct
                                 (CL_recFireLevelCount rl cvj.levelParams) then
                              CL_StateT_pure T
                            else
                              let xdo_jp = (\cmpLvls.
                                       CL_StateT_bind (CL_Cached_iotaCase3I mode fe eager lv (CL_FEnv_findQ fe) isK induct
                                            cmpLvls) (\r1.
                                       if r1 then
                                         CL_StateT_bind (CL_Cached_isEquivListLM usj cmpLvls) (\oL.
                                         CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") oL) (\r2.
                                         if r2 then
                                           CL_StateT_bind (CL_StateT_pure (TAKE (mI + 1) args)) (\argsL.
                                           CL_StateT_bind (CL_StateT_pure margs) (\margsL.
                                           let xdo_jp = (\cmpArgs.
                                                    CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth
                                                         (TAKE cnP margsL)
                                                         cmpArgs) (\r3.
                                                    if r3 then
                                                      CL_StateT_bind (CL_Cached_constTyAtM fe cj cj usj) (\tyCtor.
                                                      CL_StateT_bind (CL_Cached_iotaCertsFullI mode fe eager lv depth
                                                           tyCtor
                                                           margsL) (\r4.
                                                      if r4 then
                                                        CL_Cached_iotaIndexOkI mode fe eager lv depth mI rP
                                                          cnP
                                                          tyCtor
                                                          margsL
                                                          (DROP rP (TAKE mI argsL))
                                                      else
                                                        CL_StateT_pure F))
                                                    else
                                                      CL_StateT_pure F)) in
                                           case rl.fire of
                                             CL_RecRuleFire_nested _ pins =>
                                                 CL_StateT_bind (CL_Cached_pinArgsI cv.levelParams us (TAKE rP argsL)
                                                      (rP - 1)
                                                      pins) (\cmpArgs.
                                                 xdo_jp cmpArgs)
                                           | CL_RecRuleFire_plain =>
                                                 CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                 xdo_jp cmpArgs)
                                           | CL_RecRuleFire_levels _ =>
                                                 CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                 xdo_jp cmpArgs)))
                                         else
                                           CL_StateT_pure F))
                                       else
                                         CL_StateT_pure T)) in
                              case rl.fire of
                                CL_RecRuleFire_nested lvls _ =>
                                    CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\cmpLvls.
                                    xdo_jp cmpLvls)
                              | CL_RecRuleFire_plain =>
                                    CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us
                                         (MAP CL_Level_param cvj.levelParams)) (\cmpLvls.
                                    xdo_jp cmpLvls)
                              | CL_RecRuleFire_levels lvls =>
                                    CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\cmpLvls.
                                    xdo_jp cmpLvls))) (\r1.
                      if r1 then
                        CL_StateT_bind (CL_Cached_ruleBodyAtM fe c cj c cj us) (\body.
                        CL_StateT_pure
                          (SOME
                             (CL_Expr_instantiateRev body
                                (CL_Cached_iotaVals args (MIN rP (mI + 1)) margs cnP)
                                0)))
                      else
                        CL_StateT_pure NONE)
                    else
                      CL_StateT_pure NONE)
              | NONE => CL_StateT_pure NONE)
       | CL_Cached_MajorView_stuck _ => CL_StateT_pure NONE)
     else
       CL_StateT_pure NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_iotaRecI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.reduceProjCoreI  ConLeche/Cached/CoreC.lean:1082-1105 *)
Theorem CL_Cached_reduceProjCoreI_def:
  CL_Cached_reduceProjCoreI mode (fe:CL_FEnv) eager lv depth sn i c =
    CL_StateT_bind (CL_Cached_projLitToCtorI mode fe eager lv depth c) (\e'.
    CL_StateT_bind (CL_StateT_pure sn) (\snn.
    case CL_FEnv_findProjQ fe snn i of
      SOME (entry:CL_ProjEntry) =>
          (case CL_Expr_getAppFn e' of
             CL_Expr_const k us =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e')) (\args.
                 CL_StateT_bind (CL_StateT_pure (k = entry.ctor)) (\r.
                 if r /\
                    i < entry.numFields /\
                    LENGTH args = entry.numParams + entry.numFields /\
                    LENGTH us = LENGTH entry.levelParams then
                   CL_StateT_bind (CL_StateT_pure (CL_Expr_mkBvar 0)) (\bvar0.
                   let arg = CL_List_getD args (entry.numParams + i) bvar0 in
                   if CL_Cached_projCertAtF fe (CL_CheckMode_verifiedChecks mode) k args then
                     CL_StateT_pure (SOME arg)
                   else
                     CL_StateT_pure NONE)
                 else
                   CL_StateT_pure NONE))
           | _ => CL_StateT_pure NONE)
    | NONE => CL_StateT_pure NONE))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_reduceProjCoreI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfAppI  ConLeche/Cached/CoreC.lean:1133-1167 *)
Theorem CL_Cached_whnfAppI_def:
  CL_Cached_whnfAppI mode (fe:CL_FEnv) eager lv depth v args i =
    (if i < LENGTH args then
       case v of
         CL_Expr_lam _ body => CL_Cached_betaPeelI mode fe eager lv depth body i args (i + 1)
       | _ =>
             CL_StateT_bind (CL_StateT_pure (CL_Expr_app v (EL i args))) (\fa.
             case CL_Expr_getAppFn fa of
               CL_Expr_const c us =>
                   (case CL_FEnv_findQ fe c of
                      SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                          (if CL_Cached_iotaNumArgs fa 0 = mI + 1 /\ LENGTH us = LENGTH cv.levelParams then
                             CL_StateT_bind (CL_Cached_iotaRecI mode fe eager lv depth c us cv mI rP isK rules
                                  (CL_Cached_getAppArgsArr fa)) (\r.
                             case r of
                               SOME e'' =>
                                   CL_StateT_pure
                                     (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (i + 1) (LENGTH args)))
                             | NONE => CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
                           else
                             CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
                    | _ => CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
             | _ => CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
     else
       CL_StateT_pure (CL_WhnfStep_done v))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfAppI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfStuckI  ConLeche/Cached/CoreC.lean:1169-1190 *)
Theorem CL_Cached_whnfStuckI_def:
  CL_Cached_whnfStuckI mode (fe:CL_FEnv) eager lv depth h e =
    (case h of
       CL_Expr_const c us =>
           (case CL_FEnv_findQ fe c of
              SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                  (if LENGTH us = LENGTH cv.levelParams /\ mI + 1 <= CL_Cached_iotaNumArgs e 0 then
                     CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
                     CL_StateT_bind (CL_Cached_iotaRecI mode fe eager lv depth c us cv mI rP isK rules args) (\r.
                     case r of
                       SOME e'' =>
                           CL_StateT_pure
                             (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (mI + 1) (LENGTH args)))
                     | NONE => CL_StateT_pure (CL_WhnfStep_done e)))
                   else
                     CL_StateT_pure (CL_WhnfStep_done e))
            | _ => CL_StateT_pure (CL_WhnfStep_done e))
     | _ => CL_StateT_pure (CL_WhnfStep_done e))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfStuckI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfCoreStepI  ConLeche/Cached/CoreC.lean:1192-1233 *)
Theorem CL_Cached_whnfCoreStepI_def:
  CL_Cached_whnfCoreStepI mode (fe:CL_FEnv) eager lv cheap depth h e =
    (case e of
       CL_Expr_sort _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_fvar _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_forallE _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_lam _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_const _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_lit _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_app _ _ =>
           (if CL_Cached_isStuckHeadC h then
              CL_Cached_whnfStuckI mode fe eager lv depth h e
            else
              CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
              CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv cheap depth h) (\v.
              CL_Cached_whnfAppI mode fe eager lv depth v args 0)))
     | CL_Expr_proj sn i pe =>
           (let xdo_jp = (\c.
                     CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i c) (\r.
                     case r of
                       SOME m' => CL_StateT_pure (CL_WhnfStep_cont m')
                     | NONE => CL_StateT_pure (CL_WhnfStep_done e))) in
            if cheap then
              CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth pe) (\c. xdo_jp c)
            else
              CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth pe) (\c. xdo_jp c))
     | CL_Expr_letE _ v b =>
           CL_StateT_bind (CL_Cached_inst1M b v 0) (\e'. CL_StateT_pure (CL_WhnfStep_cont e'))
     | CL_Expr_bvar _ =>
           CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment")))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfCoreStepI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfCoreLoopI  ConLeche/Cached/CoreC.lean:1235-1281 *)
Theorem CL_Cached_whnfCoreLoopI_def:
  CL_Cached_whnfCoreLoopI mode (fe:CL_FEnv) eager lv cheap depth x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore loop"))
     | (SUC n, pend, pendC, e) =>
           (if CL_Cached_whnfCoreEasy e then
              CL_StateT_bind (CL_Cached_storeChainI cheap pend pendC e) (\xr. CL_StateT_pure e)
            else
              let h = CL_Expr_getAppFn e in
              let key = CL_Cached_whnfCoreKeyC h e in
              CL_StateT_bind (if key then CL_Cached_whnfCoreLookupI cheap e else CL_StateT_pure NONE) (\r.
              case r of
                SOME r1 => CL_StateT_bind (CL_Cached_storeChainI cheap pend [] r1) (\xr. CL_StateT_pure r1)
              | NONE =>
                    (let safe = CL_Cached_whnfCoreCheapSafeC h e in
                     CL_StateT_bind (CL_Cached_whnfCoreStepI mode fe eager lv cheap depth h e) (\r1.
                     case r1 of
                       CL_WhnfStep_done v =>
                           (let st = (~cheap /\ CL_Cached_whnfCoreStoresDone key e v) in
                            CL_StateT_bind (CL_Cached_storeChainI cheap (CL_Cached_pushKey st e pend)
                                 (CL_Cached_pushCheapKey safe st e pendC)
                                 v) (\xr.
                            CL_StateT_pure v))
                     | CL_WhnfStep_cont e' =>
                           (let st = (~cheap /\ key) in
                            CL_Cached_whnfCoreLoopI mode fe eager lv cheap depth n
                              (CL_Cached_pushKey st e pend)
                              (CL_Cached_pushCheapKey safe st e pendC)
                              e'))))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfCoreLoopI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfCoreBodyI  ConLeche/Cached/CoreC.lean:1283-1287 *)
Theorem CL_Cached_whnfCoreBodyI_def:
  CL_Cached_whnfCoreBodyI mode (fe:CL_FEnv) eager lv cheap depth e =
    CL_Cached_whnfCoreLoopI mode fe eager lv cheap depth CL_whnfCoreLoopFuel [] [] e
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfCoreBodyI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqArgI  ConLeche/Cached/CoreC.lean:1289-1293 *)
Theorem CL_Cached_defeqArgI_def:
  CL_Cached_defeqArgI mode (fe:CL_FEnv) eager lv depth a ta ty =
    (if CL_Expr_isEagerReduce a then
       CL_Cached_defeqEI mode fe eager lv depth ta ty
     else
       CL_Cached_defeqI mode fe eager lv depth ta ty)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqArgI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferSpineI  ConLeche/Cached/CoreC.lean:1295-1325 *)
Theorem CL_Cached_inferSpineI_def:
  CL_Cached_inferSpineI mode (fe:CL_FEnv) eager lv io depth x x1 x2 =
    (case (x, x1, x2) of
       (ty, acc, []) => CL_Cached_instListRevM ty acc 0
     | (ty, acc, a :: rest) =>
           (case ty of
              CL_Expr_forallE dom body =>
                  CL_StateT_bind (CL_Cached_instListRevM dom acc 0) (\dom'.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth a) (\ta.
                  CL_StateT_bind (CL_Cached_defeqArgI mode fe eager lv depth a ta dom') (\r.
                  let xdo_jp = (\xr. CL_Cached_inferSpineI mode fe eager lv io depth body (SNOC a acc) rest) in
                  if r then
                    xdo_jp ()
                  else
                    CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                    xdo_jp xr))))
            | _ =>
                  CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ty') (\w.
                  case w of
                    CL_Expr_forallE dom body =>
                        CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth a) (\ta.
                        CL_StateT_bind (CL_Cached_defeqArgI mode fe eager lv depth a ta dom) (\r.
                        let xdo_jp = (\xr. CL_Cached_inferSpineI mode fe eager lv io depth body [a] rest) in
                        if r then
                          xdo_jp ()
                        else
                          CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                          xdo_jp xr)))
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected"))))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferSpineI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferSpineIOI  ConLeche/Cached/CoreC.lean:1327-1347 *)
Theorem CL_Cached_inferSpineIOI_def:
  CL_Cached_inferSpineIOI mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    (case (x, x1, x2) of
       (ty, acc, []) => CL_Cached_instListRevM ty acc 0
     | (ty, acc, a :: rest) =>
           (case ty of
              CL_Expr_forallE _ body =>
                  CL_Cached_inferSpineIOI mode fe eager lv depth body (SNOC a acc) rest
            | _ =>
                  CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ty') (\w.
                  case w of
                    CL_Expr_forallE _ body => CL_Cached_inferSpineIOI mode fe eager lv depth body [a] rest
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected"))))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferSpineIOI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfLoopI  ConLeche/Cached/CoreC.lean:1349-1368 *)
Theorem CL_Cached_whnfLoopI_def:
  CL_Cached_whnfLoopI mode (fe:CL_FEnv) eager lv depth x x1 =
    (case (x, x1) of
       (0, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop"))
     | (SUC n, e) =>
           CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth e) (\e1.
           CL_StateT_bind (CL_Cached_reduceNatI mode fe eager lv depth e1) (\r.
           case r of
             SOME e2 =>
                 (if CL_Expr_isLit e2 then
                    CL_StateT_pure e2
                  else
                    CL_Cached_whnfLoopI mode fe eager lv depth n e2)
           | NONE =>
                 CL_StateT_bind (CL_Cached_unfoldDefinitionI fe e1) (\r1.
                 case r1 of
                   SOME e2 => CL_Cached_whnfLoopI mode fe eager lv depth n e2
                 | NONE => CL_StateT_pure e1))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfLoopI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfBodyI  ConLeche/Cached/CoreC.lean:1370-1373 *)
Theorem CL_Cached_whnfBodyI_def:
  CL_Cached_whnfBodyI mode (fe:CL_FEnv) eager lv depth e =
    CL_Cached_whnfLoopI mode fe eager lv depth CL_whnfLoopFuel e
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfBodyI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.ensureSortI  ConLeche/Cached/CoreC.lean:1375-1381 *)
Theorem CL_Cached_ensureSortI_def:
  CL_Cached_ensureSortI mode (fe:CL_FEnv) eager lv depth e =
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth e) (\w.
    case w of
      CL_Expr_sort u => CL_StateT_pure u
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_ensureSortI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.checkGuardRowsI  ConLeche/Cached/CoreC.lean:1383-1396 *)
Theorem CL_Cached_checkGuardRowsI_def:
  CL_Cached_checkGuardRowsI mode (fe:CL_FEnv) eager lv guardSort x =
    (case x of
       [] => CL_StateT_pure ()
     | (d, dom) :: rest =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T d dom) (\t.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv d t) (\w.
           case w of
             CL_Expr_sort u =>
                 (let xdo_jp = (\xr. CL_Cached_checkGuardRowsI mode fe eager lv guardSort rest) in
                  if CL_Level_zeroWhereZero guardSort u then
                    xdo_jp ()
                  else
                    CL_StateT_bind (CL_StateT_throw
                         (CL_CheckError_invalid
                            (CL_Str "projection from a propositional structure must be a proposition"))) (\xr.
                    xdo_jp xr))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_checkGuardRowsI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.projGuardSortI  ConLeche/Cached/CoreC.lean:1398-1409 *)
Theorem CL_Cached_projGuardSortI_def:
  CL_Cached_projGuardSortI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
    (case CL_formerResSort cvT.type of
       SOME s => CL_StateT_pure (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
     | NONE =>
           CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
           CL_StateT_bind (CL_Cached_formerSortLoopI mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
           case oo of
             SOME s => CL_StateT_pure (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
           | NONE =>
                 CL_StateT_throw
                   (CL_CheckError_invalid (CL_Str "projection from a structure whose type reaches no sort")))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_projGuardSortI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.checkProjRowsI  ConLeche/Cached/CoreC.lean:1411-1423 *)
Theorem CL_Cached_checkProjRowsI_def:
  CL_Cached_checkProjRowsI mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry) us guardSort =
    (case CL_FEnv_findQ fe entry.ctor of
       SOME _ =>
           CL_StateT_bind (CL_Cached_constTyAtM fe entry.ctor entry.ctor us) (\cty.
           case CL_projGuardRowsC entry.numParams entry.idx cty of
             SOME rows => CL_Cached_checkGuardRowsI mode fe eager lv guardSort rows
           | NONE =>
                 CL_StateT_throw
                   (CL_CheckError_invalid
                      (CL_Str "projection from a propositional structure must be a proposition")))
     | NONE =>
           CL_StateT_throw
             (CL_CheckError_invalid
                (CL_Str "projection from a propositional structure must be a proposition")))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_checkProjRowsI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.checkProjGuardI  ConLeche/Cached/CoreC.lean:1425-1455 *)
Theorem CL_Cached_checkProjGuardI_def:
  CL_Cached_checkProjGuardI mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry) us =
    (case CL_FEnv_findQ fe entry.structName of
       SOME (CL_ConstantInfo_indInfo cvT caps) =>
           CL_StateT_bind (CL_Cached_projGuardSortI mode fe eager lv cvT caps us) (\bQ.
           case bQ of
             NONE => CL_StateT_pure ()
           | SOME guardSort => CL_Cached_checkProjRowsI mode fe eager lv entry us guardSort)
     | _ =>
           CL_StateT_throw
             (CL_CheckError_invalid
                (CL_Str "projection from a propositional structure must be a proposition")))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_checkProjGuardI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferLamsLeafI  ConLeche/Cached/CoreC.lean:1457-1471 *)
Theorem CL_Cached_inferLamsLeafI_def:
  CL_Cached_inferLamsLeafI mode (fe:CL_FEnv) eager lv io d t k fvs stk =
    CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) ob) (\bt.
    CL_StateT_bind (CL_Cached_abstractRangeM bt d k) (\cur. CL_Cached_inferLamsOutI d stk (k - 1) cur)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferLamsLeafI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferLamsI  ConLeche/Cached/CoreC.lean:1473-1494 *)
Theorem CL_Cached_inferLamsI_def:
  CL_Cached_inferLamsI mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
    (case (x, x1, x2, x3, x4) of
       (SUC fuel, t, k, fvs, stk) =>
           (case t of
              CL_Expr_lam ty body =>
                  CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) tyo) (\tty.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv (d + k) tty) (\wtty.
                  case wtty of
                    CL_Expr_sort _ =>
                        CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                        CL_Cached_inferLamsI mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs)
                          (tyo :: stk))
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
            | _ => CL_Cached_inferLamsLeafI mode fe eager lv io d t k fvs stk)
     | (0, t, k, fvs, stk) => CL_Cached_inferLamsLeafI mode fe eager lv io d t k fvs stk)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferLamsI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferPisLeafI  ConLeche/Cached/CoreC.lean:1496-1508 *)
Theorem CL_Cached_inferPisLeafI_def:
  CL_Cached_inferPisLeafI mode (fe:CL_FEnv) eager lv io d t k fvs stk =
    CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) ob) (\bt.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv (d + k) bt) (\wbt.
    case wbt of
      CL_Expr_sort v =>
          CL_StateT_bind (CL_Cached_inferPisOutI stk v) (\iv. CL_StateT_pure (CL_Expr_sort iv))
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferPisLeafI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferPisI  ConLeche/Cached/CoreC.lean:1510-1532 *)
Theorem CL_Cached_inferPisI_def:
  CL_Cached_inferPisI mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
    (case (x, x1, x2, x3, x4) of
       (SUC fuel, t, k, fvs, stk) =>
           (case t of
              CL_Expr_forallE ty body =>
                  CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) tyo) (\tty.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv (d + k) tty) (\wtty.
                  case wtty of
                    CL_Expr_sort u =>
                        CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                        CL_Cached_inferPisI mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs) (u :: stk))
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
            | _ => CL_Cached_inferPisLeafI mode fe eager lv io d t k fvs stk)
     | (0, t, k, fvs, stk) => CL_Cached_inferPisLeafI mode fe eager lv io d t k fvs stk)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferPisI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferBodyI  ConLeche/Cached/CoreC.lean:1534-1640 *)
Theorem CL_Cached_inferBodyI_def:
  CL_Cached_inferBodyI mode (fe:CL_FEnv) eager lv io depth e =
    (case e of
       CL_Expr_sort u =>
           CL_StateT_bind (CL_StateT_pure (CL_Level_succ u)) (\su. CL_StateT_pure (CL_Expr_sort su))
     | CL_Expr_fvar idx ty =>
           (if idx < depth then
              CL_StateT_pure ty
            else
              CL_StateT_throw (CL_CheckError_invalid (CL_Str "free variable out of scope")))
     | CL_Expr_const n us =>
           CL_StateT_bind (CL_StateT_pure n) (\nm.
           case CL_FEnv_findQ fe nm of
             NONE => CL_StateT_throw (CL_unknownConstError nm)
           | SOME ci =>
                 (let cv = CL_ConstantInfo_toConstantVal ci in
                  let xdo_jp = (\xr. CL_Cached_constTyAtM fe n nm us) in
                  if LENGTH us = LENGTH cv.levelParams then
                    xdo_jp ()
                  else
                    CL_StateT_bind (CL_StateT_throw
                         (CL_CheckError_invalid
                            (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render nm))) (\xr.
                    xdo_jp xr)))
     | CL_Expr_lit (CL_Literal_natVal n) =>
           (if fe.natLit then
              CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
              let xdo_jp = (\xr.
                       CL_StateT_bind (CL_StateT_pure CL_natName) (\ni.
                       CL_StateT_pure (CL_Expr_const ni []))) in
              if CL_Cached_natSizeBytes n > maxNatSize then
                CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr. xdo_jp xr)
              else
                xdo_jp ())
            else
              CL_StateT_throw
                (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations")))
     | CL_Expr_lit (CL_Literal_strVal _) =>
           (if fe.strLit then
              CL_StateT_bind (CL_StateT_pure CL_stringName) (\si. CL_StateT_pure (CL_Expr_const si []))
            else
              CL_StateT_throw
                (CL_CheckError_notImplemented
                   (CL_Str "string literals before the String support declarations")))
     | CL_Expr_forallE ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth ty) (\tty.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tty) (\wtty.
           case wtty of
             CL_Expr_sort u =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                 CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                 CL_Cached_inferPisI mode fe eager lv io depth fuel body 1 [fv] [u]))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
     | CL_Expr_lam ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth ty) (\tty.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tty) (\wtty.
           case wtty of
             CL_Expr_sort _ =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                 CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                 CL_Cached_inferLamsI mode fe eager lv io depth fuel body 1 [fv] [ty]))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
     | CL_Expr_app _ _ =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth h) (\tf.
           CL_Cached_inferSpineI mode fe eager lv io depth tf [] args)))
     | CL_Expr_proj sn i pe =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth pe) (\tpe.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tpe) (\te.
           case CL_Expr_getAppFn te of
             CL_Expr_const TT us =>
                 CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                 case CL_FEnv_findProjQ fe Tn i of
                   SOME (entry:CL_ProjEntry) =>
                       CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC te)) (\targs.
                       let xdo_jp = (\xr.
                                let xdo_jp = (\xr1.
                                         if LENGTH us = LENGTH entry.levelParams then
                                           CL_StateT_bind (CL_Cached_checkProjGuardI mode fe eager lv entry us) (\xr2.
                                           CL_StateT_pure (CL_ProjEntry_typeAtI entry us targs pe))
                                         else
                                           CL_StateT_throw
                                             (CL_CheckError_notImplemented
                                                (CL_Str "projection without a native entry"))) in
                                if LENGTH targs = entry.numParams then
                                  xdo_jp ()
                                else
                                  CL_StateT_bind (CL_StateT_throw
                                       (CL_CheckError_invalid (CL_Str "projection parameter mismatch"))) (\xr1.
                                  xdo_jp xr1)) in
                       if TT = sn then
                         xdo_jp ()
                       else
                         CL_StateT_bind (CL_StateT_throw
                              (CL_CheckError_invalid
                                 (CL_Str "invalid projection: the node names another structure"))) (\xr.
                         xdo_jp xr))
                 | NONE =>
                       CL_StateT_throw
                         (CL_projMissError (CL_FEnv_findQ fe) (IS_SOME (CL_FEnv_findTableQ fe Tn)) Tn sn i
                            (LENGTH (CL_Expr_getAppArgsC te))))
           | _ =>
                 CL_StateT_throw
                   (CL_CheckError_invalid
                      (CL_Str "invalid projection: not a structure-like type, or no such field"))))
     | CL_Expr_letE ty v b =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth ty) (\tty.
           CL_StateT_bind (CL_Cached_ensureSortI mode fe eager lv depth tty) (\xx.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth v) (\tv.
           CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tv ty) (\r.
           let xdo_jp = (\xr.
                    CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob.
                    CL_Cached_inferI mode fe eager lv io depth ob)) in
           if r then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "let value type mismatch"))) (\xr.
             xdo_jp xr)))))
     | CL_Expr_bvar _ =>
           CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment")))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferBodyI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.inferBodyIOI  ConLeche/Cached/CoreC.lean:1642-1692 *)
Theorem CL_Cached_inferBodyIOI_def:
  CL_Cached_inferBodyIOI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_app _ _ =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth h) (\tf.
           CL_Cached_inferSpineIOI mode fe eager lv depth tf [] args)))
     | CL_Expr_forallE ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth ty) (\tty.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tty) (\wtty.
           case wtty of
             CL_Expr_sort u =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                 CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
                 CL_StateT_bind (CL_Cached_inferI mode fe eager lv T (depth + 1) ob) (\bt.
                 CL_StateT_bind (CL_Cached_ensureSortI mode fe eager lv (depth + 1) bt) (\v.
                 CL_StateT_bind (CL_StateT_pure (CL_Level_imax u v)) (\iu. CL_StateT_pure (CL_Expr_sort iu))))))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
     | CL_Expr_lam ty body =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
           CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T (depth + 1) ob) (\bt.
           CL_StateT_bind (CL_Cached_abstract1M bt depth) (\bAbs. CL_StateT_pure (CL_Expr_forallE ty bAbs)))))
     | CL_Expr_letE _ v b =>
           CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob. CL_Cached_inferI mode fe eager lv T depth ob)
     | _ => CL_Cached_inferBodyI mode fe eager lv T depth e)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_inferBodyIOI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqBindersInnerI  ConLeche/Cached/CoreC.lean:1694-1703 *)
Theorem CL_Cached_defeqBindersInnerI_def:
  CL_Cached_defeqBindersInnerI mode (fe:CL_FEnv) eager lv lam depth b1 b2 =
    CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) b1 b2) (\r.
    if r then
      let xdo_jp = (\xr. CL_StateT_pure T) in
      if lam /\ CL_CheckMode_verifiedChecks mode then
        CL_StateT_bind (CL_Cached_inferI mode fe eager lv F (depth + 1) b1) (\t1.
        CL_StateT_bind (CL_Cached_inferI mode fe eager lv F (depth + 1) b2) (\t2.
        CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) t1 t2) (\r1.
        if r1 then xdo_jp () else CL_StateT_pure F)))
      else
        xdo_jp ()
    else
      CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqBindersInnerI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqDomainI  ConLeche/Cached/CoreC.lean:1705-1711 *)
Theorem CL_Cached_defeqDomainI_def:
  CL_Cached_defeqDomainI mode (fe:CL_FEnv) eager lv depth fvs ty1 ty2 dom2 =
    (if ty1 = ty2 then
       CL_StateT_pure T
     else
       CL_StateT_bind (CL_Cached_instListRevM ty1 fvs 0) (\dom1.
       CL_Cached_defeqI mode fe eager lv depth dom1 dom2))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqDomainI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqBindersI  ConLeche/Cached/CoreC.lean:1713-1729 *)
Theorem CL_Cached_defeqBindersI_def:
  CL_Cached_defeqBindersI mode (fe:CL_FEnv) eager lv lam x x1 x2 x3 x4 x5 x6 =
    (let (fuel, depth, fvs, ty1, body1, ty2, body2) = (x, x1, x2, x3, x4, x5, x6) in
     CL_StateT_bind (CL_Cached_instListRevM ty2 fvs 0) (\dom2.
     CL_StateT_bind (CL_Cached_defeqDomainI mode fe eager lv depth fvs ty1 ty2 dom2) (\r.
     if r then
       CL_StateT_bind (CL_StateT_pure (SNOC (CL_Expr_fvar depth dom2) fvs)) (\fvs'.
       case (fuel, CL_Expr_binderPairQ lam body1 body2) of
         (SUC fuel1, SOME (ty1', (body1', (ty2', body2')))) =>
             CL_Cached_defeqBindersI mode fe eager lv lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
       | (_, _) =>
             CL_StateT_bind (CL_Cached_instListRevM body1 fvs' 0) (\b1.
             CL_StateT_bind (CL_Cached_instListRevM body2 fvs' 0) (\b2.
             CL_Cached_defeqBindersInnerI mode fe eager lv lam depth b1 b2)))
     else
       CL_StateT_pure F)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqBindersI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.quickDefEqI  ConLeche/Cached/CoreC.lean:1731-1747 *)
Theorem CL_Cached_quickDefEqI_def:
  CL_Cached_quickDefEqI mode (fe:CL_FEnv) eager lv depth a b =
    (if a = b then
       CL_StateT_pure (SOME T)
     else
       case (a, b) of
         (CL_Expr_sort u, CL_Expr_sort v) =>
             CL_StateT_bind (CL_Cached_isEquivLM u v) (\r.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\ok. CL_StateT_pure (SOME ok)))
       | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_StateT_pure (SOME (l1 = l2))
       | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
             CL_StateT_bind (CL_Cached_defeqBindersI mode fe eager lv F CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
             CL_StateT_pure (SOME ok))
       | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
             CL_StateT_bind (CL_Cached_defeqBindersI mode fe eager lv T CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
             CL_StateT_pure (SOME ok))
       | (_, _) => CL_StateT_pure NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_quickDefEqI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqOffsetI  ConLeche/Cached/CoreC.lean:1749-1759 *)
Theorem CL_Cached_defeqOffsetI_def:
  CL_Cached_defeqOffsetI mode (fe:CL_FEnv) eager lv depth a b =
    (if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
       CL_StateT_pure (SOME T)
     else if CL_Expr_isLit a /\ CL_Expr_isLit b then
       CL_StateT_pure NONE
     else
       case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
         (SOME x, SOME y) =>
             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth x y) (\ok. CL_StateT_pure (SOME ok))
       | (_, _) => CL_StateT_pure NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqOffsetI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.tryUnfoldProjAppI  ConLeche/Cached/CoreC.lean:1761-1768 *)
Theorem CL_Cached_tryUnfoldProjAppI_def:
  CL_Cached_tryUnfoldProjAppI mode (fe:CL_FEnv) eager lv depth e =
    (if CL_Expr_headIsProj e then
       CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth e) (\e'.
       if e' = e then CL_StateT_pure NONE else CL_StateT_pure (SOME e'))
     else
       CL_StateT_pure NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_tryUnfoldProjAppI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.deltaQuickI  ConLeche/Cached/CoreC.lean:1770-1776 *)
Theorem CL_Cached_deltaQuickI_def:
  CL_Cached_deltaQuickI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a b) (\r.
    case r of
      SOME T => CL_StateT_pure CL_DeltaStep_eq
    | SOME F => CL_StateT_pure CL_DeltaStep_diff
    | NONE => CL_StateT_pure (CL_DeltaStep_cont a b))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_deltaQuickI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.lazyDeltaStepI  ConLeche/Cached/CoreC.lean:1778-1826 *)
Theorem CL_Cached_lazyDeltaStepI_def:
  CL_Cached_lazyDeltaStepI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe a)) (\r.
    CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe b)) (\r1.
    case (r, r1) of
      (F, F) => CL_StateT_pure CL_DeltaStep_unknown
    | (T, F) =>
          CL_StateT_bind (CL_Cached_tryUnfoldProjAppI mode fe eager lv depth b) (\r2.
          case r2 of
            SOME b2 => CL_Cached_deltaQuickI mode fe eager lv depth a b2
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r3.
                case r3 of
                  SOME a2 =>
                      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a2) (\a3.
                      CL_Cached_deltaQuickI mode fe eager lv depth a3 b)
                | NONE => CL_StateT_pure CL_DeltaStep_unknown))
    | (F, T) =>
          CL_StateT_bind (CL_Cached_tryUnfoldProjAppI mode fe eager lv depth a) (\r2.
          case r2 of
            SOME a2 => CL_Cached_deltaQuickI mode fe eager lv depth a2 b
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r3.
                case r3 of
                  SOME b2 =>
                      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b2) (\b3.
                      CL_Cached_deltaQuickI mode fe eager lv depth a b3)
                | NONE => CL_StateT_pure CL_DeltaStep_unknown))
    | (T, T) =>
          CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe a)) (\(ha:CL_ReducibilityHint).
          CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe b)) (\(hb:CL_ReducibilityHint).
          if CL_ReducibilityHint_lt hb ha then
            CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r2.
            case r2 of
              SOME a2 =>
                  CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a2) (\a3.
                  CL_Cached_deltaQuickI mode fe eager lv depth a3 b)
            | NONE => CL_StateT_pure CL_DeltaStep_unknown)
          else if CL_ReducibilityHint_lt ha hb then
            CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r2.
            case r2 of
              SOME b2 =>
                  CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b2) (\b3.
                  CL_Cached_deltaQuickI mode fe eager lv depth a b3)
            | NONE => CL_StateT_pure CL_DeltaStep_unknown)
          else
            CL_StateT_bind (CL_StateT_pure (CL_Cached_sameConstHeadsC a b)) (\r2.
            CL_StateT_bind (if CL_ReducibilityHint_sameRegular ha hb /\ r2 then
                 CL_Cached_defeqSpineI mode fe eager lv depth a b
               else
                 CL_StateT_pure F) (\r3.
            if r3 then
              CL_StateT_pure CL_DeltaStep_eq
            else
              CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r4.
              CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r5.
              case (r4, r5) of
                (SOME a2, SOME b2) =>
                    CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a2) (\a3.
                    CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b2) (\b3.
                    CL_Cached_deltaQuickI mode fe eager lv depth a3 b3))
              | (_, _) => CL_StateT_pure CL_DeltaStep_unknown))))))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_lazyDeltaStepI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.lazyDeltaReductionI  ConLeche/Cached/CoreC.lean:1828-1853 *)
Theorem CL_Cached_lazyDeltaReductionI_def:
  CL_Cached_lazyDeltaReductionI mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop"))
     | (SUC n, a, b) =>
           CL_StateT_bind (CL_Cached_defeqOffsetI mode fe eager lv depth a b) (\r.
           case r of
             SOME v => CL_StateT_pure (CL_LazyRes_verdict v)
           | NONE =>
                 CL_StateT_bind (CL_StateT_pure (eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b)) (\fold.
                 CL_StateT_bind (if fold then CL_Cached_reduceNatI mode fe eager lv depth a else CL_StateT_pure NONE) (\r1.
                 case r1 of
                   SOME a2 =>
                       CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a2 b) (\v.
                       CL_StateT_pure (CL_LazyRes_verdict v))
                 | NONE =>
                       CL_StateT_bind (if fold then
                            CL_Cached_reduceNatI mode fe eager lv depth b
                          else
                            CL_StateT_pure NONE) (\r2.
                       case r2 of
                         SOME b2 =>
                             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a b2) (\v.
                             CL_StateT_pure (CL_LazyRes_verdict v))
                       | NONE =>
                             CL_StateT_bind (CL_Cached_lazyDeltaStepI mode fe eager lv depth a b) (\r3.
                             case r3 of
                               CL_DeltaStep_cont a' b' =>
                                   CL_Cached_lazyDeltaReductionI mode fe eager lv depth n a' b'
                             | CL_DeltaStep_eq => CL_StateT_pure (CL_LazyRes_verdict T)
                             | CL_DeltaStep_diff => CL_StateT_pure (CL_LazyRes_verdict F)
                             | CL_DeltaStep_unknown => CL_StateT_pure (CL_LazyRes_unknown a b)))))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_lazyDeltaReductionI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.lazyDeltaProjReductionI  ConLeche/Cached/CoreC.lean:1855-1870 *)
Theorem CL_Cached_lazyDeltaProjReductionI_def:
  CL_Cached_lazyDeltaProjReductionI mode (fe:CL_FEnv) eager lv depth sn i x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) =>
           CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop"))
     | (SUC n, a, b) =>
           CL_StateT_bind (CL_Cached_lazyDeltaStepI mode fe eager lv depth a b) (\r.
           case r of
             CL_DeltaStep_cont a' b' =>
                 CL_Cached_lazyDeltaProjReductionI mode fe eager lv depth sn i n a' b'
           | CL_DeltaStep_eq => CL_StateT_pure T
           | CL_DeltaStep_diff =>
                 CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i a) (\r1.
                 case r1 of
                   SOME x3 =>
                       CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i b) (\r2.
                       case r2 of
                         SOME y => CL_Cached_defeqI mode fe eager lv depth x3 y
                       | NONE => CL_Cached_defeqI mode fe eager lv depth a b)
                 | NONE => CL_Cached_defeqI mode fe eager lv depth a b)
           | CL_DeltaStep_unknown =>
                 CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i a) (\r1.
                 case r1 of
                   SOME x3 =>
                       CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i b) (\r2.
                       case r2 of
                         SOME y => CL_Cached_defeqI mode fe eager lv depth x3 y
                       | NONE => CL_Cached_defeqI mode fe eager lv depth a b)
                 | NONE => CL_Cached_defeqI mode fe eager lv depth a b)))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_lazyDeltaProjReductionI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqProjPairI  ConLeche/Cached/CoreC.lean:1872-1881 *)
Theorem CL_Cached_defeqProjPairI_def:
  CL_Cached_defeqProjPairI mode (fe:CL_FEnv) eager lv depth a b =
    (case (a, b) of
       (CL_Expr_proj s1 i1 e1, CL_Expr_proj s2 i2 e2) =>
           (if s1 = s2 /\ i1 = i2 then
              CL_Cached_lazyDeltaProjReductionI mode fe eager lv depth s1 i1 CL_defeqLoopFuel e1 e2
            else
              CL_StateT_pure F)
     | (_, _) => CL_StateT_pure F)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqProjPairI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqStuckI  ConLeche/Cached/CoreC.lean:1883-1931 *)
Theorem CL_Cached_defeqStuckI_def:
  CL_Cached_defeqStuckI mode (fe:CL_FEnv) eager lv depth a b =
    (case (a, b) of
       (CL_Expr_lit l, CL_Expr_app fO _) =>
           (case (l, fO) of
              (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                  CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                  if r /\ usO = [] /\ fe.strLit then
                    CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                    CL_Cached_defeqI mode fe eager lv depth sc b)
                  else
                    CL_Cached_stuckIrrelI mode fe eager lv depth a b)
            | (_, _) => CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_app fO _, CL_Expr_lit l) =>
           (case (l, fO) of
              (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                  CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                  if r /\ usO = [] /\ fe.strLit then
                    CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                    CL_Cached_defeqI mode fe eager lv depth a sc)
                  else
                    CL_Cached_stuckIrrelI mode fe eager lv depth a b)
            | (_, _) => CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_fvar i _, CL_Expr_fvar j _) =>
           (if i = j then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_const n us, CL_Expr_const n' us') =>
           (if n = n' then
              CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
              CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
              if r1 then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b))
            else
              CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_app _ _, CL_Expr_app _ _) =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\as1.
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\as2.
           if LENGTH as1 = LENGTH as2 then
             CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn a)) (\h1.
             CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn b)) (\h2.
             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth h1 h2) (\r.
             if r then
               CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth as1 as2) (\r1.
               if r1 then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
             else
               CL_Cached_stuckIrrelI mode fe eager lv depth a b)))
           else
             CL_Cached_stuckIrrelI mode fe eager lv depth a b))
     | (CL_Expr_lam ty1 body1, _) =>
           CL_StateT_bind (CL_Cached_etaCertI mode fe eager lv depth ty1 body1 b) (\r.
           if r then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (_, CL_Expr_lam ty2 body2) =>
           CL_StateT_bind (CL_Cached_etaCertI mode fe eager lv depth ty2 body2 a) (\r.
           if r then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (_, _) => CL_Cached_stuckIrrelI mode fe eager lv depth a b)
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqStuckI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqLazyI  ConLeche/Cached/CoreC.lean:1933-1955 *)
Theorem CL_Cached_defeqLazyI_def:
  CL_Cached_defeqLazyI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a b) (\r.
    case r of
      SOME v => CL_StateT_pure v
    | NONE =>
          CL_StateT_bind (CL_Cached_propIrrelI mode fe eager lv depth a b) (\r1.
          if r1 then
            CL_StateT_pure T
          else
            CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a) (\a'.
            CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b) (\b'.
            CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a' b') (\r2.
            case r2 of
              SOME v => CL_StateT_pure v
            | NONE =>
                  CL_StateT_bind (CL_Cached_lazyDeltaReductionI mode fe eager lv depth CL_defeqLoopFuel a' b') (\r3.
                  case r3 of
                    CL_LazyRes_verdict v => CL_StateT_pure v
                  | CL_LazyRes_unknown a1 b1 =>
                        CL_StateT_bind (CL_Cached_defeqProjPairI mode fe eager lv depth a1 b1) (\r4.
                        if r4 then
                          CL_StateT_pure T
                        else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
                          CL_Cached_defeqStuckI mode fe eager lv depth a1 b1
                        else
                          CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth a1) (\a2.
                          CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth b1) (\b2.
                          if a2 = a1 /\ b2 = b1 then
                            CL_Cached_defeqStuckI mode fe eager lv depth a1 b1
                          else
                            CL_Cached_defeqI mode fe eager lv depth a2 b2)))))))))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqLazyI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.defeqBodyI  ConLeche/Cached/CoreC.lean:1957-1977 *)
Theorem CL_Cached_defeqBodyI_def:
  CL_Cached_defeqBodyI mode (fe:CL_FEnv) eager lv depth a b =
    (if a = b then
       CL_StateT_pure T
     else
       case CL_Cached_ctorTargetForC fe eager a b of
         SOME c =>
             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth a) (\w.
             case CL_Cached_ctorHeadAgainstC fe c w of
               SOME T => CL_Cached_defeqLazyI mode fe eager lv depth w b
             | SOME F => CL_StateT_pure F
             | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b)
       | NONE =>
             (case CL_Cached_ctorTargetForC fe eager b a of
                SOME c =>
                    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b) (\w.
                    case CL_Cached_ctorHeadAgainstC fe c w of
                      SOME T => CL_Cached_defeqLazyI mode fe eager lv depth a w
                    | SOME F => CL_StateT_pure F
                    | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b)
              | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b))
Proof
  rpt conj_tac >> rpt gen_tac >> REWRITE_TAC CL_Cached_block_finals >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_defeqBodyI_open_def])) >> REWRITE_TAC []
QED

(* Lean: ConLeche.Cached.whnfCoreI  ConLeche/Cached/CoreC.lean:1979-1984 *)
Theorem CL_Cached_whnfCoreI_def:
  CL_Cached_whnfCoreI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))
     | (SUC lv, c, d, e) => CL_Cached_whnfCoreBodyI mode fe eager lv c d e)
Proof
  Cases_on ‘x’ >> REWRITE_TAC (CL_Cached_knot_def :: CL_Cached_block_finals) >> simp []
QED

(* Lean: ConLeche.Cached.whnfI  ConLeche/Cached/CoreC.lean:1986-1995 *)
Theorem CL_Cached_whnfI_def:
  CL_Cached_whnfI mode (fe:CL_FEnv) eager x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))
     | (SUC lv, d, e) =>
           (if CL_Cached_whnfEasy e then
              CL_StateT_pure e
            else
              CL_Cached_memoEI (\(x3:CL_Cached_CState). x3.whnfC)
                (\(st:CL_Cached_CState) mp.
                   (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := mp ; inferC := st.inferC ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                (\d1 e1. CL_Cached_whnfBodyI mode fe eager lv d1 e1)
                d
                e))
Proof
  Cases_on ‘x’ >> REWRITE_TAC (CL_Cached_knot_def :: CL_Cached_block_finals) >> simp []
QED

(* Lean: ConLeche.Cached.inferI  ConLeche/Cached/CoreC.lean:1997-2010 *)
Theorem CL_Cached_inferI_def:
  CL_Cached_inferI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))
     | (SUC lv, io, d, e) =>
           (if io then
              CL_Cached_memoEI (\(x4:CL_Cached_CState). x4.inferIOC)
                (\(st:CL_Cached_CState) mp.
                   (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := st.inferC ; inferIOC := mp ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                (\d1 e1. CL_Cached_inferBodyIOI mode fe eager lv d1 e1)
                d
                e
            else
              CL_Cached_memoEI (\(x4:CL_Cached_CState). x4.inferC)
                (\(st:CL_Cached_CState) mp.
                   (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := mp ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                (\d1 e1. CL_Cached_inferBodyI mode fe eager lv F d1 e1)
                d
                e))
Proof
  Cases_on ‘x’ >> REWRITE_TAC (CL_Cached_knot_def :: CL_Cached_block_finals) >> simp []
QED

(* Lean: ConLeche.Cached.defeqI  ConLeche/Cached/CoreC.lean:2012-2016 *)
Theorem CL_Cached_defeqI_def:
  CL_Cached_defeqI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
     | (SUC lv, d, a, b) =>
           CL_Cached_memoBI (\d1 a1 b1. CL_Cached_defeqBodyI mode fe eager lv d1 a1 b1) d a b)
Proof
  Cases_on ‘x’ >> REWRITE_TAC (CL_Cached_knot_def :: CL_Cached_block_finals) >> simp []
QED

(* Lean: ConLeche.Cached.defeqEI  ConLeche/Cached/CoreC.lean:2018-2026 *)
Theorem CL_Cached_defeqEI_def:
  CL_Cached_defeqEI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
     | (SUC lv, d, a, b) =>
           CL_Cached_withEagerMemos eager
             (CL_Cached_memoBI (\d1 a1 b1. CL_Cached_defeqBodyI mode fe T lv d1 a1 b1) d a b))
Proof
  Cases_on ‘x’ >> REWRITE_TAC (CL_Cached_knot_def :: CL_Cached_block_finals) >> simp []
QED
