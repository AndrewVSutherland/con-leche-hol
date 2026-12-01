Theory CL3_Kernel_Core_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Core CLT3_Kernel_CoreDefs
  CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Kernel_PropWhen CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS CL_T3Triple
  CL3_Kernel_CoreDefs_1 CL3_Kernel_Core_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.CoreFns *)
Datatype:
  CL_CoreFns_PairM = <|
    whnfCore : bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except ;
    whnf : num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except ;
    infer : num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except ;
    defeq : num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except ;
    defeqE : num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except ;
    inferIO : num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except
  |>
End

(* Aux: added instances of ConLeche.CoreFns.ioView *)
Definition CL_CoreFns_ioView_PairM_def:
  (CL_CoreFns_ioView_PairM : CL_CoreFns_PairM -> CL_CoreFns_PairM) (r:CL_CoreFns_PairM) =
    <| whnfCore := r.whnfCore ;
       whnf := r.whnf ;
       infer := r.inferIO ;
       defeq := r.defeq ;
       defeqE := r.defeqE ;
       inferIO := r.inferIO |>
End

(* Aux: added instances of ConLeche.reduceNat *)
Definition CL_reduceNat_PairM_def:
  (CL_reduceNat_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app (CL_Expr_const c []) a) =
    (if c = CL_natSuccName /\ CL_natLitStored env then
       CL_PairM_bind (r.whnf depth a)
         (\(r1:CL_Expr).
            case CL_rawNatLitQ r1 of
              SOME (n:num) => CL_PairM_pure (SOME (CL_Expr_lit (CL_Literal_natVal (n + 1))))
            | NONE => CL_PairM_pure NONE)
     else
       CL_PairM_pure NONE) /\
  (CL_reduceNat_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b) =
    (if c = CL_natAddName \/
        c = CL_natSubName \/
        c = CL_natMulName \/
        c = CL_natPowName \/
        c = CL_natBeqName \/
        c = CL_natBleName \/
        c = CL_natDivName \/
        c = CL_natModName \/
        c = CL_natGcdName \/
        c = CL_natLandName \/
        c = CL_natLorName \/
        c = CL_natXorName \/
        c = CL_natShiftLeftName \/
        c = CL_natShiftRightName then
       CL_PairM_bind (r.whnf depth a)
         (\(r1:CL_Expr).
            case CL_rawNatLitQ r1 of
              SOME (n1:num) =>
                  CL_PairM_bind (r.whnf depth b)
                    (\(r2:CL_Expr).
                       case CL_rawNatLitQ r2 of
                         SOME (n2:num) => CL_PairM_pure (CL_natOpResult c n1 n2)
                       | NONE => CL_PairM_pure NONE)
            | NONE => CL_PairM_pure NONE)
     else
       CL_PairM_pure NONE) /\
  (CL_reduceNat_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    _ =
    CL_PairM_pure NONE
End

(* Aux: added instances of ConLeche.iotaCertsFull *)
Definition CL_iotaCertsFull_PairM_def:
  (CL_iotaCertsFull_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    _
    [] =
    CL_PairM_pure T /\
  (CL_iotaCertsFull_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body)
    ((arg:CL_Expr) :: (rest:CL_Expr list)) =
    CL_PairM_bind (r.infer depth arg)
      (\(ta:CL_Expr).
         CL_PairM_bind (r.defeq depth ta ty)
           (\(r1:bool).
              if r1 then
                CL_iotaCertsFull_PairM r env depth (CL_Expr_instantiate1 body arg 0) rest
              else
                CL_PairM_pure F)) /\
  (CL_iotaCertsFull_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    _
    (_ :: _) =
    CL_PairM_pure F
End

(* Aux: added instances of ConLeche.defEqList *)
Definition CL_defEqList_PairM_def:
  (CL_defEqList_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    []
    [] =
    CL_PairM_pure T /\
  (CL_defEqList_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    CL_PairM_bind (r.defeq depth a b)
      (\(r1:bool). if r1 then CL_defEqList_PairM r env depth ass bs else CL_PairM_pure F) /\
  (CL_defEqList_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_PairM_pure F
End

(* Aux: added instances of ConLeche.iotaIndexOk *)
Definition CL_iotaIndexOk_PairM_def:
  (CL_iotaIndexOk_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (mI:num)
    (rP:num)
    (cnP:num)
    (tyCtor:CL_Expr)
    (margs:CL_Expr list)
    (idx:CL_Expr list) =
    if mI = rP then
      CL_PairM_pure T
    else
      case CL_piResidual tyCtor margs of
        SOME (residual:CL_Expr) =>
            CL_defEqList_PairM r env depth (DROP cnP (CL_Expr_getAppArgs residual)) idx
      | NONE => CL_PairM_pure F
End

(* Aux: added instances of ConLeche.proofIrrel *)
Definition CL_proofIrrel_PairM_def:
  (CL_proofIrrel_PairM : CL_CoreFns_PairM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (r.inferIO depth a)
      (\(ta:CL_Expr).
         CL_PairM_bind (r.inferIO depth ta)
           (\(r1:CL_Expr).
              CL_PairM_bind (r.whnf depth r1)
                (\(r2:CL_Expr).
                   case r2 of
                     CL_Expr_sort uT =>
                         CL_PairM_bind
                           (CL_liftFueled_PairM (CL_Str "level comparison")
                              (CL_Level_isEquiv uT CL_Level_zero))
                           (\(okA:bool).
                              CL_PairM_bind (r.inferIO depth b)
                                (\(tb:CL_Expr).
                                   CL_PairM_bind (r.inferIO depth tb)
                                     (\(r3:CL_Expr).
                                        CL_PairM_bind (r.whnf depth r3)
                                          (\(r4:CL_Expr).
                                             case r4 of
                                               CL_Expr_sort vT =>
                                                   CL_PairM_bind
                                                     (CL_liftFueled_PairM (CL_Str "level comparison")
                                                        (CL_Level_isEquiv vT CL_Level_zero))
                                                     (\(okB:bool). CL_PairM_pure (okA /\ okB))
                                             | _ => CL_PairM_pure F))))
                   | _ => CL_PairM_pure F)))
End

(* Aux: added instances of ConLeche.propIrrel *)
Definition CL_propIrrel_PairM_def:
  (CL_propIrrel_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_notProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a \/
       CL_notProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b then
      CL_PairM_pure F
    else if CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a /\
       CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b then
      CL_PairM_pure T
    else
      CL_PairM_bind (r.inferIO depth a)
        (\(ta:CL_Expr).
           CL_PairM_bind (r.inferIO depth ta)
             (\(r1:CL_Expr).
                CL_PairM_bind (r.whnf depth r1)
                  (\(r2:CL_Expr).
                     case r2 of
                       CL_Expr_sort uT =>
                           CL_PairM_bind
                             (CL_liftFueled_PairM (CL_Str "level comparison")
                                (CL_Level_isEquiv uT CL_Level_zero))
                             (\(okA:bool).
                                CL_PairM_bind (r.inferIO depth b)
                                  (\(tb:CL_Expr).
                                     CL_PairM_bind (r.inferIO depth tb)
                                       (\(r3:CL_Expr).
                                          CL_PairM_bind (r.whnf depth r3)
                                            (\(r4:CL_Expr).
                                               case r4 of
                                                 CL_Expr_sort vT =>
                                                     CL_PairM_bind
                                                       (CL_liftFueled_PairM (CL_Str "level comparison")
                                                          (CL_Level_isEquiv vT CL_Level_zero))
                                                       (\(okB:bool). CL_PairM_pure (okA /\ okB))
                                               | _ => CL_PairM_pure F))))
                     | _ => CL_PairM_pure F)))
End

(* Aux: added instances of ConLeche.structEtaCertWith *)
Definition CL_structEtaCertWith_PairM_def:
  (CL_structEtaCertWith_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (wtb:CL_Expr) =
    case CL_Expr_getAppFn a of
      CL_Expr_const c us =>
          (case CL_Env_findQ env c of
             SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF _) =>
                 (if LENGTH (CL_Expr_getAppArgs a) = cnP + cnF then
                    case CL_Expr_getAppFn wtb of
                      CL_Expr_const TT us' =>
                          (case CL_Env_findQ env TT of
                             SOME (CL_ConstantInfo_indInfo cvT caps) =>
                                 (case CL_Env_findTableQ env TT of
                                    SOME (tbl:CL_ProjTable) =>
                                        (if caps.eta /\
                                            tbl.ctor = c /\
                                            LENGTH (CL_Expr_getAppArgs wtb) = tbl.numParams /\
                                            LENGTH us' = LENGTH cvT.levelParams /\
                                            cvc.levelParams = cvT.levelParams then
                                           CL_PairM_bind
                                             (CL_liftFueled_PairM (CL_Str "level comparison")
                                                (CL_Level_isEquivList us us'))
                                             (\(r1:bool).
                                                if r1 then
                                                  CL_PairM_bind
                                                    (CL_defEqList_PairM r env depth
                                                       (TAKE tbl.numParams (CL_Expr_getAppArgs a))
                                                       (CL_Expr_getAppArgs wtb))
                                                    (\(r2:bool).
                                                       if r2 then
                                                         CL_defEqList_PairM r env depth
                                                           (DROP tbl.numParams (CL_Expr_getAppArgs a))
                                                           (CL_etaProjs TT b tbl.numFields)
                                                       else
                                                         CL_PairM_pure F)
                                                else
                                                  CL_PairM_pure F)
                                         else
                                           CL_PairM_pure F)
                                  | NONE => CL_PairM_pure F)
                           | _ => CL_PairM_pure F)
                    | _ => CL_PairM_pure F
                  else
                    CL_PairM_pure F)
           | _ => CL_PairM_pure F)
    | _ => CL_PairM_pure F
End

(* Aux: added instances of ConLeche.structEtaFull *)
Definition CL_structEtaFull_PairM_def:
  (CL_structEtaFull_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_etaCtorShape env a then
      CL_PairM_bind (r.inferIO depth b)
        (\(tb:CL_Expr).
           CL_PairM_bind (r.whnf depth tb) (\(wtb:CL_Expr). CL_structEtaCertWith_PairM r env depth a b wtb))
    else
      CL_PairM_pure F
End

(* Aux: added instances of ConLeche.structEtaExpand *)
Definition CL_structEtaExpand_PairM_def:
  (CL_structEtaExpand_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    0
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    _ =
    CL_structEtaFull_PairM r env depth a b /\
  (CL_structEtaExpand_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (SUC (k:num))
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_Expr_forallE dom body) =
    CL_structEtaExpand_PairM r env k (depth + 1) (CL_Expr_app a (CL_Expr_fvar depth dom))
      (CL_Expr_app b (CL_Expr_fvar depth dom))
      (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0) /\
  (CL_structEtaExpand_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (SUC _)
    _
    _
    _
    _ =
    CL_PairM_pure F
End

(* Aux: added instances of ConLeche.structEtaCert *)
Definition CL_structEtaCert_PairM_def:
  (CL_structEtaCert_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_etaCtorShape env a then
      CL_structEtaFull_PairM r env depth a b
    else
      case CL_etaCtorPartial env a of
        SOME (k:num) =>
            (if ~CL_Expr_ioNeutral b then
               CL_PairM_pure F
             else
               CL_PairM_bind (r.inferIO depth a)
                 (\(ta:CL_Expr).
                    CL_PairM_bind (r.inferIO depth b)
                      (\(tb:CL_Expr).
                         CL_PairM_bind (r.defeq depth tb ta)
                           (\(r1:bool).
                              if r1 then CL_structEtaExpand_PairM r env k depth a b ta else CL_PairM_pure F))))
      | NONE => CL_PairM_pure F
End

(* Aux: added instances of ConLeche.isPropType *)
Definition CL_isPropType_PairM_def:
  (CL_isPropType_PairM : CL_CoreFns_PairM -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (TT:CL_Expr) =
    CL_PairM_bind (r.inferIO depth TT)
      (\(r1:CL_Expr).
         CL_PairM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort u =>
                    CL_liftFueled_PairM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)
              | _ => CL_PairM_pure F))
End

(* Aux: added instances of ConLeche.unitLikeFields *)
Definition CL_unitLikeFields_PairM_def:
  (CL_unitLikeFields_PairM : CL_CoreFns_PairM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    0
    _
    _ =
    CL_PairM_pure T /\
  (CL_unitLikeFields_PairM : CL_CoreFns_PairM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (SUC (n:num))
    (depth:num)
    (CL_Expr_forallE dom body) =
    CL_PairM_bind (CL_isPropType_PairM r depth dom)
      (\(r1:bool).
         if r1 then
           CL_unitLikeFields_PairM r ul n (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
         else
           CL_PairM_bind (ul depth dom)
             (\(r2:bool).
                if r2 then
                  CL_unitLikeFields_PairM r ul n (depth + 1)
                    (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
                else
                  CL_PairM_pure F)) /\
  (CL_unitLikeFields_PairM : CL_CoreFns_PairM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (SUC _)
    _
    _ =
    CL_PairM_pure F
End

(* Aux: added instances of ConLeche.unitLikeStruct *)
Definition CL_unitLikeStruct_PairM_def:
  (CL_unitLikeStruct_PairM : CL_CoreFns_PairM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except) -> CL_Env -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (env:CL_Env)
    (depth:num)
    (w:CL_Expr) =
    case CL_unitLikeShape env w of
      SOME ((tele:CL_Expr), (n:num)) => CL_unitLikeFields_PairM r ul n depth tele
    | NONE => CL_PairM_pure F
End

(* Aux: added instances of ConLeche.unitLikeLoop *)
Definition CL_unitLikeLoop_PairM_def:
  (CL_unitLikeLoop_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    0
    _
    _ =
    CL_PairM_pure F /\
  (CL_unitLikeLoop_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (SUC (fuel:num))
    (depth:num)
    (TT:CL_Expr) =
    CL_PairM_bind (r.whnf depth TT)
      (\(w:CL_Expr).
         case w of
           CL_Expr_forallE dom body =>
               CL_unitLikeLoop_PairM r env fuel (depth + 1)
                 (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
         | _ => CL_unitLikeStruct_PairM r (CL_unitLikeLoop_PairM r env fuel) env depth w)
End

(* Aux: added instances of ConLeche.structUnitCert *)
Definition CL_structUnitCert_PairM_def:
  (CL_structUnitCert_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (r.inferIO depth a)
      (\(ta:CL_Expr).
         CL_PairM_bind (r.whnf depth ta)
           (\(wta:CL_Expr).
              if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
                CL_PairM_pure F
              else
                CL_PairM_bind (CL_unitLikeLoop_PairM r env CL_unitLikeFuel depth wta)
                  (\(r1:bool).
                     if r1 then
                       CL_PairM_bind (r.inferIO depth b)
                         (\(tb:CL_Expr).
                            CL_PairM_bind (r.whnf depth tb)
                              (\(wtb:CL_Expr).
                                 if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then
                                   CL_PairM_pure F
                                 else
                                   r.defeq depth wta wtb))
                     else
                       CL_PairM_pure F)))
End

(* Aux: added instances of ConLeche.etaCert *)
Definition CL_etaCert_PairM_def:
  (CL_etaCert_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (xenv:CL_Env)
    (depth:num)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (b:CL_Expr) =
    if ~CL_Expr_ioNeutral b then
      CL_PairM_pure F
    else
      CL_PairM_bind (r.inferIO depth b)
        (\(tb:CL_Expr).
           CL_PairM_bind (r.whnf depth tb)
             (\(r1:CL_Expr).
                case r1 of
                  CL_Expr_forallE ty2 cod2 =>
                      CL_PairM_bind (r.defeq depth ty2 ty1)
                        (\(r2:bool).
                           if r2 then
                             CL_PairM_bind
                               (r.defeq (depth + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar depth ty1) 0)
                                  (CL_Expr_app b (CL_Expr_fvar depth ty1)))
                               (\(r3:bool).
                                  if r3 then
                                    let xdo_jp = (\(xr:unit). CL_PairM_pure T) in
                                    if CL_CheckMode_verifiedChecks mode then
                                      CL_PairM_bind
                                        (r.infer (depth + 1)
                                           (CL_Expr_instantiate1 body1 (CL_Expr_fvar depth ty1) 0))
                                        (\(r4:CL_Expr).
                                           CL_PairM_bind
                                             (r.defeq (depth + 1) r4
                                                (CL_Expr_instantiate1 cod2 (CL_Expr_fvar depth ty1) 0))
                                             (\(r5:bool). if r5 then xdo_jp () else CL_PairM_pure F))
                                    else
                                      xdo_jp ()
                                  else
                                    CL_PairM_pure F)
                           else
                             CL_PairM_pure F)
                | _ => CL_PairM_pure F))
End

(* Aux: added instances of ConLeche.stuckIrrel *)
Definition CL_stuckIrrel_PairM_def:
  (CL_stuckIrrel_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (CL_structEtaCert_PairM r env depth a b)
      (\(r1:bool).
         if r1 then
           CL_PairM_pure T
         else
           CL_PairM_bind (CL_structEtaCert_PairM r env depth b a)
             (\(r2:bool).
                if r2 then
                  CL_PairM_pure T
                else
                  CL_PairM_bind (CL_structUnitCert_PairM r env depth a b)
                    (\(r3:bool). if r3 then CL_PairM_pure T else CL_proofIrrel_PairM r depth a b)))
End

(* Aux: added instances of ConLeche.formerSortLoop *)
Definition CL_formerSortLoop_PairM_def:
  (CL_formerSortLoop_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, CL_Level option) CL_Except # (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    0
    (e:CL_Expr) =
    CL_PairM_bind (wh d e)
      (\(r:CL_Expr). case r of CL_Expr_sort s => CL_PairM_pure (SOME s) | _ => CL_PairM_pure NONE) /\
  (CL_formerSortLoop_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, CL_Level option) CL_Except # (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_PairM_bind (wh d e)
      (\(r:CL_Expr).
         case r of
           CL_Expr_forallE dom b =>
               CL_formerSortLoop_PairM wh (d + 1) n (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
         | _ => CL_PairM_pure NONE)
End

(* Aux: added instances of ConLeche.formerNeverZeroAt *)
Definition CL_formerNeverZeroAt_PairM_def:
  (CL_formerNeverZeroAt_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    case CL_formerResSort cvT.type of
      SOME _ => CL_PairM_pure (CL_formerNeverZero cvT us)
    | NONE =>
          CL_PairM_bind
            (CL_formerSortLoop_PairM wh 0 (caps.nparams + caps.nIdx)
               (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type))
            (\(r:CL_Level option).
               case r of
                 SOME (s:CL_Level) => CL_PairM_pure (CL_PropWhen_isNever (CL_Level_zeronessOf s))
               | NONE => CL_PairM_pure F)
End

(* Aux: added instances of ConLeche.iotaCase3At *)
Definition CL_iotaCase3At_PairM_def:
  (CL_iotaCase3At_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (isK:bool)
    (induct:CL_Name)
    (us:CL_Level list) =
    if isK then
      CL_PairM_pure F
    else
      case CL_ctorFamily findQ induct of
        SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
            (if LENGTH cvT.levelParams = LENGTH us then
               CL_PairM_bind (CL_formerNeverZeroAt_PairM wh cvT caps us) (\(r:bool). CL_PairM_pure (~r))
             else
               CL_PairM_pure T)
      | NONE => CL_PairM_pure T
End

(* Aux: added instances of ConLeche.iotaCaseAt *)
Definition CL_iotaCaseAt_PairM_def:
  (CL_iotaCaseAt_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (isK:bool)
    (induct:CL_Name)
    (us:CL_Level list) =
    if CL_iotaNoCert findQ isK induct (LENGTH us) then
      CL_PairM_pure F
    else
      CL_iotaCase3At_PairM wh findQ isK induct us
End

(* Aux: added instances of ConLeche.familyNeverZeroAt *)
Definition CL_familyNeverZeroAt_PairM_def:
  (CL_familyNeverZeroAt_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    if caps.neverZero then CL_PairM_pure T else CL_formerNeverZeroAt_PairM wh cvT caps us
End

(* Aux: added instances of ConLeche.majorToCtor *)
Definition CL_majorToCtor_PairM_def:
  (CL_majorToCtor_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (xrecName:CL_Name)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    if CL_isCtorApp env major then
      CL_PairM_pure major
    else
      case rules of
        [(rl:CL_RecRule)] =>
            (case CL_Env_findQ env rl.ctor of
               SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                   (case CL_Env_findQ env TT of
                      SOME (CL_ConstantInfo_indInfo cvT caps) =>
                          (if isK then
                             CL_PairM_bind (r.inferIO depth major)
                               (\(r1:CL_Expr).
                                  CL_PairM_bind (r.whnf depth r1)
                                    (\(tmaj:CL_Expr).
                                       case CL_Expr_getAppFn tmaj of
                                         CL_Expr_const T' ust =>
                                             (if T' = TT /\ LENGTH cvj.levelParams = LENGTH ust then
                                                if cnP <= LENGTH (CL_Expr_getAppArgs tmaj) then
                                                  let fab = CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                                          (TAKE cnP (CL_Expr_getAppArgs tmaj)) in
                                                  if (CL_Expr_wscopedB depth fab /\
                                                      CL_Expr_looseBVarsBounded 0 fab) /\
                                                     EVERY
                                                       (\(l:num # CL_Expr).
                                                          MEM l (CL_Expr_fvarLeaves major))
                                                       (CL_Expr_fvarLeaves fab) then
                                                    CL_PairM_bind (r.inferIO depth fab)
                                                      (\(r2:CL_Expr).
                                                         CL_PairM_bind (r.defeq depth tmaj r2)
                                                           (\(r3:bool).
                                                              if r3 then
                                                                CL_PairM_bind
                                                                  (if CL_CheckMode_verifiedChecks mode then
                                                                     CL_proofIrrel_PairM r depth fab major
                                                                   else
                                                                     CL_PairM_pure T)
                                                                  (\(r4:bool).
                                                                     if r4 then
                                                                       CL_PairM_pure fab
                                                                     else
                                                                       CL_PairM_pure major)
                                                              else
                                                                CL_PairM_pure major))
                                                  else
                                                    CL_PairM_pure major
                                                else
                                                  CL_PairM_pure major
                                              else
                                                CL_PairM_pure major)
                                       | _ => CL_PairM_pure major))
                           else
                             case CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps of
                               SOME (tbl:CL_ProjTable) =>
                                   CL_PairM_bind (r.inferIO depth major)
                                     (\(r1:CL_Expr).
                                        CL_PairM_bind (r.whnf depth r1)
                                          (\(tmaj:CL_Expr).
                                             case CL_Expr_getAppFn tmaj of
                                               CL_Expr_const T' ust =>
                                                   (if T' = TT /\
                                                       LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
                                                       LENGTH ust = LENGTH cvT.levelParams then
                                                      CL_PairM_bind
                                                        (CL_familyNeverZeroAt_PairM r.whnf cvT caps ust)
                                                        (\(r2:bool).
                                                           if r2 then
                                                             let fab = CL_Expr_mkAppN
                                                                     (CL_Expr_const tbl.ctor ust)
                                                                     (CL_etaFabArgsE TT
                                                                        (CL_Expr_getAppArgs tmaj)
                                                                        major
                                                                        tbl.numFields) in
                                                             if (CL_Expr_wscopedB depth fab /\
                                                                 CL_Expr_looseBVarsBounded 0 fab) /\
                                                                EVERY
                                                                  (\(l:num # CL_Expr).
                                                                     MEM l (CL_Expr_fvarLeaves major))
                                                                  (CL_Expr_fvarLeaves fab) then
                                                               CL_PairM_pure fab
                                                             else
                                                               CL_PairM_pure major
                                                           else
                                                             CL_PairM_pure major)
                                                    else
                                                      CL_PairM_pure major)
                                             | _ => CL_PairM_pure major))
                             | NONE =>
                                   (if TT = CL_andName then
                                      CL_PairM_bind (r.inferIO depth major)
                                        (\(r1:CL_Expr).
                                           CL_PairM_bind (r.whnf depth r1)
                                             (\(tmaj:CL_Expr).
                                                case CL_Expr_getAppFn tmaj of
                                                  CL_Expr_const T' ust =>
                                                      (if T' = TT /\
                                                          LENGTH (CL_Expr_getAppArgs tmaj) = cnP /\
                                                          LENGTH cvj.levelParams = LENGTH ust /\
                                                          CL_andRescueSlots env rl.ctor cnP then
                                                         let fab = CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                                                 (CL_Expr_getAppArgs tmaj ++
                                                                    [CL_Expr_proj TT 0 major;
                                                                     CL_Expr_proj TT 1 major]) in
                                                         if (CL_Expr_wscopedB depth fab /\
                                                             CL_Expr_looseBVarsBounded 0 fab) /\
                                                            EVERY
                                                              (\(l:num # CL_Expr).
                                                                 MEM l (CL_Expr_fvarLeaves major))
                                                              (CL_Expr_fvarLeaves fab) then
                                                           CL_PairM_bind (r.inferIO depth fab)
                                                             (\(r2:CL_Expr).
                                                                CL_PairM_bind (r.defeq depth tmaj r2)
                                                                  (\(r3:bool).
                                                                     if r3 then
                                                                       CL_PairM_bind
                                                                         (if CL_CheckMode_verifiedChecks
                                                                               mode then
                                                                            CL_proofIrrel_PairM r depth fab
                                                                              major
                                                                          else
                                                                            CL_PairM_pure T)
                                                                         (\(r4:bool).
                                                                            if r4 then
                                                                              CL_PairM_pure fab
                                                                            else
                                                                              CL_PairM_pure major)
                                                                     else
                                                                       CL_PairM_pure major))
                                                         else
                                                           CL_PairM_pure major
                                                       else
                                                         CL_PairM_pure major)
                                                | _ => CL_PairM_pure major))
                                    else
                                      CL_PairM_pure major))
                    | _ => CL_PairM_pure major)
             | _ => CL_PairM_pure major)
      | _ => CL_PairM_pure major
End

(* Aux: added instances of ConLeche.litMajorToCtor *)
Definition CL_litMajorToCtor_PairM_def:
  (CL_litMajorToCtor_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitStored env then
       r.whnf depth (CL_strLitToConstructor s)
     else
       CL_PairM_pure (CL_Expr_lit (CL_Literal_strVal s))) /\
  (CL_litMajorToCtor_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_PairM_pure (CL_litToCtorIfNat env e)
End

(* Aux: added instances of ConLeche.projLitToCtor *)
Definition CL_projLitToCtor_PairM_def:
  (CL_projLitToCtor_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitStored env then
       r.whnf depth (CL_strLitToConstructor s)
     else
       CL_PairM_pure (CL_Expr_lit (CL_Literal_strVal s))) /\
  (CL_projLitToCtor_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_PairM_pure e
End

(* Aux: added instances of ConLeche.prepareMajor *)
Definition CL_prepareMajor_PairM_def:
  (CL_prepareMajor_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (recName:CL_Name)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    if isK then
      CL_PairM_bind (CL_majorToCtor_PairM mode r env depth recName isK rules major)
        (\(majorK:CL_Expr).
           if CL_isCtorApp env majorK then
             CL_litMajorToCtor_PairM r env depth majorK
           else
             CL_PairM_pure majorK)
    else
      let xdo_jp = (\(majorE:CL_Expr).
               if CL_isCtorApp env majorE /\ ~CL_Expr_isNatSuccApp majorE then
                 CL_PairM_pure majorE
               else
                 CL_PairM_bind (r.whnf depth majorE)
                   (\(major0:CL_Expr).
                      CL_PairM_bind (CL_litMajorToCtor_PairM r env depth major0)
                        (\(major1:CL_Expr). CL_majorToCtor_PairM mode r env depth recName isK rules major1))) in
      if CL_Expr_isStrLit major then
        CL_PairM_bind (CL_PairM_pure major) (\(majorE:CL_Expr). xdo_jp majorE)
      else
        CL_PairM_bind (CL_majorToCtor_PairM mode r env depth recName isK rules major)
          (\(majorE:CL_Expr). xdo_jp majorE)
End

(* Aux: added instances of ConLeche.iotaRec *)
Definition CL_iotaRec_PairM_def:
  (CL_iotaRec_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    case CL_Expr_getAppFn e of
      CL_Expr_const c us =>
          (case CL_Env_findQ env c of
             SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                 (let args = CL_Expr_getAppArgs e in
                  if LENGTH args = mI + 1 /\
                     LENGTH us = LENGTH cv.levelParams /\
                     IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
                    CL_PairM_bind
                      (CL_prepareMajor_PairM mode r env depth c isK rules
                         (CL_List_getD args mI (CL_Expr_bvar 0)))
                      (\(major:CL_Expr).
                         case CL_Expr_getAppFn major of
                           CL_Expr_const cj usj =>
                               (case CL_Env_findQ env cj of
                                  SOME (CL_ConstantInfo_ctorInfo cvj cnP _ induct) =>
                                      (case FIND (\(r':CL_RecRule). r'.ctor = cj) rules of
                                         SOME (rl:CL_RecRule) =>
                                             (let margs = CL_Expr_getAppArgs major in
                                              if LENGTH margs = cnP + rl.nfields then
                                                let cmp = CL_recFireComparands rl cnP cv.levelParams us
                                                        cvj.levelParams
                                                        args
                                                        rP in
                                                CL_PairM_bind
                                                  (if CL_CheckMode_verifiedChecks mode then
                                                     CL_PairM_bind
                                                       (CL_iotaCaseAt_PairM r.whnf (CL_Env_findQ env) isK
                                                          induct
                                                          (FST cmp))
                                                       (\(c3:bool).
                                                          if c3 then
                                                            CL_PairM_bind
                                                              (CL_liftFueled_PairM
                                                                 (CL_Str "level comparison")
                                                                 (CL_Level_isEquivList usj (FST cmp)))
                                                              (\(r1:bool).
                                                                 if r1 then
                                                                   CL_PairM_bind
                                                                     (CL_defEqList_PairM r env depth
                                                                        (TAKE cnP margs)
                                                                        (SND cmp))
                                                                     (\(r2:bool).
                                                                        if r2 then
                                                                          CL_PairM_bind
                                                                            (CL_iotaCertsFull_PairM r env
                                                                               depth
                                                                               (CL_Expr_instantiateLevelParams
                                                                                  cvj.levelParams
                                                                                  usj
                                                                                  cvj.type)
                                                                               margs)
                                                                            (\(r3:bool).
                                                                               if r3 then
                                                                                 CL_iotaIndexOk_PairM r env
                                                                                   depth
                                                                                   mI
                                                                                   rP
                                                                                   cnP
                                                                                   (CL_Expr_instantiateLevelParams
                                                                                      cvj.levelParams
                                                                                      usj
                                                                                      cvj.type)
                                                                                   margs
                                                                                   (DROP rP (TAKE mI args))
                                                                               else
                                                                                 CL_PairM_pure F)
                                                                        else
                                                                          CL_PairM_pure F)
                                                                 else
                                                                   CL_PairM_pure F)
                                                          else
                                                            CL_PairM_pure T)
                                                   else
                                                     CL_PairM_pure T)
                                                  (\(r1:bool).
                                                     if r1 then
                                                       CL_PairM_pure
                                                         (SOME
                                                            (CL_RecRule_iotaReduct rl cv.levelParams us rP
                                                               (TAKE rP args ++ DROP cnP margs)))
                                                     else
                                                       CL_PairM_pure NONE)
                                              else
                                                CL_PairM_pure NONE)
                                       | NONE => CL_PairM_pure NONE)
                                | _ => CL_PairM_pure NONE)
                         | _ => CL_PairM_pure NONE)
                  else
                    CL_PairM_pure NONE)
           | _ => CL_PairM_pure NONE)
    | _ => CL_PairM_pure NONE
End

(* Aux: added instances of ConLeche.reduceProjCore *)
Definition CL_reduceProjCore_PairM_def:
  (CL_reduceProjCore_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Name -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    (c:CL_Expr) =
    CL_PairM_bind (CL_projLitToCtor_PairM r env depth c)
      (\(c1:CL_Expr).
         case CL_Env_findProjQ env sn i of
           SOME (entry:CL_ProjEntry) =>
               (case CL_Expr_getAppFn c1 of
                  CL_Expr_const k us =>
                      (let args = CL_Expr_getAppArgs c1 in
                       if k = entry.ctor /\
                          i < entry.numFields /\
                          LENGTH args = entry.numParams + entry.numFields /\
                          LENGTH us = LENGTH entry.levelParams then
                         if CL_projCertAt env (CL_CheckMode_verifiedChecks mode) k args then
                           CL_PairM_pure (SOME (CL_List_getD args (entry.numParams + i) (CL_Expr_bvar 0)))
                         else
                           CL_PairM_pure NONE
                       else
                         CL_PairM_pure NONE)
                | _ => CL_PairM_pure NONE)
         | NONE => CL_PairM_pure NONE)
End

(* Aux: added instances of ConLeche.whnfCoreBody *)
Definition CL_whnfCoreBody_PairM_def:
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_sort u) =
    CL_PairM_pure (CL_Expr_sort u) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    CL_PairM_pure (CL_Expr_fvar idx ty) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_PairM_pure (CL_Expr_forallE ty body) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_PairM_pure (CL_Expr_lam ty body) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_const n us) =
    CL_PairM_pure (CL_Expr_const n us) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lit l) =
    CL_PairM_pure (CL_Expr_lit l) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_app f a) =
    CL_PairM_bind (r.whnfCore cheap depth f)
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_lam _ body => r.whnfCore cheap depth (CL_Expr_instantiate1 body a 0)
         | (f':CL_Expr) =>
               CL_PairM_bind (CL_iotaRec_PairM mode r env depth (CL_Expr_app f' a))
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (e'':CL_Expr) => r.whnfCore cheap depth e''
                    | NONE => CL_PairM_pure (CL_Expr_app f' a))) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    (let xdo_jp = (\(c:CL_Expr).
              CL_PairM_bind (CL_reduceProjCore_PairM mode r env depth sn i c)
                (\(r1:CL_Expr option).
                   case r1 of
                     SOME (m':CL_Expr) => r.whnfCore cheap depth m'
                   | NONE => CL_PairM_pure (CL_Expr_proj sn i pe))) in
     if cheap then
       CL_PairM_bind (r.whnfCore T depth pe) (\(c:CL_Expr). xdo_jp c)
     else
       CL_PairM_bind (r.whnf depth pe) (\(c:CL_Expr). xdo_jp c)) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_letE _ v b) =
    r.whnfCore cheap depth (CL_Expr_instantiate1 b v 0) /\
  (CL_whnfCoreBody_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_PairM_throw (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment"))
End

(* Aux: added instances of ConLeche.whnfStep *)
Definition CL_whnfStep_PairM_def:
  (CL_whnfStep_PairM : CL_CoreFns_PairM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (e:CL_Expr) =
    CL_PairM_bind (r.whnfCore F depth e)
      (\(e1:CL_Expr).
         CL_PairM_bind (CL_reduceNat_PairM r env depth e1)
           (\(r1:CL_Expr option).
              case r1 of
                SOME (e2:CL_Expr) => (if CL_Expr_isLit e2 then CL_PairM_pure e2 else k e2)
              | NONE =>
                    (case CL_unfoldDefinition env e1 of
                       SOME (e2:CL_Expr) => k e2
                     | NONE => CL_PairM_pure e1)))
End

(* Aux: added instances of ConLeche.whnfLoop *)
Definition CL_whnfLoop_PairM_def:
  (CL_whnfLoop_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    0
    _ =
    CL_PairM_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop")) /\
  (CL_whnfLoop_PairM : CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_whnfStep_PairM r env depth (CL_whnfLoop_PairM r env depth n) e
End

(* Aux: added instances of ConLeche.whnfBody *)
Definition CL_whnfBody_PairM_def:
  (CL_whnfBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_whnfLoop_PairM r env depth CL_whnfLoopFuel e
End

(* Aux: added instances of ConLeche.ensureSort *)
Definition CL_ensureSort_PairM_def:
  (CL_ensureSort_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Level) CL_Except # (CL_CheckError, CL_Level) CL_Except)
    (r:CL_CoreFns_PairM)
    (xenv:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_PairM_bind (r.whnf depth e)
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_sort u => CL_PairM_pure u
         | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))
End

(* Aux: added instances of ConLeche.checkGuardRows *)
Definition CL_checkGuardRows_PairM_def:
  (CL_checkGuardRows_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_Level -> (num # CL_Expr) list -> (CL_CheckError, unit) CL_Except # (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (guardSort:CL_Level)
    [] =
    CL_PairM_pure () /\
  (CL_checkGuardRows_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_Level -> (num # CL_Expr) list -> (CL_CheckError, unit) CL_Except # (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (guardSort:CL_Level)
    (((d:num), (dom:CL_Expr)) :: (rest:(num # CL_Expr) list)) =
    CL_PairM_bind (inf d dom)
      (\(r:CL_Expr).
         CL_PairM_bind (wh d r)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_sort u =>
                    (let xdo_jp = (\(xr:unit). CL_checkGuardRows_PairM inf wh guardSort rest) in
                     if CL_Level_zeroWhereZero guardSort u then
                       xdo_jp ()
                     else
                       CL_PairM_bind
                         (CL_PairM_throw
                            (CL_CheckError_invalid
                               (CL_Str "projection from a propositional structure must be a proposition")))
                         (\(xr:unit). xdo_jp xr))
              | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
End

(* Aux: added instances of ConLeche.projGuardSort *)
Definition CL_projGuardSort_PairM_def:
  (CL_projGuardSort_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> (CL_CheckError, CL_Level option) CL_Except # (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    case CL_formerResSort cvT.type of
      SOME (s:CL_Level) => CL_PairM_pure (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
    | NONE =>
          CL_PairM_bind
            (CL_formerSortLoop_PairM wh 0 (caps.nparams + caps.nIdx)
               (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type))
            (\(r:CL_Level option).
               case r of
                 SOME (s:CL_Level) =>
                     CL_PairM_pure (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
               | NONE =>
                     CL_PairM_throw
                       (CL_CheckError_invalid
                          (CL_Str "projection from a structure whose type reaches no sort")))
End

(* Aux: added instances of ConLeche.checkProjGuard *)
Definition CL_checkProjGuard_PairM_def:
  (CL_checkProjGuard_PairM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except) -> CL_Env -> CL_ProjEntry -> CL_Level list -> (CL_CheckError, unit) CL_Except # (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (env:CL_Env)
    (entry:CL_ProjEntry)
    (us:CL_Level list) =
    case CL_Env_findQ env entry.structName of
      SOME (CL_ConstantInfo_indInfo cvT caps) =>
          CL_PairM_bind (CL_projGuardSort_PairM wh cvT caps us)
            (\(r:CL_Level option).
               case r of
                 NONE => CL_PairM_pure ()
               | SOME (guardSort:CL_Level) =>
                     (case CL_projGuardRows (CL_Env_findQ env) entry us of
                        SOME (rows:(num # CL_Expr) list) => CL_checkGuardRows_PairM inf wh guardSort rows
                      | NONE =>
                            CL_PairM_throw
                              (CL_CheckError_invalid
                                 (CL_Str "projection from a propositional structure must be a proposition"))))
    | _ =>
          CL_PairM_throw
            (CL_CheckError_invalid (CL_Str "projection from a propositional structure must be a proposition"))
End

(* Aux: added instances of ConLeche.defeqArg *)
Definition CL_defeqArg_PairM_def:
  (CL_defeqArg_PairM : CL_CoreFns_PairM -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (a:CL_Expr)
    (ta:CL_Expr)
    (ty:CL_Expr) =
    if CL_Expr_isEagerReduce a then r.defeqE depth ta ty else r.defeq depth ta ty
End

(* Aux: added instances of ConLeche.inferBody *)
Definition CL_inferBody_PairM_def:
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_sort u) =
    CL_PairM_pure (CL_Expr_sort (CL_Level_succ u)) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    (if idx < depth then
       CL_PairM_pure ty
     else
       CL_PairM_throw (CL_CheckError_invalid (CL_Str "free variable out of scope"))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       NONE => CL_PairM_throw (CL_unknownConstError n)
     | SOME (ci:CL_ConstantInfo) =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            let xdo_jp = (\(xr:unit). CL_PairM_pure (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
            if LENGTH us = LENGTH cv.levelParams then
              xdo_jp ()
            else
              CL_PairM_bind
                (CL_PairM_throw
                   (CL_CheckError_invalid
                      (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n)))
                (\(xr:unit). xdo_jp xr))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_natVal _)) =
    (if CL_natLitStored env then
       CL_PairM_pure (CL_Expr_const CL_natName [])
     else
       CL_PairM_throw (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations"))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal _)) =
    (if CL_strLitStored env then
       CL_PairM_pure (CL_Expr_const CL_stringName [])
     else
       CL_PairM_throw
         (CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations"))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_PairM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_PairM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort u =>
                    CL_PairM_bind
                      (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
                      (\(r3:CL_Expr).
                         CL_PairM_bind (CL_ensureSort_PairM r env (depth + 1) r3)
                           (\(v:CL_Level). CL_PairM_pure (CL_Expr_sort (CL_Level_imax u v))))
              | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_PairM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_PairM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort _ =>
                    CL_PairM_bind
                      (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
                      (\(bt:CL_Expr). CL_PairM_pure (CL_Expr_forallE ty (CL_Expr_abstract1 bt depth 0)))
              | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f a) =
    CL_PairM_bind (r.infer depth f)
      (\(tf:CL_Expr).
         CL_PairM_bind (r.whnf depth tf)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_forallE ty body =>
                    CL_PairM_bind (r.infer depth a)
                      (\(ta:CL_Expr).
                         CL_PairM_bind (CL_defeqArg_PairM r depth a ta ty)
                           (\(r2:bool).
                              let xdo_jp = (\(xr:unit). CL_PairM_pure (CL_Expr_instantiate1 body a 0)) in
                              if r2 then
                                xdo_jp ()
                              else
                                CL_PairM_bind
                                  (CL_PairM_throw
                                     (CL_CheckError_invalid (CL_Str "application type mismatch")))
                                  (\(xr:unit). xdo_jp xr)))
              | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "function expected")))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    CL_PairM_bind (r.infer depth pe)
      (\(r1:CL_Expr).
         CL_PairM_bind (r.whnf depth r1)
           (\(te:CL_Expr).
              case CL_Expr_getAppFn te of
                CL_Expr_const TT us =>
                    (case CL_Env_findProjQ env TT i of
                       SOME (entry:CL_ProjEntry) =>
                           (if TT = sn /\
                               LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
                               LENGTH us = LENGTH entry.levelParams then
                              CL_PairM_bind (CL_checkProjGuard_PairM r.inferIO r.whnf env entry us)
                                (\(xr:unit).
                                   CL_PairM_pure (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
                            else
                              CL_PairM_throw
                                (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
                     | NONE =>
                           CL_PairM_throw
                             (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
              | _ =>
                    CL_PairM_throw
                      (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_letE ty v b) =
    CL_PairM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_PairM_bind (CL_ensureSort_PairM r env depth r1)
           (\(xx:CL_Level).
              CL_PairM_bind (r.infer depth v)
                (\(r2:CL_Expr).
                   CL_PairM_bind (r.defeq depth r2 ty)
                     (\(r3:bool).
                        let xdo_jp = (\(xr:unit). r.infer depth (CL_Expr_instantiate1 b v 0)) in
                        if r3 then
                          xdo_jp ()
                        else
                          CL_PairM_bind
                            (CL_PairM_throw (CL_CheckError_invalid (CL_Str "let value type mismatch")))
                            (\(xr:unit). xdo_jp xr))))) /\
  (CL_inferBody_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_PairM_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

(* Aux: added instances of ConLeche.inferBodyIO *)
Definition CL_inferBodyIO_PairM_def:
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_sort u) =
    CL_PairM_pure (CL_Expr_sort (CL_Level_succ u)) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    (if idx < depth then
       CL_PairM_pure ty
     else
       CL_PairM_throw (CL_CheckError_invalid (CL_Str "free variable out of scope"))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       NONE => CL_PairM_throw (CL_unknownConstError n)
     | SOME (ci:CL_ConstantInfo) =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            let xdo_jp = (\(xr:unit). CL_PairM_pure (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
            if LENGTH us = LENGTH cv.levelParams then
              xdo_jp ()
            else
              CL_PairM_bind
                (CL_PairM_throw
                   (CL_CheckError_invalid
                      (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n)))
                (\(xr:unit). xdo_jp xr))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_natVal _)) =
    (if CL_natLitStored env then
       CL_PairM_pure (CL_Expr_const CL_natName [])
     else
       CL_PairM_throw (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations"))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal _)) =
    (if CL_strLitStored env then
       CL_PairM_pure (CL_Expr_const CL_stringName [])
     else
       CL_PairM_throw
         (CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations"))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_PairM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_PairM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort u =>
                    CL_PairM_bind
                      (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
                      (\(r3:CL_Expr).
                         CL_PairM_bind (CL_ensureSort_PairM r env (depth + 1) r3)
                           (\(v:CL_Level). CL_PairM_pure (CL_Expr_sort (CL_Level_imax u v))))
              | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_PairM_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
      (\(bt:CL_Expr). CL_PairM_pure (CL_Expr_forallE ty (CL_Expr_abstract1 bt depth 0))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f a) =
    CL_PairM_bind (r.infer depth f)
      (\(tf:CL_Expr).
         CL_PairM_bind (r.whnf depth tf)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_forallE _ body => CL_PairM_pure (CL_Expr_instantiate1 body a 0)
              | _ => CL_PairM_throw (CL_CheckError_invalid (CL_Str "function expected")))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    CL_PairM_bind (r.infer depth pe)
      (\(r1:CL_Expr).
         CL_PairM_bind (r.whnf depth r1)
           (\(te:CL_Expr).
              case CL_Expr_getAppFn te of
                CL_Expr_const TT us =>
                    (case CL_Env_findProjQ env TT i of
                       SOME (entry:CL_ProjEntry) =>
                           (if TT = sn /\
                               LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
                               LENGTH us = LENGTH entry.levelParams then
                              CL_PairM_bind (CL_checkProjGuard_PairM r.infer r.whnf env entry us)
                                (\(xr:unit).
                                   CL_PairM_pure (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
                            else
                              CL_PairM_throw
                                (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
                     | NONE =>
                           CL_PairM_throw
                             (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
              | _ =>
                    CL_PairM_throw
                      (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_letE _ v b) =
    r.infer depth (CL_Expr_instantiate1 b v 0) /\
  (CL_inferBodyIO_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_PairM_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

(* Aux: added instances of ConLeche.defeqSpine *)
Definition CL_defeqSpine_PairM_def:
  (CL_defeqSpine_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    case CL_Expr_getAppFn a of
      CL_Expr_const n us =>
          (case CL_Expr_getAppFn b of
             CL_Expr_const n' us' =>
                 (if n = n' /\ LENGTH (CL_Expr_getAppArgs a) = LENGTH (CL_Expr_getAppArgs b) then
                    case CL_Level_isEquivList us us' of
                      SOME T =>
                          CL_defEqList_PairM r env depth (REVERSE (CL_Expr_getAppArgs a))
                            (REVERSE (CL_Expr_getAppArgs b))
                    | _ => CL_PairM_pure F
                  else
                    CL_PairM_pure F)
           | _ => CL_PairM_pure F)
    | _ => CL_PairM_pure F
End

(* Aux: added instances of ConLeche.defeqBindersInner *)
Definition CL_defeqBindersInner_PairM_def:
  (CL_defeqBindersInner_PairM : CL_CheckMode -> CL_CoreFns_PairM -> bool -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (lam:bool)
    (depth:num)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_PairM_bind (r.defeq (depth + 1) b1 b2)
      (\(r1:bool).
         if r1 then
           let xdo_jp = (\(xr:unit). CL_PairM_pure T) in
           if lam /\ CL_CheckMode_verifiedChecks mode then
             CL_PairM_bind (r.infer (depth + 1) b1)
               (\(r2:CL_Expr).
                  CL_PairM_bind (r.infer (depth + 1) b2)
                    (\(r3:CL_Expr).
                       CL_PairM_bind (r.defeq (depth + 1) r2 r3)
                         (\(r4:bool). if r4 then xdo_jp () else CL_PairM_pure F)))
           else
             xdo_jp ()
         else
           CL_PairM_pure F)
End

(* Aux: added instances of ConLeche.defeqDomain *)
Definition CL_defeqDomain_PairM_def:
  (CL_defeqDomain_PairM : CL_CoreFns_PairM -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (ty2:CL_Expr)
    (dom2:CL_Expr) =
    if ty1 = ty2 then CL_PairM_pure T else r.defeq depth (CL_Expr_instantiateList ty1 fvs 0) dom2
End

(* Aux: added instances of ConLeche.defeqBinders *)
Definition CL_defeqBinders_PairM_def:
  (CL_defeqBinders_PairM : CL_CheckMode -> CL_CoreFns_PairM -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (lam:bool)
    (fuel:num)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (ty2:CL_Expr)
    (body2:CL_Expr) =
    let dom2 = CL_Expr_instantiateList ty2 fvs 0 in
    CL_PairM_bind (CL_defeqDomain_PairM r depth fvs ty1 ty2 dom2)
      (\(r1:bool).
         if r1 then
           let fvs' = CL_Expr_fvar depth dom2 :: fvs in
           case (fuel, CL_Expr_binderPairQ lam body1 body2) of
             (SUC (fuel1:num), SOME ((ty1':CL_Expr), ((body1':CL_Expr), ((ty2':CL_Expr), (body2':CL_Expr))))) =>
                 CL_defeqBinders_PairM mode r lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
           | (_, _) =>
                 CL_defeqBindersInner_PairM mode r lam depth (CL_Expr_instantiateList body1 fvs' 0)
                   (CL_Expr_instantiateList body2 fvs' 0)
         else
           CL_PairM_pure F)
Termination
  WF_REL_TAC ‘measure (\(x0,x1,x2,x3,x4,x5,x6,x7,x8,x9). x3)’ >> rw [] >> gvs []
End

(* Aux: added instances of ConLeche.quickDefEq *)
Definition CL_quickDefEq_PairM_def:
  (CL_quickDefEq_PairM : CL_CheckMode -> CL_CoreFns_PairM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool option) CL_Except # (CL_CheckError, bool option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_PairM_pure (SOME T)
    else
      case (a, b) of
        (CL_Expr_sort u, CL_Expr_sort v) =>
            CL_PairM_bind (CL_liftFueled_PairM (CL_Str "level comparison") (CL_Level_isEquiv u v))
              (\(ok:bool). CL_PairM_pure (SOME ok))
      | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_PairM_pure (SOME (l1 = l2))
      | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
            CL_PairM_bind (CL_defeqBinders_PairM mode r F CL_bindersFuel depth [] ty1 body1 ty2 body2)
              (\(ok:bool). CL_PairM_pure (SOME ok))
      | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
            CL_PairM_bind (CL_defeqBinders_PairM mode r T CL_bindersFuel depth [] ty1 body1 ty2 body2)
              (\(ok:bool). CL_PairM_pure (SOME ok))
      | (_, _) => CL_PairM_pure NONE
End

(* Aux: added instances of ConLeche.defeqOffset *)
Definition CL_defeqOffset_PairM_def:
  (CL_defeqOffset_PairM : CL_CoreFns_PairM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool option) CL_Except # (CL_CheckError, bool option) CL_Except)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
      CL_PairM_pure (SOME T)
    else if CL_Expr_isLit a /\ CL_Expr_isLit b then
      CL_PairM_pure NONE
    else
      case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
        (SOME (x:CL_Expr), SOME (y:CL_Expr)) =>
            CL_PairM_bind (r.defeq depth x y) (\(ok:bool). CL_PairM_pure (SOME ok))
      | (_, _) => CL_PairM_pure NONE
End

(* Aux: added instances of ConLeche.tryUnfoldProjApp *)
Definition CL_tryUnfoldProjApp_PairM_def:
  (CL_tryUnfoldProjApp_PairM : CL_CoreFns_PairM -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (e:CL_Expr) =
    if CL_Expr_headIsProj e then
      CL_PairM_bind (r.whnfCore F depth e)
        (\(e':CL_Expr). if e' = e then CL_PairM_pure NONE else CL_PairM_pure (SOME e'))
    else
      CL_PairM_pure NONE
End

(* Aux: added instances of ConLeche.deltaQuick *)
Definition CL_deltaQuick_PairM_def:
  (CL_deltaQuick_PairM : CL_CheckMode -> CL_CoreFns_PairM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_DeltaStep) CL_Except # (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (CL_quickDefEq_PairM mode r depth a b)
      (\(r1:bool option).
         case r1 of
           SOME T => CL_PairM_pure CL_DeltaStep_eq
         | SOME F => CL_PairM_pure CL_DeltaStep_diff
         | NONE => CL_PairM_pure (CL_DeltaStep_cont a b))
End

(* Aux: added instances of ConLeche.lazyDeltaStep *)
Definition CL_lazyDeltaStep_PairM_def:
  (CL_lazyDeltaStep_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_DeltaStep) CL_Except # (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    case (CL_unfoldableHead env a, CL_unfoldableHead env b) of
      (F, F) => CL_PairM_pure CL_DeltaStep_unknown
    | (T, F) =>
          CL_PairM_bind (CL_tryUnfoldProjApp_PairM r depth b)
            (\(r1:CL_Expr option).
               case r1 of
                 SOME (b2:CL_Expr) => CL_deltaQuick_PairM mode r depth a b2
               | NONE =>
                     (case CL_unfoldDefinition env a of
                        SOME (a2:CL_Expr) =>
                            CL_PairM_bind (r.whnfCore T depth a2)
                              (\(a3:CL_Expr). CL_deltaQuick_PairM mode r depth a3 b)
                      | NONE => CL_PairM_pure CL_DeltaStep_unknown))
    | (F, T) =>
          CL_PairM_bind (CL_tryUnfoldProjApp_PairM r depth a)
            (\(r1:CL_Expr option).
               case r1 of
                 SOME (a2:CL_Expr) => CL_deltaQuick_PairM mode r depth a2 b
               | NONE =>
                     (case CL_unfoldDefinition env b of
                        SOME (b2:CL_Expr) =>
                            CL_PairM_bind (r.whnfCore T depth b2)
                              (\(b3:CL_Expr). CL_deltaQuick_PairM mode r depth a b3)
                      | NONE => CL_PairM_pure CL_DeltaStep_unknown))
    | (T, T) =>
          (let ha = CL_headHint env a in
           let hb = CL_headHint env b in
           if CL_ReducibilityHint_lt hb ha then
             case CL_unfoldDefinition env a of
               SOME (a2:CL_Expr) =>
                   CL_PairM_bind (r.whnfCore T depth a2)
                     (\(a3:CL_Expr). CL_deltaQuick_PairM mode r depth a3 b)
             | NONE => CL_PairM_pure CL_DeltaStep_unknown
           else if CL_ReducibilityHint_lt ha hb then
             case CL_unfoldDefinition env b of
               SOME (b2:CL_Expr) =>
                   CL_PairM_bind (r.whnfCore T depth b2)
                     (\(b3:CL_Expr). CL_deltaQuick_PairM mode r depth a b3)
             | NONE => CL_PairM_pure CL_DeltaStep_unknown
           else
             CL_PairM_bind
               (if CL_ReducibilityHint_sameRegular ha hb /\ CL_sameConstHeads a b then
                  CL_defeqSpine_PairM r env depth a b
                else
                  CL_PairM_pure F)
               (\(r1:bool).
                  if r1 then
                    CL_PairM_pure CL_DeltaStep_eq
                  else
                    case (CL_unfoldDefinition env a, CL_unfoldDefinition env b) of
                      (SOME (a2:CL_Expr), SOME (b2:CL_Expr)) =>
                          CL_PairM_bind (r.whnfCore T depth a2)
                            (\(a3:CL_Expr).
                               CL_PairM_bind (r.whnfCore T depth b2)
                                 (\(b3:CL_Expr). CL_deltaQuick_PairM mode r depth a3 b3))
                    | (_, _) => CL_PairM_pure CL_DeltaStep_unknown))
End

(* Aux: added instances of ConLeche.lazyDeltaReduction *)
Definition CL_lazyDeltaReduction_PairM_def:
  (CL_lazyDeltaReduction_PairM : CL_CheckMode -> bool -> CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    0
    _
    _ =
    CL_PairM_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop")) /\
  (CL_lazyDeltaReduction_PairM : CL_CheckMode -> bool -> CL_CoreFns_PairM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_LazyRes) CL_Except # (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (SUC (n:num))
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (CL_defeqOffset_PairM r depth a b)
      (\(r1:bool option).
         case r1 of
           SOME (v:bool) => CL_PairM_pure (CL_LazyRes_verdict v)
         | NONE =>
               CL_PairM_bind
                 (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
                    CL_reduceNat_PairM r env depth a
                  else
                    CL_PairM_pure NONE)
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (a2:CL_Expr) =>
                          CL_PairM_bind (r.defeq depth a2 b)
                            (\(v:bool). CL_PairM_pure (CL_LazyRes_verdict v))
                    | NONE =>
                          CL_PairM_bind
                            (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
                               CL_reduceNat_PairM r env depth b
                             else
                               CL_PairM_pure NONE)
                            (\(r3:CL_Expr option).
                               case r3 of
                                 SOME (b2:CL_Expr) =>
                                     CL_PairM_bind (r.defeq depth a b2)
                                       (\(v:bool). CL_PairM_pure (CL_LazyRes_verdict v))
                               | NONE =>
                                     CL_PairM_bind (CL_lazyDeltaStep_PairM mode r env depth a b)
                                       (\(r4:CL_DeltaStep).
                                          case r4 of
                                            CL_DeltaStep_cont a' b' =>
                                                CL_lazyDeltaReduction_PairM mode eager r env depth n a' b'
                                          | CL_DeltaStep_eq => CL_PairM_pure (CL_LazyRes_verdict T)
                                          | CL_DeltaStep_diff => CL_PairM_pure (CL_LazyRes_verdict F)
                                          | CL_DeltaStep_unknown => CL_PairM_pure (CL_LazyRes_unknown a b)))))
End

(* Aux: added instances of ConLeche.lazyDeltaProjReduction *)
Definition CL_lazyDeltaProjReduction_PairM_def:
  (CL_lazyDeltaProjReduction_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    0
    _
    _ =
    CL_PairM_throw (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop")) /\
  (CL_lazyDeltaProjReduction_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    (SUC (n:num))
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (CL_lazyDeltaStep_PairM mode r env depth a b)
      (\(r1:CL_DeltaStep).
         case r1 of
           CL_DeltaStep_cont a' b' => CL_lazyDeltaProjReduction_PairM mode r env depth sn i n a' b'
         | CL_DeltaStep_eq => CL_PairM_pure T
         | CL_DeltaStep_diff =>
               CL_PairM_bind (CL_reduceProjCore_PairM mode r env depth sn i a)
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (x:CL_Expr) =>
                          CL_PairM_bind (CL_reduceProjCore_PairM mode r env depth sn i b)
                            (\(r3:CL_Expr option).
                               case r3 of SOME (y:CL_Expr) => r.defeq depth x y | NONE => r.defeq depth a b)
                    | NONE => r.defeq depth a b)
         | CL_DeltaStep_unknown =>
               CL_PairM_bind (CL_reduceProjCore_PairM mode r env depth sn i a)
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (x:CL_Expr) =>
                          CL_PairM_bind (CL_reduceProjCore_PairM mode r env depth sn i b)
                            (\(r3:CL_Expr option).
                               case r3 of SOME (y:CL_Expr) => r.defeq depth x y | NONE => r.defeq depth a b)
                    | NONE => r.defeq depth a b))
End

(* Aux: added instances of ConLeche.defeqProjPair *)
Definition CL_defeqProjPair_PairM_def:
  (CL_defeqProjPair_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj s1 i1 e1)
    (CL_Expr_proj s2 i2 e2) =
    (if s1 = s2 /\ i1 = i2 then
       CL_lazyDeltaProjReduction_PairM mode r env depth s1 i1 CL_defeqLoopFuel e1 e2
     else
       CL_PairM_pure F) /\
  (CL_defeqProjPair_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_PairM_pure F
End

(* Aux: added instances of ConLeche.defeqStuck *)
Definition CL_defeqStuck_PairM_def:
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit l)
    (CL_Expr_app f x) =
    (case (l, f) of
       (CL_Literal_strVal st, CL_Expr_const cO usO) =>
           (if cO = CL_stringOfListName /\ usO = [] /\ CL_strLitStored env then
              r.defeq depth (CL_strLitToConstructor st) (CL_Expr_app (CL_Expr_const cO usO) x)
            else
              CL_stuckIrrel_PairM r env depth (CL_Expr_lit (CL_Literal_strVal st))
                (CL_Expr_app (CL_Expr_const cO usO) x))
     | (_, _) => CL_stuckIrrel_PairM r env depth (CL_Expr_lit l) (CL_Expr_app f x)) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f x)
    (CL_Expr_lit l) =
    (case (l, f) of
       (CL_Literal_strVal st, CL_Expr_const cO usO) =>
           (if cO = CL_stringOfListName /\ usO = [] /\ CL_strLitStored env then
              r.defeq depth (CL_Expr_app (CL_Expr_const cO usO) x) (CL_strLitToConstructor st)
            else
              CL_stuckIrrel_PairM r env depth (CL_Expr_app (CL_Expr_const cO usO) x)
                (CL_Expr_lit (CL_Literal_strVal st)))
     | (_, _) => CL_stuckIrrel_PairM r env depth (CL_Expr_app f x) (CL_Expr_lit l)) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar i ty1)
    (CL_Expr_fvar j ty2) =
    (if i = j then
       CL_PairM_pure T
     else
       CL_stuckIrrel_PairM r env depth (CL_Expr_fvar i ty1) (CL_Expr_fvar j ty2)) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us)
    (CL_Expr_const n' us') =
    (if n = n' then
       CL_PairM_bind (CL_liftFueled_PairM (CL_Str "level comparison") (CL_Level_isEquivList us us'))
         (\(r1:bool).
            if r1 then
              CL_PairM_pure T
            else
              CL_stuckIrrel_PairM r env depth (CL_Expr_const n us) (CL_Expr_const n' us'))
     else
       CL_stuckIrrel_PairM r env depth (CL_Expr_const n us) (CL_Expr_const n' us')) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f1 a1)
    (CL_Expr_app f2 a2) =
    (if LENGTH (CL_Expr_getAppArgs (CL_Expr_app f1 a1)) = LENGTH (CL_Expr_getAppArgs (CL_Expr_app f2 a2)) then
       CL_PairM_bind
         (r.defeq depth (CL_Expr_getAppFn (CL_Expr_app f1 a1)) (CL_Expr_getAppFn (CL_Expr_app f2 a2)))
         (\(r1:bool).
            if r1 then
              CL_PairM_bind
                (CL_defEqList_PairM r env depth (CL_Expr_getAppArgs (CL_Expr_app f1 a1))
                   (CL_Expr_getAppArgs (CL_Expr_app f2 a2)))
                (\(r2:bool).
                   if r2 then
                     CL_PairM_pure T
                   else
                     CL_stuckIrrel_PairM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
            else
              CL_stuckIrrel_PairM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
     else
       CL_stuckIrrel_PairM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2)) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty1 body1)
    (b2:CL_Expr) =
    CL_PairM_bind (CL_etaCert_PairM mode r env depth ty1 body1 b2)
      (\(r1:bool).
         if r1 then CL_PairM_pure T else CL_stuckIrrel_PairM r env depth (CL_Expr_lam ty1 body1) b2) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a1:CL_Expr)
    (CL_Expr_lam ty2 body2) =
    CL_PairM_bind (CL_etaCert_PairM mode r env depth ty2 body2 a1)
      (\(r1:bool).
         if r1 then CL_PairM_pure T else CL_stuckIrrel_PairM r env depth a1 (CL_Expr_lam ty2 body2)) /\
  (CL_defeqStuck_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (e1:CL_Expr)
    (e2:CL_Expr) =
    CL_stuckIrrel_PairM r env depth e1 e2
End

(* Aux: added instances of ConLeche.defeqLazy *)
Definition CL_defeqLazy_PairM_def:
  (CL_defeqLazy_PairM : CL_CheckMode -> bool -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_PairM_bind (CL_quickDefEq_PairM mode r depth a b)
      (\(r1:bool option).
         case r1 of
           SOME (v:bool) => CL_PairM_pure v
         | NONE =>
               CL_PairM_bind (CL_propIrrel_PairM r env depth a b)
                 (\(r2:bool).
                    if r2 then
                      CL_PairM_pure T
                    else
                      CL_PairM_bind (r.whnfCore T depth a)
                        (\(a':CL_Expr).
                           CL_PairM_bind (r.whnfCore T depth b)
                             (\(b':CL_Expr).
                                CL_PairM_bind (CL_quickDefEq_PairM mode r depth a' b')
                                  (\(r3:bool option).
                                     case r3 of
                                       SOME (v:bool) => CL_PairM_pure v
                                     | NONE =>
                                           CL_PairM_bind
                                             (CL_lazyDeltaReduction_PairM mode eager r env depth
                                                CL_defeqLoopFuel
                                                a'
                                                b')
                                             (\(r4:CL_LazyRes).
                                                case r4 of
                                                  CL_LazyRes_verdict v => CL_PairM_pure v
                                                | CL_LazyRes_unknown a1 b1 =>
                                                      CL_PairM_bind
                                                        (CL_defeqProjPair_PairM mode r env depth a1 b1)
                                                        (\(r5:bool).
                                                           if r5 then
                                                             CL_PairM_pure T
                                                           else if ~CL_Expr_headIsProj a1 /\
                                                              ~CL_Expr_headIsProj b1 then
                                                             CL_defeqStuck_PairM mode r env depth a1 b1
                                                           else
                                                             CL_PairM_bind (r.whnfCore F depth a1)
                                                               (\(a2:CL_Expr).
                                                                  CL_PairM_bind (r.whnfCore F depth b1)
                                                                    (\(b2:CL_Expr).
                                                                       if a2 = a1 /\ b2 = b1 then
                                                                         CL_defeqStuck_PairM mode r env
                                                                           depth
                                                                           a1
                                                                           b1
                                                                       else
                                                                         r.defeq depth a2 b2)))))))))
End

(* Aux: added instances of ConLeche.defeqBody *)
Definition CL_defeqBody_PairM_def:
  (CL_defeqBody_PairM : CL_CheckMode -> bool -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_PairM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_PairM_pure T
    else
      case CL_ctorTargetFor env eager a b of
        SOME (c:CL_Name) =>
            CL_PairM_bind (r.whnf depth a)
              (\(w:CL_Expr).
                 case CL_ctorHeadAgainst env c w of
                   SOME T => CL_defeqLazy_PairM mode eager r env depth w b
                 | SOME F => CL_PairM_pure F
                 | NONE => CL_defeqLazy_PairM mode eager r env depth a b)
      | NONE =>
            (case CL_ctorTargetFor env eager b a of
               SOME (c:CL_Name) =>
                   CL_PairM_bind (r.whnf depth b)
                     (\(w:CL_Expr).
                        case CL_ctorHeadAgainst env c w of
                          SOME T => CL_defeqLazy_PairM mode eager r env depth a w
                        | SOME F => CL_PairM_pure F
                        | NONE => CL_defeqLazy_PairM mode eager r env depth a b)
             | NONE => CL_defeqLazy_PairM mode eager r env depth a b)
End

