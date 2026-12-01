Theory CL3_Kernel_Core_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Core CLT3_Kernel_CoreDefs
  CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Kernel_PropWhen CL_T3TeleS CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3Triple
  CL3_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.CoreFns  Kernel_Core.lean:112 *)
Datatype:
  CL_CoreFns_CheckM = <|
    whnfCore : bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except ;
    whnf : num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except ;
    infer : num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except ;
    defeq : num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except ;
    defeqE : num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except ;
    inferIO : num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except
  |>
End

Datatype:
  CL_CoreFns_CheckCM = <|
    whnfCore : bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    whnf : num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    infer : num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except ;
    defeq : num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except ;
    defeqE : num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except ;
    inferIO : num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except
  |>
End

Datatype:
  CL_CoreFns_FueledM = <|
    whnfCore : bool -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except ;
    whnf : num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except ;
    infer : num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except ;
    defeq : num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except ;
    defeqE : num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except ;
    inferIO : num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except
  |>
End

(* Lean: ConLeche.CoreFns.ioView  Kernel_Core.lean:138 *)
Definition CL_CoreFns_ioView_CheckM_def:
  (CL_CoreFns_ioView_CheckM : CL_CoreFns_CheckM -> CL_CoreFns_CheckM) (r:CL_CoreFns_CheckM) =
    <| whnfCore := r.whnfCore ;
       whnf := r.whnf ;
       infer := r.inferIO ;
       defeq := r.defeq ;
       defeqE := r.defeqE ;
       inferIO := r.inferIO |>
End

Definition CL_CoreFns_ioView_FueledM_def:
  (CL_CoreFns_ioView_FueledM : CL_CoreFns_FueledM -> CL_CoreFns_FueledM) (r:CL_CoreFns_FueledM) =
    <| whnfCore := r.whnfCore ;
       whnf := r.whnf ;
       infer := r.inferIO ;
       defeq := r.defeq ;
       defeqE := r.defeqE ;
       inferIO := r.inferIO |>
End

(* Lean: ConLeche.reduceNat  Kernel_Core.lean:168 *)
Definition CL_reduceNat_CheckM_def:
  (CL_reduceNat_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app (CL_Expr_const c []) a) =
    (if c = CL_natSuccName /\ CL_natLitStored env then
       CL_Except_bind (r.whnf depth a) (\(r1:CL_Expr).
       case CL_rawNatLitQ r1 of
         SOME (n:num) => CL_Except_ok (SOME (CL_Expr_lit (CL_Literal_natVal (n + 1))))
       | NONE => CL_Except_ok NONE)
     else
       CL_Except_ok NONE) /\
  (CL_reduceNat_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_CheckM)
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
       CL_Except_bind (r.whnf depth a) (\(r1:CL_Expr).
       case CL_rawNatLitQ r1 of
         SOME (n1:num) =>
             CL_Except_bind (r.whnf depth b) (\(r2:CL_Expr).
             case CL_rawNatLitQ r2 of
               SOME (n2:num) => CL_Except_ok (CL_natOpResult c n1 n2)
             | NONE => CL_Except_ok NONE)
       | NONE => CL_Except_ok NONE)
     else
       CL_Except_ok NONE) /\
  (CL_reduceNat_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    _ =
    CL_Except_ok NONE
End

Definition CL_reduceNat_FueledM_def:
  (CL_reduceNat_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app (CL_Expr_const c []) a) =
    (if c = CL_natSuccName /\ CL_natLitStored env then
       CL_FueledM_bind (r.whnf depth a)
         (\(r1:CL_Expr).
            case CL_rawNatLitQ r1 of
              SOME (n:num) => CL_FueledM_pure (SOME (CL_Expr_lit (CL_Literal_natVal (n + 1))))
            | NONE => CL_FueledM_pure NONE)
     else
       CL_FueledM_pure NONE) /\
  (CL_reduceNat_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_FueledM)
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
       CL_FueledM_bind (r.whnf depth a)
         (\(r1:CL_Expr).
            case CL_rawNatLitQ r1 of
              SOME (n1:num) =>
                  CL_FueledM_bind (r.whnf depth b)
                    (\(r2:CL_Expr).
                       case CL_rawNatLitQ r2 of
                         SOME (n2:num) => CL_FueledM_pure (CL_natOpResult c n1 n2)
                       | NONE => CL_FueledM_pure NONE)
            | NONE => CL_FueledM_pure NONE)
     else
       CL_FueledM_pure NONE) /\
  (CL_reduceNat_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    _ =
    CL_FueledM_pure NONE
End

(* Lean: ConLeche.iotaCertsFull  Kernel_Core.lean:212 *)
Definition CL_iotaCertsFull_CheckM_def:
  (CL_iotaCertsFull_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    _
    [] =
    CL_Except_ok T /\
  (CL_iotaCertsFull_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body)
    ((arg:CL_Expr) :: (rest:CL_Expr list)) =
    CL_Except_bind (r.infer depth arg) (\(ta:CL_Expr).
    CL_Except_bind (r.defeq depth ta ty) (\(r1:bool).
    if r1 then
      CL_iotaCertsFull_CheckM r env depth (CL_Expr_instantiate1 body arg 0) rest
    else
      CL_Except_ok F)) /\
  (CL_iotaCertsFull_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    _
    (_ :: _) =
    CL_Except_ok F
End

Definition CL_iotaCertsFull_FueledM_def:
  (CL_iotaCertsFull_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    _
    [] =
    CL_FueledM_pure T /\
  (CL_iotaCertsFull_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body)
    ((arg:CL_Expr) :: (rest:CL_Expr list)) =
    CL_FueledM_bind (r.infer depth arg)
      (\(ta:CL_Expr).
         CL_FueledM_bind (r.defeq depth ta ty)
           (\(r1:bool).
              if r1 then
                CL_iotaCertsFull_FueledM r env depth (CL_Expr_instantiate1 body arg 0) rest
              else
                CL_FueledM_pure F)) /\
  (CL_iotaCertsFull_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    _
    (_ :: _) =
    CL_FueledM_pure F
End

(* Lean: ConLeche.defEqList  Kernel_Core.lean:229 *)
Definition CL_defEqList_CheckM_def:
  (CL_defEqList_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    []
    [] =
    CL_Except_ok T /\
  (CL_defEqList_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    CL_Except_bind (r.defeq depth a b) (\(r1:bool).
    if r1 then CL_defEqList_CheckM r env depth ass bs else CL_Except_ok F) /\
  (CL_defEqList_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_Except_ok F
End

Definition CL_defEqList_CheckCM_def:
  (CL_defEqList_CheckCM : CL_CoreFns_CheckCM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
    (env:CL_Env)
    (depth:num)
    []
    [] =
    CL_StateT_pure T /\
  (CL_defEqList_CheckCM : CL_CoreFns_CheckCM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
    (env:CL_Env)
    (depth:num)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    CL_StateT_bind (r.defeq depth a b) (\(r1:bool).
    if r1 then CL_defEqList_CheckCM r env depth ass bs else CL_StateT_pure F) /\
  (CL_defEqList_CheckCM : CL_CoreFns_CheckCM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_StateT_pure F
End

Definition CL_defEqList_FueledM_def:
  (CL_defEqList_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    []
    [] =
    CL_FueledM_pure T /\
  (CL_defEqList_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    ((a:CL_Expr) :: (ass:CL_Expr list))
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    CL_FueledM_bind (r.defeq depth a b)
      (\(r1:bool). if r1 then CL_defEqList_FueledM r env depth ass bs else CL_FueledM_pure F) /\
  (CL_defEqList_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.iotaIndexOk  Kernel_Core.lean:240 *)
Definition CL_iotaIndexOk_CheckM_def:
  (CL_iotaIndexOk_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (mI:num)
    (rP:num)
    (cnP:num)
    (tyCtor:CL_Expr)
    (margs:CL_Expr list)
    (idx:CL_Expr list) =
    if mI = rP then
      CL_Except_ok T
    else
      case CL_piResidual tyCtor margs of
        SOME (residual:CL_Expr) =>
            CL_defEqList_CheckM r env depth (DROP cnP (CL_Expr_getAppArgs residual)) idx
      | NONE => CL_Except_ok F
End

Definition CL_iotaIndexOk_FueledM_def:
  (CL_iotaIndexOk_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (mI:num)
    (rP:num)
    (cnP:num)
    (tyCtor:CL_Expr)
    (margs:CL_Expr list)
    (idx:CL_Expr list) =
    if mI = rP then
      CL_FueledM_pure T
    else
      case CL_piResidual tyCtor margs of
        SOME (residual:CL_Expr) =>
            CL_defEqList_FueledM r env depth (DROP cnP (CL_Expr_getAppArgs residual)) idx
      | NONE => CL_FueledM_pure F
End

(* Lean: ConLeche.proofIrrel  Kernel_Core.lean:256 *)
Definition CL_proofIrrel_CheckM_def:
  (CL_proofIrrel_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (r.inferIO depth a) (\(ta:CL_Expr).
    CL_Except_bind (r.inferIO depth ta) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(r2:CL_Expr).
    case r2 of
      CL_Expr_sort uT =>
          CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv uT CL_Level_zero)) (\(okA:bool).
          CL_Except_bind (r.inferIO depth b) (\(tb:CL_Expr).
          CL_Except_bind (r.inferIO depth tb) (\(r3:CL_Expr).
          CL_Except_bind (r.whnf depth r3) (\(r4:CL_Expr).
          case r4 of
            CL_Expr_sort vT =>
                CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv vT CL_Level_zero)) (\(okB:bool).
                CL_Except_ok (okA /\ okB))
          | _ => CL_Except_ok F))))
    | _ => CL_Except_ok F)))
End

Definition CL_proofIrrel_FueledM_def:
  (CL_proofIrrel_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (r.inferIO depth a)
      (\(ta:CL_Expr).
         CL_FueledM_bind (r.inferIO depth ta)
           (\(r1:CL_Expr).
              CL_FueledM_bind (r.whnf depth r1)
                (\(r2:CL_Expr).
                   case r2 of
                     CL_Expr_sort uT =>
                         CL_FueledM_bind
                           (CL_liftFueled_FueledM (CL_Str "level comparison")
                              (CL_Level_isEquiv uT CL_Level_zero))
                           (\(okA:bool).
                              CL_FueledM_bind (r.inferIO depth b)
                                (\(tb:CL_Expr).
                                   CL_FueledM_bind (r.inferIO depth tb)
                                     (\(r3:CL_Expr).
                                        CL_FueledM_bind (r.whnf depth r3)
                                          (\(r4:CL_Expr).
                                             case r4 of
                                               CL_Expr_sort vT =>
                                                   CL_FueledM_bind
                                                     (CL_liftFueled_FueledM (CL_Str "level comparison")
                                                        (CL_Level_isEquiv vT CL_Level_zero))
                                                     (\(okB:bool). CL_FueledM_pure (okA /\ okB))
                                             | _ => CL_FueledM_pure F))))
                   | _ => CL_FueledM_pure F)))
End

(* Lean: ConLeche.propIrrel  Kernel_Core.lean:280 *)
Definition CL_propIrrel_CheckM_def:
  (CL_propIrrel_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_notProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a \/
       CL_notProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b then
      CL_Except_ok F
    else if CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a /\
       CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b then
      CL_Except_ok T
    else
      CL_Except_bind (r.inferIO depth a) (\(ta:CL_Expr).
      CL_Except_bind (r.inferIO depth ta) (\(r1:CL_Expr).
      CL_Except_bind (r.whnf depth r1) (\(r2:CL_Expr).
      case r2 of
        CL_Expr_sort uT =>
            CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv uT CL_Level_zero)) (\(okA:bool).
            CL_Except_bind (r.inferIO depth b) (\(tb:CL_Expr).
            CL_Except_bind (r.inferIO depth tb) (\(r3:CL_Expr).
            CL_Except_bind (r.whnf depth r3) (\(r4:CL_Expr).
            case r4 of
              CL_Expr_sort vT =>
                  CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv vT CL_Level_zero)) (\(okB:bool).
                  CL_Except_ok (okA /\ okB))
            | _ => CL_Except_ok F))))
      | _ => CL_Except_ok F)))
End

Definition CL_propIrrel_FueledM_def:
  (CL_propIrrel_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_notProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a \/
       CL_notProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b then
      CL_FueledM_pure F
    else if CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a /\
       CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b then
      CL_FueledM_pure T
    else
      CL_FueledM_bind (r.inferIO depth a)
        (\(ta:CL_Expr).
           CL_FueledM_bind (r.inferIO depth ta)
             (\(r1:CL_Expr).
                CL_FueledM_bind (r.whnf depth r1)
                  (\(r2:CL_Expr).
                     case r2 of
                       CL_Expr_sort uT =>
                           CL_FueledM_bind
                             (CL_liftFueled_FueledM (CL_Str "level comparison")
                                (CL_Level_isEquiv uT CL_Level_zero))
                             (\(okA:bool).
                                CL_FueledM_bind (r.inferIO depth b)
                                  (\(tb:CL_Expr).
                                     CL_FueledM_bind (r.inferIO depth tb)
                                       (\(r3:CL_Expr).
                                          CL_FueledM_bind (r.whnf depth r3)
                                            (\(r4:CL_Expr).
                                               case r4 of
                                                 CL_Expr_sort vT =>
                                                     CL_FueledM_bind
                                                       (CL_liftFueled_FueledM (CL_Str "level comparison")
                                                          (CL_Level_isEquiv vT CL_Level_zero))
                                                       (\(okB:bool). CL_FueledM_pure (okA /\ okB))
                                               | _ => CL_FueledM_pure F))))
                     | _ => CL_FueledM_pure F)))
End

(* Lean: ConLeche.structEtaCertWith  Kernel_Core.lean:324 *)
Definition CL_structEtaCertWith_CheckM_def:
  (CL_structEtaCertWith_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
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
                                           CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison")
                                                (CL_Level_isEquivList us us')) (\(r1:bool).
                                           if r1 then
                                             CL_Except_bind (CL_defEqList_CheckM r env depth
                                                  (TAKE tbl.numParams (CL_Expr_getAppArgs a))
                                                  (CL_Expr_getAppArgs wtb)) (\(r2:bool).
                                             if r2 then
                                               CL_defEqList_CheckM r env depth
                                                 (DROP tbl.numParams (CL_Expr_getAppArgs a))
                                                 (CL_etaProjs TT b tbl.numFields)
                                             else
                                               CL_Except_ok F)
                                           else
                                             CL_Except_ok F)
                                         else
                                           CL_Except_ok F)
                                  | NONE => CL_Except_ok F)
                           | _ => CL_Except_ok F)
                    | _ => CL_Except_ok F
                  else
                    CL_Except_ok F)
           | _ => CL_Except_ok F)
    | _ => CL_Except_ok F
End

Definition CL_structEtaCertWith_CheckCM_def:
  (CL_structEtaCertWith_CheckCM : CL_CoreFns_CheckCM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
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
                                           CL_StateT_bind (CL_liftFueled (CL_Str "level comparison")
                                                (CL_Level_isEquivList us us')) (\(r1:bool).
                                           if r1 then
                                             CL_StateT_bind (CL_defEqList_CheckCM r env depth
                                                  (TAKE tbl.numParams (CL_Expr_getAppArgs a))
                                                  (CL_Expr_getAppArgs wtb)) (\(r2:bool).
                                             if r2 then
                                               CL_defEqList_CheckCM r env depth
                                                 (DROP tbl.numParams (CL_Expr_getAppArgs a))
                                                 (CL_etaProjs TT b tbl.numFields)
                                             else
                                               CL_StateT_pure F)
                                           else
                                             CL_StateT_pure F)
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

Definition CL_structEtaCertWith_FueledM_def:
  (CL_structEtaCertWith_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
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
                                           CL_FueledM_bind
                                             (CL_liftFueled_FueledM (CL_Str "level comparison")
                                                (CL_Level_isEquivList us us'))
                                             (\(r1:bool).
                                                if r1 then
                                                  CL_FueledM_bind
                                                    (CL_defEqList_FueledM r env depth
                                                       (TAKE tbl.numParams (CL_Expr_getAppArgs a))
                                                       (CL_Expr_getAppArgs wtb))
                                                    (\(r2:bool).
                                                       if r2 then
                                                         CL_defEqList_FueledM r env depth
                                                           (DROP tbl.numParams (CL_Expr_getAppArgs a))
                                                           (CL_etaProjs TT b tbl.numFields)
                                                       else
                                                         CL_FueledM_pure F)
                                                else
                                                  CL_FueledM_pure F)
                                         else
                                           CL_FueledM_pure F)
                                  | NONE => CL_FueledM_pure F)
                           | _ => CL_FueledM_pure F)
                    | _ => CL_FueledM_pure F
                  else
                    CL_FueledM_pure F)
           | _ => CL_FueledM_pure F)
    | _ => CL_FueledM_pure F
End

(* Lean: ConLeche.structEtaFull  Kernel_Core.lean:366 *)
Definition CL_structEtaFull_CheckM_def:
  (CL_structEtaFull_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_etaCtorShape env a then
      CL_Except_bind (r.inferIO depth b) (\(tb:CL_Expr).
      CL_Except_bind (r.whnf depth tb) (\(wtb:CL_Expr). CL_structEtaCertWith_CheckM r env depth a b wtb))
    else
      CL_Except_ok F
End

Definition CL_structEtaFull_FueledM_def:
  (CL_structEtaFull_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_etaCtorShape env a then
      CL_FueledM_bind (r.inferIO depth b)
        (\(tb:CL_Expr).
           CL_FueledM_bind (r.whnf depth tb)
             (\(wtb:CL_Expr). CL_structEtaCertWith_FueledM r env depth a b wtb))
    else
      CL_FueledM_pure F
End

(* Lean: ConLeche.structEtaExpand  Kernel_Core.lean:389 *)
Definition CL_structEtaExpand_CheckM_def:
  (CL_structEtaExpand_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    0
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    _ =
    CL_structEtaFull_CheckM r env depth a b /\
  (CL_structEtaExpand_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (SUC (k:num))
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_Expr_forallE dom body) =
    CL_structEtaExpand_CheckM r env k (depth + 1) (CL_Expr_app a (CL_Expr_fvar depth dom))
      (CL_Expr_app b (CL_Expr_fvar depth dom))
      (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0) /\
  (CL_structEtaExpand_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (SUC _)
    _
    _
    _
    _ =
    CL_Except_ok F
End

Definition CL_structEtaExpand_FueledM_def:
  (CL_structEtaExpand_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    0
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    _ =
    CL_structEtaFull_FueledM r env depth a b /\
  (CL_structEtaExpand_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (SUC (k:num))
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr)
    (CL_Expr_forallE dom body) =
    CL_structEtaExpand_FueledM r env k (depth + 1) (CL_Expr_app a (CL_Expr_fvar depth dom))
      (CL_Expr_app b (CL_Expr_fvar depth dom))
      (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0) /\
  (CL_structEtaExpand_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (SUC _)
    _
    _
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.structEtaCert  Kernel_Core.lean:403 *)
Definition CL_structEtaCert_CheckM_def:
  (CL_structEtaCert_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_etaCtorShape env a then
      CL_structEtaFull_CheckM r env depth a b
    else
      case CL_etaCtorPartial env a of
        SOME (k:num) =>
            (if ~CL_Expr_ioNeutral b then
               CL_Except_ok F
             else
               CL_Except_bind (r.inferIO depth a) (\(ta:CL_Expr).
               CL_Except_bind (r.inferIO depth b) (\(tb:CL_Expr).
               CL_Except_bind (r.defeq depth tb ta) (\(r1:bool).
               if r1 then CL_structEtaExpand_CheckM r env k depth a b ta else CL_Except_ok F))))
      | NONE => CL_Except_ok F
End

Definition CL_structEtaCert_FueledM_def:
  (CL_structEtaCert_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_etaCtorShape env a then
      CL_structEtaFull_FueledM r env depth a b
    else
      case CL_etaCtorPartial env a of
        SOME (k:num) =>
            (if ~CL_Expr_ioNeutral b then
               CL_FueledM_pure F
             else
               CL_FueledM_bind (r.inferIO depth a)
                 (\(ta:CL_Expr).
                    CL_FueledM_bind (r.inferIO depth b)
                      (\(tb:CL_Expr).
                         CL_FueledM_bind (r.defeq depth tb ta)
                           (\(r1:bool).
                              if r1 then
                                CL_structEtaExpand_FueledM r env k depth a b ta
                              else
                                CL_FueledM_pure F))))
      | NONE => CL_FueledM_pure F
End

(* Lean: ConLeche.isPropType  Kernel_Core.lean:423 *)
Definition CL_isPropType_CheckM_def:
  (CL_isPropType_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (TT:CL_Expr) =
    CL_Except_bind (r.inferIO depth TT) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(r2:CL_Expr).
    case r2 of
      CL_Expr_sort u => CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)
    | _ => CL_Except_ok F))
End

Definition CL_isPropType_CheckCM_def:
  (CL_isPropType_CheckCM : CL_CoreFns_CheckCM -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
    (depth:num)
    (TT:CL_Expr) =
    CL_StateT_bind (r.inferIO depth TT) (\(r1:CL_Expr).
    CL_StateT_bind (r.whnf depth r1) (\(r2:CL_Expr).
    case r2 of
      CL_Expr_sort u => CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)
    | _ => CL_StateT_pure F))
End

Definition CL_isPropType_FueledM_def:
  (CL_isPropType_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (TT:CL_Expr) =
    CL_FueledM_bind (r.inferIO depth TT)
      (\(r1:CL_Expr).
         CL_FueledM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort u =>
                    CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)
              | _ => CL_FueledM_pure F))
End

(* Lean: ConLeche.unitLikeFields  Kernel_Core.lean:430 *)
Definition CL_unitLikeFields_CheckM_def:
  (CL_unitLikeFields_CheckM : CL_CoreFns_CheckM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    0
    _
    _ =
    CL_Except_ok T /\
  (CL_unitLikeFields_CheckM : CL_CoreFns_CheckM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (SUC (n:num))
    (depth:num)
    (CL_Expr_forallE dom body) =
    CL_Except_bind (CL_isPropType_CheckM r depth dom) (\(r1:bool).
    if r1 then
      CL_unitLikeFields_CheckM r ul n (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
    else
      CL_Except_bind (ul depth dom) (\(r2:bool).
      if r2 then
        CL_unitLikeFields_CheckM r ul n (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
      else
        CL_Except_ok F)) /\
  (CL_unitLikeFields_CheckM : CL_CoreFns_CheckM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (SUC _)
    _
    _ =
    CL_Except_ok F
End

Definition CL_unitLikeFields_FueledM_def:
  (CL_unitLikeFields_FueledM : CL_CoreFns_FueledM -> (num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (ul:num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    0
    _
    _ =
    CL_FueledM_pure T /\
  (CL_unitLikeFields_FueledM : CL_CoreFns_FueledM -> (num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (ul:num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (SUC (n:num))
    (depth:num)
    (CL_Expr_forallE dom body) =
    CL_FueledM_bind (CL_isPropType_FueledM r depth dom)
      (\(r1:bool).
         if r1 then
           CL_unitLikeFields_FueledM r ul n (depth + 1)
             (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
         else
           CL_FueledM_bind (ul depth dom)
             (\(r2:bool).
                if r2 then
                  CL_unitLikeFields_FueledM r ul n (depth + 1)
                    (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
                else
                  CL_FueledM_pure F)) /\
  (CL_unitLikeFields_FueledM : CL_CoreFns_FueledM -> (num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except) -> num -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (ul:num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (SUC _)
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.unitLikeStruct  Kernel_Core.lean:452 *)
Definition CL_unitLikeStruct_CheckM_def:
  (CL_unitLikeStruct_CheckM : CL_CoreFns_CheckM -> (num -> CL_Expr -> (CL_CheckError, bool) CL_Except) -> CL_Env -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (ul:num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (env:CL_Env)
    (depth:num)
    (w:CL_Expr) =
    case CL_unitLikeShape env w of
      SOME ((tele:CL_Expr), (n:num)) => CL_unitLikeFields_CheckM r ul n depth tele
    | NONE => CL_Except_ok F
End

Definition CL_unitLikeStruct_FueledM_def:
  (CL_unitLikeStruct_FueledM : CL_CoreFns_FueledM -> (num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except) -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (ul:num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (env:CL_Env)
    (depth:num)
    (w:CL_Expr) =
    case CL_unitLikeShape env w of
      SOME ((tele:CL_Expr), (n:num)) => CL_unitLikeFields_FueledM r ul n depth tele
    | NONE => CL_FueledM_pure F
End

(* Lean: ConLeche.unitLikeLoop  Kernel_Core.lean:464 *)
Definition CL_unitLikeLoop_CheckM_def:
  (CL_unitLikeLoop_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    0
    _
    _ =
    CL_Except_ok F /\
  (CL_unitLikeLoop_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (SUC (fuel:num))
    (depth:num)
    (TT:CL_Expr) =
    CL_Except_bind (r.whnf depth TT) (\(w:CL_Expr).
    case w of
      CL_Expr_forallE dom body =>
          CL_unitLikeLoop_CheckM r env fuel (depth + 1)
            (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
    | _ => CL_unitLikeStruct_CheckM r (CL_unitLikeLoop_CheckM r env fuel) env depth w)
End

Definition CL_unitLikeLoop_FueledM_def:
  (CL_unitLikeLoop_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    0
    _
    _ =
    CL_FueledM_pure F /\
  (CL_unitLikeLoop_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (SUC (fuel:num))
    (depth:num)
    (TT:CL_Expr) =
    CL_FueledM_bind (r.whnf depth TT)
      (\(w:CL_Expr).
         case w of
           CL_Expr_forallE dom body =>
               CL_unitLikeLoop_FueledM r env fuel (depth + 1)
                 (CL_Expr_instantiate1 body (CL_Expr_fvar depth dom) 0)
         | _ => CL_unitLikeStruct_FueledM r (CL_unitLikeLoop_FueledM r env fuel) env depth w)
End

(* Lean: ConLeche.structUnitCert  Kernel_Core.lean:478 *)
Definition CL_structUnitCert_CheckM_def:
  (CL_structUnitCert_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (r.inferIO depth a) (\(ta:CL_Expr).
    CL_Except_bind (r.whnf depth ta) (\(wta:CL_Expr).
    if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
      CL_Except_ok F
    else
      CL_Except_bind (CL_unitLikeLoop_CheckM r env CL_unitLikeFuel depth wta) (\(r1:bool).
      if r1 then
        CL_Except_bind (r.inferIO depth b) (\(tb:CL_Expr).
        CL_Except_bind (r.whnf depth tb) (\(wtb:CL_Expr).
        if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then CL_Except_ok F else r.defeq depth wta wtb))
      else
        CL_Except_ok F)))
End

Definition CL_structUnitCert_FueledM_def:
  (CL_structUnitCert_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (r.inferIO depth a)
      (\(ta:CL_Expr).
         CL_FueledM_bind (r.whnf depth ta)
           (\(wta:CL_Expr).
              if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
                CL_FueledM_pure F
              else
                CL_FueledM_bind (CL_unitLikeLoop_FueledM r env CL_unitLikeFuel depth wta)
                  (\(r1:bool).
                     if r1 then
                       CL_FueledM_bind (r.inferIO depth b)
                         (\(tb:CL_Expr).
                            CL_FueledM_bind (r.whnf depth tb)
                              (\(wtb:CL_Expr).
                                 if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then
                                   CL_FueledM_pure F
                                 else
                                   r.defeq depth wta wtb))
                     else
                       CL_FueledM_pure F)))
End

(* Lean: ConLeche.etaCert  Kernel_Core.lean:497 *)
Definition CL_etaCert_CheckM_def:
  (CL_etaCert_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (xenv:CL_Env)
    (depth:num)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (b:CL_Expr) =
    if ~CL_Expr_ioNeutral b then
      CL_Except_ok F
    else
      CL_Except_bind (r.inferIO depth b) (\(tb:CL_Expr).
      CL_Except_bind (r.whnf depth tb) (\(r1:CL_Expr).
      case r1 of
        CL_Expr_forallE ty2 cod2 =>
            CL_Except_bind (r.defeq depth ty2 ty1) (\(r2:bool).
            if r2 then
              CL_Except_bind (r.defeq (depth + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar depth ty1) 0)
                   (CL_Expr_app b (CL_Expr_fvar depth ty1))) (\(r3:bool).
              if r3 then
                let xdo_jp = (\(xr:unit). CL_Except_ok T) in
                if CL_CheckMode_verifiedChecks mode then
                  CL_Except_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar depth ty1) 0)) (\(r4:CL_Expr).
                  CL_Except_bind (r.defeq (depth + 1) r4 (CL_Expr_instantiate1 cod2 (CL_Expr_fvar depth ty1) 0)) (\(r5:bool).
                  if r5 then xdo_jp () else CL_Except_ok F))
                else
                  xdo_jp ()
              else
                CL_Except_ok F)
            else
              CL_Except_ok F)
      | _ => CL_Except_ok F))
End

Definition CL_etaCert_FueledM_def:
  (CL_etaCert_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (xenv:CL_Env)
    (depth:num)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (b:CL_Expr) =
    if ~CL_Expr_ioNeutral b then
      CL_FueledM_pure F
    else
      CL_FueledM_bind (r.inferIO depth b)
        (\(tb:CL_Expr).
           CL_FueledM_bind (r.whnf depth tb)
             (\(r1:CL_Expr).
                case r1 of
                  CL_Expr_forallE ty2 cod2 =>
                      CL_FueledM_bind (r.defeq depth ty2 ty1)
                        (\(r2:bool).
                           if r2 then
                             CL_FueledM_bind
                               (r.defeq (depth + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar depth ty1) 0)
                                  (CL_Expr_app b (CL_Expr_fvar depth ty1)))
                               (\(r3:bool).
                                  if r3 then
                                    let xdo_jp = (\(xr:unit). CL_FueledM_pure T) in
                                    if CL_CheckMode_verifiedChecks mode then
                                      CL_FueledM_bind
                                        (r.infer (depth + 1)
                                           (CL_Expr_instantiate1 body1 (CL_Expr_fvar depth ty1) 0))
                                        (\(r4:CL_Expr).
                                           CL_FueledM_bind
                                             (r.defeq (depth + 1) r4
                                                (CL_Expr_instantiate1 cod2 (CL_Expr_fvar depth ty1) 0))
                                             (\(r5:bool). if r5 then xdo_jp () else CL_FueledM_pure F))
                                    else
                                      xdo_jp ()
                                  else
                                    CL_FueledM_pure F)
                           else
                             CL_FueledM_pure F)
                | _ => CL_FueledM_pure F))
End

(* Lean: ConLeche.stuckIrrel  Kernel_Core.lean:525 *)
Definition CL_stuckIrrel_CheckM_def:
  (CL_stuckIrrel_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (CL_structEtaCert_CheckM r env depth a b) (\(r1:bool).
    if r1 then
      CL_Except_ok T
    else
      CL_Except_bind (CL_structEtaCert_CheckM r env depth b a) (\(r2:bool).
      if r2 then
        CL_Except_ok T
      else
        CL_Except_bind (CL_structUnitCert_CheckM r env depth a b) (\(r3:bool).
        if r3 then CL_Except_ok T else CL_proofIrrel_CheckM r depth a b)))
End

Definition CL_stuckIrrel_FueledM_def:
  (CL_stuckIrrel_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (CL_structEtaCert_FueledM r env depth a b)
      (\(r1:bool).
         if r1 then
           CL_FueledM_pure T
         else
           CL_FueledM_bind (CL_structEtaCert_FueledM r env depth b a)
             (\(r2:bool).
                if r2 then
                  CL_FueledM_pure T
                else
                  CL_FueledM_bind (CL_structUnitCert_FueledM r env depth a b)
                    (\(r3:bool). if r3 then CL_FueledM_pure T else CL_proofIrrel_FueledM r depth a b)))
End

(* Lean: ConLeche.formerSortLoop  Kernel_Core.lean:534 *)
Definition CL_formerSortLoop_CheckM_def:
  (CL_formerSortLoop_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    0
    (e:CL_Expr) =
    CL_Except_bind (wh d e) (\(r:CL_Expr).
    case r of CL_Expr_sort s => CL_Except_ok (SOME s) | _ => CL_Except_ok NONE) /\
  (CL_formerSortLoop_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> num -> num -> CL_Expr -> (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_Except_bind (wh d e) (\(r:CL_Expr).
    case r of
      CL_Expr_forallE dom b =>
          CL_formerSortLoop_CheckM wh (d + 1) n (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
    | _ => CL_Except_ok NONE)
End

Definition CL_formerSortLoop_FueledM_def:
  (CL_formerSortLoop_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> num -> num -> CL_Expr -> num -> (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    0
    (e:CL_Expr) =
    CL_FueledM_bind (wh d e)
      (\(r:CL_Expr). case r of CL_Expr_sort s => CL_FueledM_pure (SOME s) | _ => CL_FueledM_pure NONE) /\
  (CL_formerSortLoop_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> num -> num -> CL_Expr -> num -> (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (d:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_FueledM_bind (wh d e)
      (\(r:CL_Expr).
         case r of
           CL_Expr_forallE dom b =>
               CL_formerSortLoop_FueledM wh (d + 1) n (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
         | _ => CL_FueledM_pure NONE)
End

(* Lean: ConLeche.formerNeverZeroAt  Kernel_Core.lean:547 *)
Definition CL_formerNeverZeroAt_CheckM_def:
  (CL_formerNeverZeroAt_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    case CL_formerResSort cvT.type of
      SOME _ => CL_Except_ok (CL_formerNeverZero cvT us)
    | NONE =>
          CL_Except_bind (CL_formerSortLoop_CheckM wh 0 (caps.nparams + caps.nIdx)
               (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)) (\(r:CL_Level option).
          case r of
            SOME (s:CL_Level) => CL_Except_ok (CL_PropWhen_isNever (CL_Level_zeronessOf s))
          | NONE => CL_Except_ok F)
End

Definition CL_formerNeverZeroAt_FueledM_def:
  (CL_formerNeverZeroAt_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> num -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    case CL_formerResSort cvT.type of
      SOME _ => CL_FueledM_pure (CL_formerNeverZero cvT us)
    | NONE =>
          CL_FueledM_bind
            (CL_formerSortLoop_FueledM wh 0 (caps.nparams + caps.nIdx)
               (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type))
            (\(r:CL_Level option).
               case r of
                 SOME (s:CL_Level) => CL_FueledM_pure (CL_PropWhen_isNever (CL_Level_zeronessOf s))
               | NONE => CL_FueledM_pure F)
End

(* Lean: ConLeche.iotaCase3At  Kernel_Core.lean:562 *)
Definition CL_iotaCase3At_CheckM_def:
  (CL_iotaCase3At_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (isK:bool)
    (induct:CL_Name)
    (us:CL_Level list) =
    if isK then
      CL_Except_ok F
    else
      case CL_ctorFamily findQ induct of
        SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
            (if LENGTH cvT.levelParams = LENGTH us then
               CL_Except_bind (CL_formerNeverZeroAt_CheckM wh cvT caps us) (\(r:bool). CL_Except_ok (~r))
             else
               CL_Except_ok T)
      | NONE => CL_Except_ok T
End

Definition CL_iotaCase3At_FueledM_def:
  (CL_iotaCase3At_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> num -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (isK:bool)
    (induct:CL_Name)
    (us:CL_Level list) =
    if isK then
      CL_FueledM_pure F
    else
      case CL_ctorFamily findQ induct of
        SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
            (if LENGTH cvT.levelParams = LENGTH us then
               CL_FueledM_bind (CL_formerNeverZeroAt_FueledM wh cvT caps us)
                 (\(r:bool). CL_FueledM_pure (~r))
             else
               CL_FueledM_pure T)
      | NONE => CL_FueledM_pure T
End

(* Lean: ConLeche.iotaCaseAt  Kernel_Core.lean:585 *)
Definition CL_iotaCaseAt_CheckM_def:
  (CL_iotaCaseAt_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (isK:bool)
    (induct:CL_Name)
    (us:CL_Level list) =
    if CL_iotaNoCert findQ isK induct (LENGTH us) then
      CL_Except_ok F
    else
      CL_iotaCase3At_CheckM wh findQ isK induct us
End

Definition CL_iotaCaseAt_FueledM_def:
  (CL_iotaCaseAt_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> num -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (isK:bool)
    (induct:CL_Name)
    (us:CL_Level list) =
    if CL_iotaNoCert findQ isK induct (LENGTH us) then
      CL_FueledM_pure F
    else
      CL_iotaCase3At_FueledM wh findQ isK induct us
End

(* Lean: ConLeche.familyNeverZeroAt  Kernel_Core.lean:594 *)
Definition CL_familyNeverZeroAt_CheckM_def:
  (CL_familyNeverZeroAt_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    if caps.neverZero then CL_Except_ok T else CL_formerNeverZeroAt_CheckM wh cvT caps us
End

Definition CL_familyNeverZeroAt_FueledM_def:
  (CL_familyNeverZeroAt_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> num -> (CL_CheckError, bool) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    if caps.neverZero then CL_FueledM_pure T else CL_formerNeverZeroAt_FueledM wh cvT caps us
End

(* Lean: ConLeche.majorToCtor  Kernel_Core.lean:601 *)
Definition CL_majorToCtor_CheckM_def:
  (CL_majorToCtor_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (xrecName:CL_Name)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    if CL_isCtorApp env major then
      CL_Except_ok major
    else
      case rules of
        [(rl:CL_RecRule)] =>
            (case CL_Env_findQ env rl.ctor of
               SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                   (case CL_Env_findQ env TT of
                      SOME (CL_ConstantInfo_indInfo cvT caps) =>
                          (if isK then
                             CL_Except_bind (r.inferIO depth major) (\(r1:CL_Expr).
                             CL_Except_bind (r.whnf depth r1) (\(tmaj:CL_Expr).
                             case CL_Expr_getAppFn tmaj of
                               CL_Expr_const T' ust =>
                                   (if T' = TT /\ LENGTH cvj.levelParams = LENGTH ust then
                                      if cnP <= LENGTH (CL_Expr_getAppArgs tmaj) then
                                        let fab = CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                                (TAKE cnP (CL_Expr_getAppArgs tmaj)) in
                                        if (CL_Expr_wscopedB depth fab /\ CL_Expr_looseBVarsBounded 0 fab) /\
                                           EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves major))
                                             (CL_Expr_fvarLeaves fab) then
                                          CL_Except_bind (r.inferIO depth fab) (\(r2:CL_Expr).
                                          CL_Except_bind (r.defeq depth tmaj r2) (\(r3:bool).
                                          if r3 then
                                            CL_Except_bind (if CL_CheckMode_verifiedChecks mode then
                                                 CL_proofIrrel_CheckM r depth fab major
                                               else
                                                 CL_Except_ok T) (\(r4:bool).
                                            if r4 then CL_Except_ok fab else CL_Except_ok major)
                                          else
                                            CL_Except_ok major))
                                        else
                                          CL_Except_ok major
                                      else
                                        CL_Except_ok major
                                    else
                                      CL_Except_ok major)
                             | _ => CL_Except_ok major))
                           else
                             case CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps of
                               SOME (tbl:CL_ProjTable) =>
                                   CL_Except_bind (r.inferIO depth major) (\(r1:CL_Expr).
                                   CL_Except_bind (r.whnf depth r1) (\(tmaj:CL_Expr).
                                   case CL_Expr_getAppFn tmaj of
                                     CL_Expr_const T' ust =>
                                         (if T' = TT /\
                                             LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
                                             LENGTH ust = LENGTH cvT.levelParams then
                                            CL_Except_bind (CL_familyNeverZeroAt_CheckM r.whnf cvT caps ust) (\(r2:bool).
                                            if r2 then
                                              let fab = CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                                                      (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major
                                                         tbl.numFields) in
                                              if (CL_Expr_wscopedB depth fab /\
                                                  CL_Expr_looseBVarsBounded 0 fab) /\
                                                 EVERY
                                                   (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves major))
                                                   (CL_Expr_fvarLeaves fab) then
                                                CL_Except_ok fab
                                              else
                                                CL_Except_ok major
                                            else
                                              CL_Except_ok major)
                                          else
                                            CL_Except_ok major)
                                   | _ => CL_Except_ok major))
                             | NONE =>
                                   (if TT = CL_andName then
                                      CL_Except_bind (r.inferIO depth major) (\(r1:CL_Expr).
                                      CL_Except_bind (r.whnf depth r1) (\(tmaj:CL_Expr).
                                      case CL_Expr_getAppFn tmaj of
                                        CL_Expr_const T' ust =>
                                            (if T' = TT /\
                                                LENGTH (CL_Expr_getAppArgs tmaj) = cnP /\
                                                LENGTH cvj.levelParams = LENGTH ust /\
                                                CL_andRescueSlots env rl.ctor cnP then
                                               let fab = CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                                       (CL_Expr_getAppArgs tmaj ++
                                                          [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]) in
                                               if (CL_Expr_wscopedB depth fab /\
                                                   CL_Expr_looseBVarsBounded 0 fab) /\
                                                  EVERY
                                                    (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves major))
                                                    (CL_Expr_fvarLeaves fab) then
                                                 CL_Except_bind (r.inferIO depth fab) (\(r2:CL_Expr).
                                                 CL_Except_bind (r.defeq depth tmaj r2) (\(r3:bool).
                                                 if r3 then
                                                   CL_Except_bind (if CL_CheckMode_verifiedChecks mode then
                                                        CL_proofIrrel_CheckM r depth fab major
                                                      else
                                                        CL_Except_ok T) (\(r4:bool).
                                                   if r4 then CL_Except_ok fab else CL_Except_ok major)
                                                 else
                                                   CL_Except_ok major))
                                               else
                                                 CL_Except_ok major
                                             else
                                               CL_Except_ok major)
                                      | _ => CL_Except_ok major))
                                    else
                                      CL_Except_ok major))
                    | _ => CL_Except_ok major)
             | _ => CL_Except_ok major)
      | _ => CL_Except_ok major
End

Definition CL_majorToCtor_FueledM_def:
  (CL_majorToCtor_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (xrecName:CL_Name)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    if CL_isCtorApp env major then
      CL_FueledM_pure major
    else
      case rules of
        [(rl:CL_RecRule)] =>
            (case CL_Env_findQ env rl.ctor of
               SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                   (case CL_Env_findQ env TT of
                      SOME (CL_ConstantInfo_indInfo cvT caps) =>
                          (if isK then
                             CL_FueledM_bind (r.inferIO depth major)
                               (\(r1:CL_Expr).
                                  CL_FueledM_bind (r.whnf depth r1)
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
                                                    CL_FueledM_bind (r.inferIO depth fab)
                                                      (\(r2:CL_Expr).
                                                         CL_FueledM_bind (r.defeq depth tmaj r2)
                                                           (\(r3:bool).
                                                              if r3 then
                                                                CL_FueledM_bind
                                                                  (if CL_CheckMode_verifiedChecks mode then
                                                                     CL_proofIrrel_FueledM r depth fab major
                                                                   else
                                                                     CL_FueledM_pure T)
                                                                  (\(r4:bool).
                                                                     if r4 then
                                                                       CL_FueledM_pure fab
                                                                     else
                                                                       CL_FueledM_pure major)
                                                              else
                                                                CL_FueledM_pure major))
                                                  else
                                                    CL_FueledM_pure major
                                                else
                                                  CL_FueledM_pure major
                                              else
                                                CL_FueledM_pure major)
                                       | _ => CL_FueledM_pure major))
                           else
                             case CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps of
                               SOME (tbl:CL_ProjTable) =>
                                   CL_FueledM_bind (r.inferIO depth major)
                                     (\(r1:CL_Expr).
                                        CL_FueledM_bind (r.whnf depth r1)
                                          (\(tmaj:CL_Expr).
                                             case CL_Expr_getAppFn tmaj of
                                               CL_Expr_const T' ust =>
                                                   (if T' = TT /\
                                                       LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
                                                       LENGTH ust = LENGTH cvT.levelParams then
                                                      CL_FueledM_bind
                                                        (CL_familyNeverZeroAt_FueledM r.whnf cvT caps ust)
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
                                                               CL_FueledM_pure fab
                                                             else
                                                               CL_FueledM_pure major
                                                           else
                                                             CL_FueledM_pure major)
                                                    else
                                                      CL_FueledM_pure major)
                                             | _ => CL_FueledM_pure major))
                             | NONE =>
                                   (if TT = CL_andName then
                                      CL_FueledM_bind (r.inferIO depth major)
                                        (\(r1:CL_Expr).
                                           CL_FueledM_bind (r.whnf depth r1)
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
                                                           CL_FueledM_bind (r.inferIO depth fab)
                                                             (\(r2:CL_Expr).
                                                                CL_FueledM_bind (r.defeq depth tmaj r2)
                                                                  (\(r3:bool).
                                                                     if r3 then
                                                                       CL_FueledM_bind
                                                                         (if CL_CheckMode_verifiedChecks
                                                                               mode then
                                                                            CL_proofIrrel_FueledM r depth
                                                                              fab
                                                                              major
                                                                          else
                                                                            CL_FueledM_pure T)
                                                                         (\(r4:bool).
                                                                            if r4 then
                                                                              CL_FueledM_pure fab
                                                                            else
                                                                              CL_FueledM_pure major)
                                                                     else
                                                                       CL_FueledM_pure major))
                                                         else
                                                           CL_FueledM_pure major
                                                       else
                                                         CL_FueledM_pure major)
                                                | _ => CL_FueledM_pure major))
                                    else
                                      CL_FueledM_pure major))
                    | _ => CL_FueledM_pure major)
             | _ => CL_FueledM_pure major)
      | _ => CL_FueledM_pure major
End

(* Lean: ConLeche.litMajorToCtor  Kernel_Core.lean:759 *)
Definition CL_litMajorToCtor_CheckM_def:
  (CL_litMajorToCtor_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitStored env then
       r.whnf depth (CL_strLitToConstructor s)
     else
       CL_Except_ok (CL_Expr_lit (CL_Literal_strVal s))) /\
  (CL_litMajorToCtor_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_Except_ok (CL_litToCtorIfNat env e)
End

Definition CL_litMajorToCtor_FueledM_def:
  (CL_litMajorToCtor_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitStored env then
       r.whnf depth (CL_strLitToConstructor s)
     else
       CL_FueledM_pure (CL_Expr_lit (CL_Literal_strVal s))) /\
  (CL_litMajorToCtor_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_FueledM_pure (CL_litToCtorIfNat env e)
End

(* Lean: ConLeche.projLitToCtor  Kernel_Core.lean:773 *)
Definition CL_projLitToCtor_CheckM_def:
  (CL_projLitToCtor_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitStored env then
       r.whnf depth (CL_strLitToConstructor s)
     else
       CL_Except_ok (CL_Expr_lit (CL_Literal_strVal s))) /\
  (CL_projLitToCtor_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_Except_ok e
End

Definition CL_projLitToCtor_FueledM_def:
  (CL_projLitToCtor_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal s)) =
    (if CL_strLitStored env then
       r.whnf depth (CL_strLitToConstructor s)
     else
       CL_FueledM_pure (CL_Expr_lit (CL_Literal_strVal s))) /\
  (CL_projLitToCtor_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_FueledM_pure e
End

(* Lean: ConLeche.prepareMajor  Kernel_Core.lean:795 *)
Definition CL_prepareMajor_CheckM_def:
  (CL_prepareMajor_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (recName:CL_Name)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    if isK then
      CL_Except_bind (CL_majorToCtor_CheckM mode r env depth recName isK rules major) (\(majorK:CL_Expr).
      if CL_isCtorApp env majorK then CL_litMajorToCtor_CheckM r env depth majorK else CL_Except_ok majorK)
    else
      let xdo_jp = (\(majorE:CL_Expr).
               if CL_isCtorApp env majorE /\ ~CL_Expr_isNatSuccApp majorE then
                 CL_Except_ok majorE
               else
                 CL_Except_bind (r.whnf depth majorE) (\(major0:CL_Expr).
                 CL_Except_bind (CL_litMajorToCtor_CheckM r env depth major0) (\(major1:CL_Expr).
                 CL_majorToCtor_CheckM mode r env depth recName isK rules major1))) in
      if CL_Expr_isStrLit major then
        CL_Except_bind (CL_Except_ok major) (\(majorE:CL_Expr). xdo_jp majorE)
      else
        CL_Except_bind (CL_majorToCtor_CheckM mode r env depth recName isK rules major) (\(majorE:CL_Expr).
        xdo_jp majorE)
End

Definition CL_prepareMajor_FueledM_def:
  (CL_prepareMajor_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (recName:CL_Name)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    if isK then
      CL_FueledM_bind (CL_majorToCtor_FueledM mode r env depth recName isK rules major)
        (\(majorK:CL_Expr).
           if CL_isCtorApp env majorK then
             CL_litMajorToCtor_FueledM r env depth majorK
           else
             CL_FueledM_pure majorK)
    else
      let xdo_jp = (\(majorE:CL_Expr).
               if CL_isCtorApp env majorE /\ ~CL_Expr_isNatSuccApp majorE then
                 CL_FueledM_pure majorE
               else
                 CL_FueledM_bind (r.whnf depth majorE)
                   (\(major0:CL_Expr).
                      CL_FueledM_bind (CL_litMajorToCtor_FueledM r env depth major0)
                        (\(major1:CL_Expr).
                           CL_majorToCtor_FueledM mode r env depth recName isK rules major1))) in
      if CL_Expr_isStrLit major then
        CL_FueledM_bind (CL_FueledM_pure major) (\(majorE:CL_Expr). xdo_jp majorE)
      else
        CL_FueledM_bind (CL_majorToCtor_FueledM mode r env depth recName isK rules major)
          (\(majorE:CL_Expr). xdo_jp majorE)
End

(* Lean: ConLeche.iotaRec  Kernel_Core.lean:876 *)
Definition CL_iotaRec_CheckM_def:
  (CL_iotaRec_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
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
                    CL_Except_bind (CL_prepareMajor_CheckM mode r env depth c isK rules
                         (CL_List_getD args mI (CL_Expr_bvar 0))) (\(major:CL_Expr).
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
                                           CL_Except_bind (if CL_CheckMode_verifiedChecks mode then
                                                CL_Except_bind (CL_iotaCaseAt_CheckM r.whnf (CL_Env_findQ env) isK induct
                                                     (FST cmp)) (\(c3:bool).
                                                if c3 then
                                                  CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison")
                                                       (CL_Level_isEquivList usj (FST cmp))) (\(r1:bool).
                                                  if r1 then
                                                    CL_Except_bind (CL_defEqList_CheckM r env depth (TAKE cnP margs)
                                                         (SND cmp)) (\(r2:bool).
                                                    if r2 then
                                                      CL_Except_bind (CL_iotaCertsFull_CheckM r env depth
                                                           (CL_Expr_instantiateLevelParams cvj.levelParams
                                                              usj
                                                              cvj.type)
                                                           margs) (\(r3:bool).
                                                      if r3 then
                                                        CL_iotaIndexOk_CheckM r env depth mI rP cnP
                                                          (CL_Expr_instantiateLevelParams cvj.levelParams usj
                                                             cvj.type)
                                                          margs
                                                          (DROP rP (TAKE mI args))
                                                      else
                                                        CL_Except_ok F)
                                                    else
                                                      CL_Except_ok F)
                                                  else
                                                    CL_Except_ok F)
                                                else
                                                  CL_Except_ok T)
                                              else
                                                CL_Except_ok T) (\(r1:bool).
                                           if r1 then
                                             CL_Except_ok
                                               (SOME
                                                  (CL_RecRule_iotaReduct rl cv.levelParams us rP
                                                     (TAKE rP args ++ DROP cnP margs)))
                                           else
                                             CL_Except_ok NONE)
                                         else
                                           CL_Except_ok NONE)
                                  | NONE => CL_Except_ok NONE)
                           | _ => CL_Except_ok NONE)
                    | _ => CL_Except_ok NONE)
                  else
                    CL_Except_ok NONE)
           | _ => CL_Except_ok NONE)
    | _ => CL_Except_ok NONE
End

Definition CL_iotaRec_FueledM_def:
  (CL_iotaRec_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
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
                    CL_FueledM_bind
                      (CL_prepareMajor_FueledM mode r env depth c isK rules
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
                                                CL_FueledM_bind
                                                  (if CL_CheckMode_verifiedChecks mode then
                                                     CL_FueledM_bind
                                                       (CL_iotaCaseAt_FueledM r.whnf (CL_Env_findQ env) isK
                                                          induct
                                                          (FST cmp))
                                                       (\(c3:bool).
                                                          if c3 then
                                                            CL_FueledM_bind
                                                              (CL_liftFueled_FueledM
                                                                 (CL_Str "level comparison")
                                                                 (CL_Level_isEquivList usj (FST cmp)))
                                                              (\(r1:bool).
                                                                 if r1 then
                                                                   CL_FueledM_bind
                                                                     (CL_defEqList_FueledM r env depth
                                                                        (TAKE cnP margs)
                                                                        (SND cmp))
                                                                     (\(r2:bool).
                                                                        if r2 then
                                                                          CL_FueledM_bind
                                                                            (CL_iotaCertsFull_FueledM r env
                                                                               depth
                                                                               (CL_Expr_instantiateLevelParams
                                                                                  cvj.levelParams
                                                                                  usj
                                                                                  cvj.type)
                                                                               margs)
                                                                            (\(r3:bool).
                                                                               if r3 then
                                                                                 CL_iotaIndexOk_FueledM r
                                                                                   env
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
                                                                                 CL_FueledM_pure F)
                                                                        else
                                                                          CL_FueledM_pure F)
                                                                 else
                                                                   CL_FueledM_pure F)
                                                          else
                                                            CL_FueledM_pure T)
                                                   else
                                                     CL_FueledM_pure T)
                                                  (\(r1:bool).
                                                     if r1 then
                                                       CL_FueledM_pure
                                                         (SOME
                                                            (CL_RecRule_iotaReduct rl cv.levelParams us rP
                                                               (TAKE rP args ++ DROP cnP margs)))
                                                     else
                                                       CL_FueledM_pure NONE)
                                              else
                                                CL_FueledM_pure NONE)
                                       | NONE => CL_FueledM_pure NONE)
                                | _ => CL_FueledM_pure NONE)
                         | _ => CL_FueledM_pure NONE)
                  else
                    CL_FueledM_pure NONE)
           | _ => CL_FueledM_pure NONE)
    | _ => CL_FueledM_pure NONE
End

(* Lean: ConLeche.projCert  Kernel_Core.lean:976 *)
Definition CL_projCert_def:
  (CL_projCert : CL_Env -> CL_Name -> CL_Expr list -> bool) (env:CL_Env) (c:CL_Name) (args:CL_Expr list) <=>
    case CL_Env_findQ env c of
      SOME (CL_ConstantInfo_ctorInfo cvC _ _ _) => CL_teleArityOk cvC.type args
    | _ => F
End

(* Lean: ConLeche.projCertAt  Kernel_Core.lean:990 *)
Definition CL_projCertAt_def:
  (CL_projCertAt : CL_Env -> bool -> CL_Name -> CL_Expr list -> bool) (env:CL_Env) (verified:bool)
    (c:CL_Name)
    (args:CL_Expr list) <=>
    if verified then CL_projCert env c args else T
End

(* Lean: ConLeche.reduceProjCore  Kernel_Core.lean:999 *)
Definition CL_reduceProjCore_CheckM_def:
  (CL_reduceProjCore_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Name -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    (c:CL_Expr) =
    CL_Except_bind (CL_projLitToCtor_CheckM r env depth c) (\(c1:CL_Expr).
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
                      CL_Except_ok (SOME (CL_List_getD args (entry.numParams + i) (CL_Expr_bvar 0)))
                    else
                      CL_Except_ok NONE
                  else
                    CL_Except_ok NONE)
           | _ => CL_Except_ok NONE)
    | NONE => CL_Except_ok NONE)
End

Definition CL_reduceProjCore_FueledM_def:
  (CL_reduceProjCore_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Name -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    (c:CL_Expr) =
    CL_FueledM_bind (CL_projLitToCtor_FueledM r env depth c)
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
                           CL_FueledM_pure (SOME (CL_List_getD args (entry.numParams + i) (CL_Expr_bvar 0)))
                         else
                           CL_FueledM_pure NONE
                       else
                         CL_FueledM_pure NONE)
                | _ => CL_FueledM_pure NONE)
         | NONE => CL_FueledM_pure NONE)
End

(* Lean: ConLeche.whnfCoreBody  Kernel_Core.lean:1029 *)
Definition CL_whnfCoreBody_CheckM_def:
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_sort u) =
    CL_Except_ok (CL_Expr_sort u) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    CL_Except_ok (CL_Expr_fvar idx ty) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_Except_ok (CL_Expr_forallE ty body) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_Except_ok (CL_Expr_lam ty body) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_const n us) =
    CL_Except_ok (CL_Expr_const n us) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_lit l) =
    CL_Except_ok (CL_Expr_lit l) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_app f a) =
    CL_Except_bind (r.whnfCore cheap depth f) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_lam _ body => r.whnfCore cheap depth (CL_Expr_instantiate1 body a 0)
    | (f':CL_Expr) =>
          CL_Except_bind (CL_iotaRec_CheckM mode r env depth (CL_Expr_app f' a)) (\(r2:CL_Expr option).
          case r2 of
            SOME (e'':CL_Expr) => r.whnfCore cheap depth e''
          | NONE => CL_Except_ok (CL_Expr_app f' a))) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    (let xdo_jp = (\(c:CL_Expr).
              CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i c) (\(r1:CL_Expr option).
              case r1 of
                SOME (m':CL_Expr) => r.whnfCore cheap depth m'
              | NONE => CL_Except_ok (CL_Expr_proj sn i pe))) in
     if cheap then
       CL_Except_bind (r.whnfCore T depth pe) (\(c:CL_Expr). xdo_jp c)
     else
       CL_Except_bind (r.whnf depth pe) (\(c:CL_Expr). xdo_jp c)) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_letE _ v b) =
    r.whnfCore cheap depth (CL_Expr_instantiate1 b v 0) /\
  (CL_whnfCoreBody_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> bool -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (cheap:bool)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_Except_error (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment"))
End

(* Lean: ConLeche.whnfStep  Kernel_Core.lean:1127 *)
Definition CL_whnfStep_CheckM_def:
  (CL_whnfStep_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (e:CL_Expr) =
    CL_Except_bind (r.whnfCore F depth e) (\(e1:CL_Expr).
    CL_Except_bind (CL_reduceNat_CheckM r env depth e1) (\(r1:CL_Expr option).
    case r1 of
      SOME (e2:CL_Expr) => (if CL_Expr_isLit e2 then CL_Except_ok e2 else k e2)
    | NONE => (case CL_unfoldDefinition env e1 of SOME (e2:CL_Expr) => k e2 | NONE => CL_Except_ok e1)))
End

Definition CL_whnfStep_FueledM_def:
  (CL_whnfStep_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (e:CL_Expr) =
    CL_FueledM_bind (r.whnfCore F depth e)
      (\(e1:CL_Expr).
         CL_FueledM_bind (CL_reduceNat_FueledM r env depth e1)
           (\(r1:CL_Expr option).
              case r1 of
                SOME (e2:CL_Expr) => (if CL_Expr_isLit e2 then CL_FueledM_pure e2 else k e2)
              | NONE =>
                    (case CL_unfoldDefinition env e1 of
                       SOME (e2:CL_Expr) => k e2
                     | NONE => CL_FueledM_pure e1)))
End

(* Lean: ConLeche.whnfLoop  Kernel_Core.lean:1149 *)
Definition CL_whnfLoop_CheckM_def:
  (CL_whnfLoop_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    0
    _ =
    CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop")) /\
  (CL_whnfLoop_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_whnfStep_CheckM r env depth (CL_whnfLoop_CheckM r env depth n) e
End

Definition CL_whnfLoop_FueledM_def:
  (CL_whnfLoop_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    0
    _ =
    CL_FueledM_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop")) /\
  (CL_whnfLoop_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (SUC (n:num))
    (e:CL_Expr) =
    CL_whnfStep_FueledM r env depth (CL_whnfLoop_FueledM r env depth n) e
End

(* Lean: ConLeche.whnfBody  Kernel_Core.lean:1156 *)
Definition CL_whnfBody_CheckM_def:
  (CL_whnfBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_whnfLoop_CheckM r env depth CL_whnfLoopFuel e
End

Definition CL_whnfBody_FueledM_def:
  (CL_whnfBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_whnfLoop_FueledM r env depth CL_whnfLoopFuel e
End

(* Lean: ConLeche.ensureSort  Kernel_Core.lean:1160 *)
Definition CL_ensureSort_CheckM_def:
  (CL_ensureSort_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Level) CL_Except)
    (r:CL_CoreFns_CheckM)
    (xenv:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_Except_bind (r.whnf depth e) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_sort u => CL_Except_ok u
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))
End

Definition CL_ensureSort_FueledM_def:
  (CL_ensureSort_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Level) CL_Except)
    (r:CL_CoreFns_FueledM)
    (xenv:CL_Env)
    (depth:num)
    (e:CL_Expr) =
    CL_FueledM_bind (r.whnf depth e)
      (\(r1:CL_Expr).
         case r1 of
           CL_Expr_sort u => CL_FueledM_pure u
         | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))
End

(* Lean: ConLeche.checkGuardRows  Kernel_Core.lean:1168 *)
Definition CL_checkGuardRows_CheckM_def:
  (CL_checkGuardRows_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Level -> (num # CL_Expr) list -> (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (guardSort:CL_Level)
    [] =
    CL_Except_ok () /\
  (CL_checkGuardRows_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Level -> (num # CL_Expr) list -> (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (guardSort:CL_Level)
    (((d:num), (dom:CL_Expr)) :: (rest:(num # CL_Expr) list)) =
    CL_Except_bind (inf d dom) (\(r:CL_Expr).
    CL_Except_bind (wh d r) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_sort u =>
          (let xdo_jp = (\(xr:unit). CL_checkGuardRows_CheckM inf wh guardSort rest) in
           if CL_Level_zeroWhereZero guardSort u then
             xdo_jp ()
           else
             CL_Except_bind (CL_Except_error
                  (CL_CheckError_invalid
                     (CL_Str "projection from a propositional structure must be a proposition"))) (\(xr:unit).
             xdo_jp xr))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort"))))
End

Definition CL_checkGuardRows_FueledM_def:
  (CL_checkGuardRows_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Level -> (num # CL_Expr) list -> num -> (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (guardSort:CL_Level)
    [] =
    CL_FueledM_pure () /\
  (CL_checkGuardRows_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Level -> (num # CL_Expr) list -> num -> (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (guardSort:CL_Level)
    (((d:num), (dom:CL_Expr)) :: (rest:(num # CL_Expr) list)) =
    CL_FueledM_bind (inf d dom)
      (\(r:CL_Expr).
         CL_FueledM_bind (wh d r)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_sort u =>
                    (let xdo_jp = (\(xr:unit). CL_checkGuardRows_FueledM inf wh guardSort rest) in
                     if CL_Level_zeroWhereZero guardSort u then
                       xdo_jp ()
                     else
                       CL_FueledM_bind
                         (CL_FueledM_throw
                            (CL_CheckError_invalid
                               (CL_Str "projection from a propositional structure must be a proposition")))
                         (\(xr:unit). xdo_jp xr))
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
End

(* Lean: ConLeche.projGuardSort  Kernel_Core.lean:1184 *)
Definition CL_projGuardSort_CheckM_def:
  (CL_projGuardSort_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    case CL_formerResSort cvT.type of
      SOME (s:CL_Level) => CL_Except_ok (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
    | NONE =>
          CL_Except_bind (CL_formerSortLoop_CheckM wh 0 (caps.nparams + caps.nIdx)
               (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)) (\(r:CL_Level option).
          case r of
            SOME (s:CL_Level) =>
                CL_Except_ok (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
          | NONE =>
                CL_Except_error
                  (CL_CheckError_invalid (CL_Str "projection from a structure whose type reaches no sort")))
End

Definition CL_projGuardSort_FueledM_def:
  (CL_projGuardSort_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> num -> (CL_CheckError, CL_Level option) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (us:CL_Level list) =
    case CL_formerResSort cvT.type of
      SOME (s:CL_Level) => CL_FueledM_pure (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
    | NONE =>
          CL_FueledM_bind
            (CL_formerSortLoop_FueledM wh 0 (caps.nparams + caps.nIdx)
               (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type))
            (\(r:CL_Level option).
               case r of
                 SOME (s:CL_Level) =>
                     CL_FueledM_pure (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
               | NONE =>
                     CL_FueledM_throw
                       (CL_CheckError_invalid
                          (CL_Str "projection from a structure whose type reaches no sort")))
End

(* Lean: ConLeche.checkProjGuard  Kernel_Core.lean:1202 *)
Definition CL_checkProjGuard_CheckM_def:
  (CL_checkProjGuard_CheckM : (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Env -> CL_ProjEntry -> CL_Level list -> (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (env:CL_Env)
    (entry:CL_ProjEntry)
    (us:CL_Level list) =
    case CL_Env_findQ env entry.structName of
      SOME (CL_ConstantInfo_indInfo cvT caps) =>
          CL_Except_bind (CL_projGuardSort_CheckM wh cvT caps us) (\(r:CL_Level option).
          case r of
            NONE => CL_Except_ok ()
          | SOME (guardSort:CL_Level) =>
                (case CL_projGuardRows (CL_Env_findQ env) entry us of
                   SOME (rows:(num # CL_Expr) list) => CL_checkGuardRows_CheckM inf wh guardSort rows
                 | NONE =>
                       CL_Except_error
                         (CL_CheckError_invalid
                            (CL_Str "projection from a propositional structure must be a proposition"))))
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid (CL_Str "projection from a propositional structure must be a proposition"))
End

Definition CL_checkProjGuard_FueledM_def:
  (CL_checkProjGuard_FueledM : (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> (num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Env -> CL_ProjEntry -> CL_Level list -> num -> (CL_CheckError, unit) CL_Except)
    (inf:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (wh:num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (env:CL_Env)
    (entry:CL_ProjEntry)
    (us:CL_Level list) =
    case CL_Env_findQ env entry.structName of
      SOME (CL_ConstantInfo_indInfo cvT caps) =>
          CL_FueledM_bind (CL_projGuardSort_FueledM wh cvT caps us)
            (\(r:CL_Level option).
               case r of
                 NONE => CL_FueledM_pure ()
               | SOME (guardSort:CL_Level) =>
                     (case CL_projGuardRows (CL_Env_findQ env) entry us of
                        SOME (rows:(num # CL_Expr) list) => CL_checkGuardRows_FueledM inf wh guardSort rows
                      | NONE =>
                            CL_FueledM_throw
                              (CL_CheckError_invalid
                                 (CL_Str "projection from a propositional structure must be a proposition"))))
    | _ =>
          CL_FueledM_throw
            (CL_CheckError_invalid (CL_Str "projection from a propositional structure must be a proposition"))
End

(* Lean: ConLeche.defeqArg  Kernel_Core.lean:1217 *)
Definition CL_defeqArg_CheckM_def:
  (CL_defeqArg_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (a:CL_Expr)
    (ta:CL_Expr)
    (ty:CL_Expr) =
    if CL_Expr_isEagerReduce a then r.defeqE depth ta ty else r.defeq depth ta ty
End

Definition CL_defeqArg_FueledM_def:
  (CL_defeqArg_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (a:CL_Expr)
    (ta:CL_Expr)
    (ty:CL_Expr) =
    if CL_Expr_isEagerReduce a then r.defeqE depth ta ty else r.defeq depth ta ty
End

(* Lean: ConLeche.inferBody  Kernel_Core.lean:1225 *)
Definition CL_inferBody_CheckM_def:
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_sort u) =
    CL_Except_ok (CL_Expr_sort (CL_Level_succ u)) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    (if idx < depth then
       CL_Except_ok ty
     else
       CL_Except_error (CL_CheckError_invalid (CL_Str "free variable out of scope"))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       NONE => CL_Except_error (CL_unknownConstError n)
     | SOME (ci:CL_ConstantInfo) =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            let xdo_jp = (\(xr:unit). CL_Except_ok (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
            if LENGTH us = LENGTH cv.levelParams then
              xdo_jp ()
            else
              CL_Except_bind (CL_Except_error
                   (CL_CheckError_invalid
                      (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n))) (\(xr:unit).
              xdo_jp xr))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_natVal _)) =
    (if CL_natLitStored env then
       CL_Except_ok (CL_Expr_const CL_natName [])
     else
       CL_Except_error (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations"))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal _)) =
    (if CL_strLitStored env then
       CL_Except_ok (CL_Expr_const CL_stringName [])
     else
       CL_Except_error
         (CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations"))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_Except_bind (r.infer depth ty) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(r2:CL_Expr).
    case r2 of
      CL_Expr_sort u =>
          CL_Except_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0)) (\(r3:CL_Expr).
          CL_Except_bind (CL_ensureSort_CheckM r env (depth + 1) r3) (\(v:CL_Level).
          CL_Except_ok (CL_Expr_sort (CL_Level_imax u v))))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_Except_bind (r.infer depth ty) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(r2:CL_Expr).
    case r2 of
      CL_Expr_sort _ =>
          CL_Except_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0)) (\(bt:CL_Expr).
          CL_Except_ok (CL_Expr_forallE ty (CL_Expr_abstract1 bt depth 0)))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f a) =
    CL_Except_bind (r.infer depth f) (\(tf:CL_Expr).
    CL_Except_bind (r.whnf depth tf) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_forallE ty body =>
          CL_Except_bind (r.infer depth a) (\(ta:CL_Expr).
          CL_Except_bind (CL_defeqArg_CheckM r depth a ta ty) (\(r2:bool).
          let xdo_jp = (\(xr:unit). CL_Except_ok (CL_Expr_instantiate1 body a 0)) in
          if r2 then
            xdo_jp ()
          else
            CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\(xr:unit).
            xdo_jp xr)))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected")))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    CL_Except_bind (r.infer depth pe) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(te:CL_Expr).
    case CL_Expr_getAppFn te of
      CL_Expr_const TT us =>
          (case CL_Env_findProjQ env TT i of
             SOME (entry:CL_ProjEntry) =>
                 (if TT = sn /\
                     LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
                     LENGTH us = LENGTH entry.levelParams then
                    CL_Except_bind (CL_checkProjGuard_CheckM r.inferIO r.whnf env entry us) (\(xr:unit).
                    CL_Except_ok (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
                  else
                    CL_Except_error
                      (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
           | NONE =>
                 CL_Except_error (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
    | _ => CL_Except_error (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_letE ty v b) =
    CL_Except_bind (r.infer depth ty) (\(r1:CL_Expr).
    CL_Except_bind (CL_ensureSort_CheckM r env depth r1) (\(xx:CL_Level).
    CL_Except_bind (r.infer depth v) (\(r2:CL_Expr).
    CL_Except_bind (r.defeq depth r2 ty) (\(r3:bool).
    let xdo_jp = (\(xr:unit). r.infer depth (CL_Expr_instantiate1 b v 0)) in
    if r3 then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "let value type mismatch"))) (\(xr:unit).
      xdo_jp xr))))) /\
  (CL_inferBody_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_Except_error (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

Definition CL_inferBody_FueledM_def:
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_sort u) =
    CL_FueledM_pure (CL_Expr_sort (CL_Level_succ u)) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    (if idx < depth then
       CL_FueledM_pure ty
     else
       CL_FueledM_throw (CL_CheckError_invalid (CL_Str "free variable out of scope"))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       NONE => CL_FueledM_throw (CL_unknownConstError n)
     | SOME (ci:CL_ConstantInfo) =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            let xdo_jp = (\(xr:unit). CL_FueledM_pure (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
            if LENGTH us = LENGTH cv.levelParams then
              xdo_jp ()
            else
              CL_FueledM_bind
                (CL_FueledM_throw
                   (CL_CheckError_invalid
                      (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n)))
                (\(xr:unit). xdo_jp xr))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_natVal _)) =
    (if CL_natLitStored env then
       CL_FueledM_pure (CL_Expr_const CL_natName [])
     else
       CL_FueledM_throw (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations"))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal _)) =
    (if CL_strLitStored env then
       CL_FueledM_pure (CL_Expr_const CL_stringName [])
     else
       CL_FueledM_throw
         (CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations"))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_FueledM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_FueledM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort u =>
                    CL_FueledM_bind
                      (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
                      (\(r3:CL_Expr).
                         CL_FueledM_bind (CL_ensureSort_FueledM r env (depth + 1) r3)
                           (\(v:CL_Level). CL_FueledM_pure (CL_Expr_sort (CL_Level_imax u v))))
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_FueledM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_FueledM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort _ =>
                    CL_FueledM_bind
                      (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
                      (\(bt:CL_Expr). CL_FueledM_pure (CL_Expr_forallE ty (CL_Expr_abstract1 bt depth 0)))
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f a) =
    CL_FueledM_bind (r.infer depth f)
      (\(tf:CL_Expr).
         CL_FueledM_bind (r.whnf depth tf)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_forallE ty body =>
                    CL_FueledM_bind (r.infer depth a)
                      (\(ta:CL_Expr).
                         CL_FueledM_bind (CL_defeqArg_FueledM r depth a ta ty)
                           (\(r2:bool).
                              let xdo_jp = (\(xr:unit). CL_FueledM_pure (CL_Expr_instantiate1 body a 0)) in
                              if r2 then
                                xdo_jp ()
                              else
                                CL_FueledM_bind
                                  (CL_FueledM_throw
                                     (CL_CheckError_invalid (CL_Str "application type mismatch")))
                                  (\(xr:unit). xdo_jp xr)))
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected")))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    CL_FueledM_bind (r.infer depth pe)
      (\(r1:CL_Expr).
         CL_FueledM_bind (r.whnf depth r1)
           (\(te:CL_Expr).
              case CL_Expr_getAppFn te of
                CL_Expr_const TT us =>
                    (case CL_Env_findProjQ env TT i of
                       SOME (entry:CL_ProjEntry) =>
                           (if TT = sn /\
                               LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
                               LENGTH us = LENGTH entry.levelParams then
                              CL_FueledM_bind (CL_checkProjGuard_FueledM r.inferIO r.whnf env entry us)
                                (\(xr:unit).
                                   CL_FueledM_pure (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
                            else
                              CL_FueledM_throw
                                (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
                     | NONE =>
                           CL_FueledM_throw
                             (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
              | _ =>
                    CL_FueledM_throw
                      (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_letE ty v b) =
    CL_FueledM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_FueledM_bind (CL_ensureSort_FueledM r env depth r1)
           (\(xx:CL_Level).
              CL_FueledM_bind (r.infer depth v)
                (\(r2:CL_Expr).
                   CL_FueledM_bind (r.defeq depth r2 ty)
                     (\(r3:bool).
                        let xdo_jp = (\(xr:unit). r.infer depth (CL_Expr_instantiate1 b v 0)) in
                        if r3 then
                          xdo_jp ()
                        else
                          CL_FueledM_bind
                            (CL_FueledM_throw (CL_CheckError_invalid (CL_Str "let value type mismatch")))
                            (\(xr:unit). xdo_jp xr))))) /\
  (CL_inferBody_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_FueledM_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

(* Lean: ConLeche.inferBodyIO  Kernel_Core.lean:1327 *)
Definition CL_inferBodyIO_CheckM_def:
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_sort u) =
    CL_Except_ok (CL_Expr_sort (CL_Level_succ u)) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    (if idx < depth then
       CL_Except_ok ty
     else
       CL_Except_error (CL_CheckError_invalid (CL_Str "free variable out of scope"))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       NONE => CL_Except_error (CL_unknownConstError n)
     | SOME (ci:CL_ConstantInfo) =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            let xdo_jp = (\(xr:unit). CL_Except_ok (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
            if LENGTH us = LENGTH cv.levelParams then
              xdo_jp ()
            else
              CL_Except_bind (CL_Except_error
                   (CL_CheckError_invalid
                      (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n))) (\(xr:unit).
              xdo_jp xr))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_natVal _)) =
    (if CL_natLitStored env then
       CL_Except_ok (CL_Expr_const CL_natName [])
     else
       CL_Except_error (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations"))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal _)) =
    (if CL_strLitStored env then
       CL_Except_ok (CL_Expr_const CL_stringName [])
     else
       CL_Except_error
         (CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations"))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_Except_bind (r.infer depth ty) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(r2:CL_Expr).
    case r2 of
      CL_Expr_sort u =>
          CL_Except_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0)) (\(r3:CL_Expr).
          CL_Except_bind (CL_ensureSort_CheckM r env (depth + 1) r3) (\(v:CL_Level).
          CL_Except_ok (CL_Expr_sort (CL_Level_imax u v))))
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_Except_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0)) (\(bt:CL_Expr).
    CL_Except_ok (CL_Expr_forallE ty (CL_Expr_abstract1 bt depth 0))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f a) =
    CL_Except_bind (r.infer depth f) (\(tf:CL_Expr).
    CL_Except_bind (r.whnf depth tf) (\(r1:CL_Expr).
    case r1 of
      CL_Expr_forallE _ body => CL_Except_ok (CL_Expr_instantiate1 body a 0)
    | _ => CL_Except_error (CL_CheckError_invalid (CL_Str "function expected")))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    CL_Except_bind (r.infer depth pe) (\(r1:CL_Expr).
    CL_Except_bind (r.whnf depth r1) (\(te:CL_Expr).
    case CL_Expr_getAppFn te of
      CL_Expr_const TT us =>
          (case CL_Env_findProjQ env TT i of
             SOME (entry:CL_ProjEntry) =>
                 (if TT = sn /\
                     LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
                     LENGTH us = LENGTH entry.levelParams then
                    CL_Except_bind (CL_checkProjGuard_CheckM r.infer r.whnf env entry us) (\(xr:unit).
                    CL_Except_ok (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
                  else
                    CL_Except_error
                      (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
           | NONE =>
                 CL_Except_error (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
    | _ => CL_Except_error (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_letE _ v b) =
    r.infer depth (CL_Expr_instantiate1 b v 0) /\
  (CL_inferBodyIO_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_Except_error (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

Definition CL_inferBodyIO_FueledM_def:
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_sort u) =
    CL_FueledM_pure (CL_Expr_sort (CL_Level_succ u)) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar idx ty) =
    (if idx < depth then
       CL_FueledM_pure ty
     else
       CL_FueledM_throw (CL_CheckError_invalid (CL_Str "free variable out of scope"))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us) =
    (case CL_Env_findQ env n of
       NONE => CL_FueledM_throw (CL_unknownConstError n)
     | SOME (ci:CL_ConstantInfo) =>
           (let cv = CL_ConstantInfo_toConstantVal ci in
            let xdo_jp = (\(xr:unit). CL_FueledM_pure (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) in
            if LENGTH us = LENGTH cv.levelParams then
              xdo_jp ()
            else
              CL_FueledM_bind
                (CL_FueledM_throw
                   (CL_CheckError_invalid
                      (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render n)))
                (\(xr:unit). xdo_jp xr))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_natVal _)) =
    (if CL_natLitStored env then
       CL_FueledM_pure (CL_Expr_const CL_natName [])
     else
       CL_FueledM_throw (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations"))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit (CL_Literal_strVal _)) =
    (if CL_strLitStored env then
       CL_FueledM_pure (CL_Expr_const CL_stringName [])
     else
       CL_FueledM_throw
         (CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations"))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_forallE ty body) =
    CL_FueledM_bind (r.infer depth ty)
      (\(r1:CL_Expr).
         CL_FueledM_bind (r.whnf depth r1)
           (\(r2:CL_Expr).
              case r2 of
                CL_Expr_sort u =>
                    CL_FueledM_bind
                      (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
                      (\(r3:CL_Expr).
                         CL_FueledM_bind (CL_ensureSort_FueledM r env (depth + 1) r3)
                           (\(v:CL_Level). CL_FueledM_pure (CL_Expr_sort (CL_Level_imax u v))))
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty body) =
    CL_FueledM_bind (r.infer (depth + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar depth ty) 0))
      (\(bt:CL_Expr). CL_FueledM_pure (CL_Expr_forallE ty (CL_Expr_abstract1 bt depth 0))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f a) =
    CL_FueledM_bind (r.infer depth f)
      (\(tf:CL_Expr).
         CL_FueledM_bind (r.whnf depth tf)
           (\(r1:CL_Expr).
              case r1 of
                CL_Expr_forallE _ body => CL_FueledM_pure (CL_Expr_instantiate1 body a 0)
              | _ => CL_FueledM_throw (CL_CheckError_invalid (CL_Str "function expected")))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj sn i pe) =
    CL_FueledM_bind (r.infer depth pe)
      (\(r1:CL_Expr).
         CL_FueledM_bind (r.whnf depth r1)
           (\(te:CL_Expr).
              case CL_Expr_getAppFn te of
                CL_Expr_const TT us =>
                    (case CL_Env_findProjQ env TT i of
                       SOME (entry:CL_ProjEntry) =>
                           (if TT = sn /\
                               LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
                               LENGTH us = LENGTH entry.levelParams then
                              CL_FueledM_bind (CL_checkProjGuard_FueledM r.infer r.whnf env entry us)
                                (\(xr:unit).
                                   CL_FueledM_pure (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
                            else
                              CL_FueledM_throw
                                (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
                     | NONE =>
                           CL_FueledM_throw
                             (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))
              | _ =>
                    CL_FueledM_throw
                      (CL_CheckError_notImplemented (CL_Str "projection without a native entry")))) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_letE _ v b) =
    r.infer depth (CL_Expr_instantiate1 b v 0) /\
  (CL_inferBodyIO_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_bvar _) =
    CL_FueledM_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment"))
End

(* Lean: ConLeche.defeqSpine  Kernel_Core.lean:1415 *)
Definition CL_defeqSpine_CheckM_def:
  (CL_defeqSpine_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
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
                          CL_defEqList_CheckM r env depth (REVERSE (CL_Expr_getAppArgs a))
                            (REVERSE (CL_Expr_getAppArgs b))
                    | _ => CL_Except_ok F
                  else
                    CL_Except_ok F)
           | _ => CL_Except_ok F)
    | _ => CL_Except_ok F
End

Definition CL_defeqSpine_FueledM_def:
  (CL_defeqSpine_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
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
                          CL_defEqList_FueledM r env depth (REVERSE (CL_Expr_getAppArgs a))
                            (REVERSE (CL_Expr_getAppArgs b))
                    | _ => CL_FueledM_pure F
                  else
                    CL_FueledM_pure F)
           | _ => CL_FueledM_pure F)
    | _ => CL_FueledM_pure F
End

(* Lean: ConLeche.defeqBindersInner  Kernel_Core.lean:1451 *)
Definition CL_defeqBindersInner_CheckM_def:
  (CL_defeqBindersInner_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> bool -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (lam:bool)
    (depth:num)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_Except_bind (r.defeq (depth + 1) b1 b2) (\(r1:bool).
    if r1 then
      let xdo_jp = (\(xr:unit). CL_Except_ok T) in
      if lam /\ CL_CheckMode_verifiedChecks mode then
        CL_Except_bind (r.infer (depth + 1) b1) (\(r2:CL_Expr).
        CL_Except_bind (r.infer (depth + 1) b2) (\(r3:CL_Expr).
        CL_Except_bind (r.defeq (depth + 1) r2 r3) (\(r4:bool). if r4 then xdo_jp () else CL_Except_ok F)))
      else
        xdo_jp ()
    else
      CL_Except_ok F)
End

Definition CL_defeqBindersInner_CheckCM_def:
  (CL_defeqBindersInner_CheckCM : CL_CheckMode -> CL_CoreFns_CheckCM -> bool -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckCM)
    (lam:bool)
    (depth:num)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_StateT_bind (r.defeq (depth + 1) b1 b2) (\(r1:bool).
    if r1 then
      let xdo_jp = (\(xr:unit). CL_StateT_pure T) in
      if lam /\ CL_CheckMode_verifiedChecks mode then
        CL_StateT_bind (r.infer (depth + 1) b1) (\(r2:CL_Expr).
        CL_StateT_bind (r.infer (depth + 1) b2) (\(r3:CL_Expr).
        CL_StateT_bind (r.defeq (depth + 1) r2 r3) (\(r4:bool). if r4 then xdo_jp () else CL_StateT_pure F)))
      else
        xdo_jp ()
    else
      CL_StateT_pure F)
End

Definition CL_defeqBindersInner_FueledM_def:
  (CL_defeqBindersInner_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> bool -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (lam:bool)
    (depth:num)
    (b1:CL_Expr)
    (b2:CL_Expr) =
    CL_FueledM_bind (r.defeq (depth + 1) b1 b2)
      (\(r1:bool).
         if r1 then
           let xdo_jp = (\(xr:unit). CL_FueledM_pure T) in
           if lam /\ CL_CheckMode_verifiedChecks mode then
             CL_FueledM_bind (r.infer (depth + 1) b1)
               (\(r2:CL_Expr).
                  CL_FueledM_bind (r.infer (depth + 1) b2)
                    (\(r3:CL_Expr).
                       CL_FueledM_bind (r.defeq (depth + 1) r2 r3)
                         (\(r4:bool). if r4 then xdo_jp () else CL_FueledM_pure F)))
           else
             xdo_jp ()
         else
           CL_FueledM_pure F)
End

(* Lean: ConLeche.defeqDomain  Kernel_Core.lean:1460 *)
Definition CL_defeqDomain_CheckM_def:
  (CL_defeqDomain_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (ty2:CL_Expr)
    (dom2:CL_Expr) =
    if ty1 = ty2 then CL_Except_ok T else r.defeq depth (CL_Expr_instantiateList ty1 fvs 0) dom2
End

Definition CL_defeqDomain_CheckCM_def:
  (CL_defeqDomain_CheckCM : CL_CoreFns_CheckCM -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (r:CL_CoreFns_CheckCM)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (ty2:CL_Expr)
    (dom2:CL_Expr) =
    if ty1 = ty2 then CL_StateT_pure T else r.defeq depth (CL_Expr_instantiateList ty1 fvs 0) dom2
End

Definition CL_defeqDomain_FueledM_def:
  (CL_defeqDomain_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (ty2:CL_Expr)
    (dom2:CL_Expr) =
    if ty1 = ty2 then CL_FueledM_pure T else r.defeq depth (CL_Expr_instantiateList ty1 fvs 0) dom2
End

(* Lean: ConLeche.defeqBinders  Kernel_Core.lean:1466 *)
Definition CL_defeqBinders_CheckM_def:
  (CL_defeqBinders_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (lam:bool)
    (fuel:num)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (ty2:CL_Expr)
    (body2:CL_Expr) =
    let dom2 = CL_Expr_instantiateList ty2 fvs 0 in
    CL_Except_bind (CL_defeqDomain_CheckM r depth fvs ty1 ty2 dom2) (\(r1:bool).
    if r1 then
      let fvs' = CL_Expr_fvar depth dom2 :: fvs in
      case (fuel, CL_Expr_binderPairQ lam body1 body2) of
        (SUC (fuel1:num), SOME ((ty1':CL_Expr), ((body1':CL_Expr), ((ty2':CL_Expr), (body2':CL_Expr))))) =>
            CL_defeqBinders_CheckM mode r lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
      | (_, _) =>
            CL_defeqBindersInner_CheckM mode r lam depth (CL_Expr_instantiateList body1 fvs' 0)
              (CL_Expr_instantiateList body2 fvs' 0)
    else
      CL_Except_ok F)
Termination
  WF_REL_TAC ‘measure (\(x0,x1,x2,x3,x4,x5,x6,x7,x8,x9). x3)’ >> rw [] >> gvs []
End

Definition CL_defeqBinders_CheckCM_def:
  (CL_defeqBinders_CheckCM : CL_CheckMode -> CL_CoreFns_CheckCM -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckCM)
    (lam:bool)
    (fuel:num)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (ty2:CL_Expr)
    (body2:CL_Expr) =
    let dom2 = CL_Expr_instantiateList ty2 fvs 0 in
    CL_StateT_bind (CL_defeqDomain_CheckCM r depth fvs ty1 ty2 dom2) (\(r1:bool).
    if r1 then
      let fvs' = CL_Expr_fvar depth dom2 :: fvs in
      case (fuel, CL_Expr_binderPairQ lam body1 body2) of
        (SUC (fuel1:num), SOME ((ty1':CL_Expr), ((body1':CL_Expr), ((ty2':CL_Expr), (body2':CL_Expr))))) =>
            CL_defeqBinders_CheckCM mode r lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
      | (_, _) =>
            CL_defeqBindersInner_CheckCM mode r lam depth (CL_Expr_instantiateList body1 fvs' 0)
              (CL_Expr_instantiateList body2 fvs' 0)
    else
      CL_StateT_pure F)
Termination
  WF_REL_TAC ‘measure (\(x0,x1,x2,x3,x4,x5,x6,x7,x8,x9). x3)’ >> rw [] >> gvs []
End

Definition CL_defeqBinders_FueledM_def:
  (CL_defeqBinders_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (lam:bool)
    (fuel:num)
    (depth:num)
    (fvs:CL_Expr list)
    (ty1:CL_Expr)
    (body1:CL_Expr)
    (ty2:CL_Expr)
    (body2:CL_Expr) =
    let dom2 = CL_Expr_instantiateList ty2 fvs 0 in
    CL_FueledM_bind (CL_defeqDomain_FueledM r depth fvs ty1 ty2 dom2)
      (\(r1:bool).
         if r1 then
           let fvs' = CL_Expr_fvar depth dom2 :: fvs in
           case (fuel, CL_Expr_binderPairQ lam body1 body2) of
             (SUC (fuel1:num), SOME ((ty1':CL_Expr), ((body1':CL_Expr), ((ty2':CL_Expr), (body2':CL_Expr))))) =>
                 CL_defeqBinders_FueledM mode r lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
           | (_, _) =>
                 CL_defeqBindersInner_FueledM mode r lam depth (CL_Expr_instantiateList body1 fvs' 0)
                   (CL_Expr_instantiateList body2 fvs' 0)
         else
           CL_FueledM_pure F)
Termination
  WF_REL_TAC ‘measure (\(x0,x1,x2,x3,x4,x5,x6,x7,x8,x9). x3)’ >> rw [] >> gvs []
End

(* Lean: ConLeche.quickDefEq  Kernel_Core.lean:1491 *)
Definition CL_quickDefEq_CheckM_def:
  (CL_quickDefEq_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_Except_ok (SOME T)
    else
      case (a, b) of
        (CL_Expr_sort u, CL_Expr_sort v) =>
            CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv u v)) (\(ok:bool).
            CL_Except_ok (SOME ok))
      | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_Except_ok (SOME (l1 = l2))
      | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
            CL_Except_bind (CL_defeqBinders_CheckM mode r F CL_bindersFuel depth [] ty1 body1 ty2 body2) (\(ok:bool).
            CL_Except_ok (SOME ok))
      | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
            CL_Except_bind (CL_defeqBinders_CheckM mode r T CL_bindersFuel depth [] ty1 body1 ty2 body2) (\(ok:bool).
            CL_Except_ok (SOME ok))
      | (_, _) => CL_Except_ok NONE
End

Definition CL_quickDefEq_CheckCM_def:
  (CL_quickDefEq_CheckCM : CL_CheckMode -> CL_CoreFns_CheckCM -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckCM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_StateT_pure (SOME T)
    else
      case (a, b) of
        (CL_Expr_sort u, CL_Expr_sort v) =>
            CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv u v)) (\(ok:bool).
            CL_StateT_pure (SOME ok))
      | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_StateT_pure (SOME (l1 = l2))
      | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
            CL_StateT_bind (CL_defeqBinders_CheckCM mode r F CL_bindersFuel depth [] ty1 body1 ty2 body2) (\(ok:bool).
            CL_StateT_pure (SOME ok))
      | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
            CL_StateT_bind (CL_defeqBinders_CheckCM mode r T CL_bindersFuel depth [] ty1 body1 ty2 body2) (\(ok:bool).
            CL_StateT_pure (SOME ok))
      | (_, _) => CL_StateT_pure NONE
End

Definition CL_quickDefEq_FueledM_def:
  (CL_quickDefEq_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_FueledM_pure (SOME T)
    else
      case (a, b) of
        (CL_Expr_sort u, CL_Expr_sort v) =>
            CL_FueledM_bind (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquiv u v))
              (\(ok:bool). CL_FueledM_pure (SOME ok))
      | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_FueledM_pure (SOME (l1 = l2))
      | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
            CL_FueledM_bind (CL_defeqBinders_FueledM mode r F CL_bindersFuel depth [] ty1 body1 ty2 body2)
              (\(ok:bool). CL_FueledM_pure (SOME ok))
      | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
            CL_FueledM_bind (CL_defeqBinders_FueledM mode r T CL_bindersFuel depth [] ty1 body1 ty2 body2)
              (\(ok:bool). CL_FueledM_pure (SOME ok))
      | (_, _) => CL_FueledM_pure NONE
End

(* Lean: ConLeche.defeqOffset  Kernel_Core.lean:1528 *)
Definition CL_defeqOffset_CheckM_def:
  (CL_defeqOffset_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool option) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
      CL_Except_ok (SOME T)
    else if CL_Expr_isLit a /\ CL_Expr_isLit b then
      CL_Except_ok NONE
    else
      case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
        (SOME (x:CL_Expr), SOME (y:CL_Expr)) =>
            CL_Except_bind (r.defeq depth x y) (\(ok:bool). CL_Except_ok (SOME ok))
      | (_, _) => CL_Except_ok NONE
End

Definition CL_defeqOffset_FueledM_def:
  (CL_defeqOffset_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool option) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
      CL_FueledM_pure (SOME T)
    else if CL_Expr_isLit a /\ CL_Expr_isLit b then
      CL_FueledM_pure NONE
    else
      case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
        (SOME (x:CL_Expr), SOME (y:CL_Expr)) =>
            CL_FueledM_bind (r.defeq depth x y) (\(ok:bool). CL_FueledM_pure (SOME ok))
      | (_, _) => CL_FueledM_pure NONE
End

(* Lean: ConLeche.tryUnfoldProjApp  Kernel_Core.lean:1548 *)
Definition CL_tryUnfoldProjApp_CheckM_def:
  (CL_tryUnfoldProjApp_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (e:CL_Expr) =
    if CL_Expr_headIsProj e then
      CL_Except_bind (r.whnfCore F depth e) (\(e':CL_Expr).
      if e' = e then CL_Except_ok NONE else CL_Except_ok (SOME e'))
    else
      CL_Except_ok NONE
End

Definition CL_tryUnfoldProjApp_FueledM_def:
  (CL_tryUnfoldProjApp_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (e:CL_Expr) =
    if CL_Expr_headIsProj e then
      CL_FueledM_bind (r.whnfCore F depth e)
        (\(e':CL_Expr). if e' = e then CL_FueledM_pure NONE else CL_FueledM_pure (SOME e'))
    else
      CL_FueledM_pure NONE
End

(* Lean: ConLeche.deltaQuick  Kernel_Core.lean:1567 *)
Definition CL_deltaQuick_CheckM_def:
  (CL_deltaQuick_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (CL_quickDefEq_CheckM mode r depth a b) (\(r1:bool option).
    case r1 of
      SOME T => CL_Except_ok CL_DeltaStep_eq
    | SOME F => CL_Except_ok CL_DeltaStep_diff
    | NONE => CL_Except_ok (CL_DeltaStep_cont a b))
End

Definition CL_deltaQuick_FueledM_def:
  (CL_deltaQuick_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (CL_quickDefEq_FueledM mode r depth a b)
      (\(r1:bool option).
         case r1 of
           SOME T => CL_FueledM_pure CL_DeltaStep_eq
         | SOME F => CL_FueledM_pure CL_DeltaStep_diff
         | NONE => CL_FueledM_pure (CL_DeltaStep_cont a b))
End

(* Lean: ConLeche.lazyDeltaStep  Kernel_Core.lean:1574 *)
Definition CL_lazyDeltaStep_CheckM_def:
  (CL_lazyDeltaStep_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    case (CL_unfoldableHead env a, CL_unfoldableHead env b) of
      (F, F) => CL_Except_ok CL_DeltaStep_unknown
    | (T, F) =>
          CL_Except_bind (CL_tryUnfoldProjApp_CheckM r depth b) (\(r1:CL_Expr option).
          case r1 of
            SOME (b2:CL_Expr) => CL_deltaQuick_CheckM mode r depth a b2
          | NONE =>
                (case CL_unfoldDefinition env a of
                   SOME (a2:CL_Expr) =>
                       CL_Except_bind (r.whnfCore T depth a2) (\(a3:CL_Expr).
                       CL_deltaQuick_CheckM mode r depth a3 b)
                 | NONE => CL_Except_ok CL_DeltaStep_unknown))
    | (F, T) =>
          CL_Except_bind (CL_tryUnfoldProjApp_CheckM r depth a) (\(r1:CL_Expr option).
          case r1 of
            SOME (a2:CL_Expr) => CL_deltaQuick_CheckM mode r depth a2 b
          | NONE =>
                (case CL_unfoldDefinition env b of
                   SOME (b2:CL_Expr) =>
                       CL_Except_bind (r.whnfCore T depth b2) (\(b3:CL_Expr).
                       CL_deltaQuick_CheckM mode r depth a b3)
                 | NONE => CL_Except_ok CL_DeltaStep_unknown))
    | (T, T) =>
          (let ha = CL_headHint env a in
           let hb = CL_headHint env b in
           if CL_ReducibilityHint_lt hb ha then
             case CL_unfoldDefinition env a of
               SOME (a2:CL_Expr) =>
                   CL_Except_bind (r.whnfCore T depth a2) (\(a3:CL_Expr).
                   CL_deltaQuick_CheckM mode r depth a3 b)
             | NONE => CL_Except_ok CL_DeltaStep_unknown
           else if CL_ReducibilityHint_lt ha hb then
             case CL_unfoldDefinition env b of
               SOME (b2:CL_Expr) =>
                   CL_Except_bind (r.whnfCore T depth b2) (\(b3:CL_Expr).
                   CL_deltaQuick_CheckM mode r depth a b3)
             | NONE => CL_Except_ok CL_DeltaStep_unknown
           else
             CL_Except_bind (if CL_ReducibilityHint_sameRegular ha hb /\ CL_sameConstHeads a b then
                  CL_defeqSpine_CheckM r env depth a b
                else
                  CL_Except_ok F) (\(r1:bool).
             if r1 then
               CL_Except_ok CL_DeltaStep_eq
             else
               case (CL_unfoldDefinition env a, CL_unfoldDefinition env b) of
                 (SOME (a2:CL_Expr), SOME (b2:CL_Expr)) =>
                     CL_Except_bind (r.whnfCore T depth a2) (\(a3:CL_Expr).
                     CL_Except_bind (r.whnfCore T depth b2) (\(b3:CL_Expr).
                     CL_deltaQuick_CheckM mode r depth a3 b3))
               | (_, _) => CL_Except_ok CL_DeltaStep_unknown))
End

Definition CL_lazyDeltaStep_FueledM_def:
  (CL_lazyDeltaStep_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_DeltaStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    case (CL_unfoldableHead env a, CL_unfoldableHead env b) of
      (F, F) => CL_FueledM_pure CL_DeltaStep_unknown
    | (T, F) =>
          CL_FueledM_bind (CL_tryUnfoldProjApp_FueledM r depth b)
            (\(r1:CL_Expr option).
               case r1 of
                 SOME (b2:CL_Expr) => CL_deltaQuick_FueledM mode r depth a b2
               | NONE =>
                     (case CL_unfoldDefinition env a of
                        SOME (a2:CL_Expr) =>
                            CL_FueledM_bind (r.whnfCore T depth a2)
                              (\(a3:CL_Expr). CL_deltaQuick_FueledM mode r depth a3 b)
                      | NONE => CL_FueledM_pure CL_DeltaStep_unknown))
    | (F, T) =>
          CL_FueledM_bind (CL_tryUnfoldProjApp_FueledM r depth a)
            (\(r1:CL_Expr option).
               case r1 of
                 SOME (a2:CL_Expr) => CL_deltaQuick_FueledM mode r depth a2 b
               | NONE =>
                     (case CL_unfoldDefinition env b of
                        SOME (b2:CL_Expr) =>
                            CL_FueledM_bind (r.whnfCore T depth b2)
                              (\(b3:CL_Expr). CL_deltaQuick_FueledM mode r depth a b3)
                      | NONE => CL_FueledM_pure CL_DeltaStep_unknown))
    | (T, T) =>
          (let ha = CL_headHint env a in
           let hb = CL_headHint env b in
           if CL_ReducibilityHint_lt hb ha then
             case CL_unfoldDefinition env a of
               SOME (a2:CL_Expr) =>
                   CL_FueledM_bind (r.whnfCore T depth a2)
                     (\(a3:CL_Expr). CL_deltaQuick_FueledM mode r depth a3 b)
             | NONE => CL_FueledM_pure CL_DeltaStep_unknown
           else if CL_ReducibilityHint_lt ha hb then
             case CL_unfoldDefinition env b of
               SOME (b2:CL_Expr) =>
                   CL_FueledM_bind (r.whnfCore T depth b2)
                     (\(b3:CL_Expr). CL_deltaQuick_FueledM mode r depth a b3)
             | NONE => CL_FueledM_pure CL_DeltaStep_unknown
           else
             CL_FueledM_bind
               (if CL_ReducibilityHint_sameRegular ha hb /\ CL_sameConstHeads a b then
                  CL_defeqSpine_FueledM r env depth a b
                else
                  CL_FueledM_pure F)
               (\(r1:bool).
                  if r1 then
                    CL_FueledM_pure CL_DeltaStep_eq
                  else
                    case (CL_unfoldDefinition env a, CL_unfoldDefinition env b) of
                      (SOME (a2:CL_Expr), SOME (b2:CL_Expr)) =>
                          CL_FueledM_bind (r.whnfCore T depth a2)
                            (\(a3:CL_Expr).
                               CL_FueledM_bind (r.whnfCore T depth b2)
                                 (\(b3:CL_Expr). CL_deltaQuick_FueledM mode r depth a3 b3))
                    | (_, _) => CL_FueledM_pure CL_DeltaStep_unknown))
End

(* Lean: ConLeche.lazyDeltaReduction  Kernel_Core.lean:1652 *)
Definition CL_lazyDeltaReduction_CheckM_def:
  (CL_lazyDeltaReduction_CheckM : CL_CheckMode -> bool -> CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    0
    _
    _ =
    CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop")) /\
  (CL_lazyDeltaReduction_CheckM : CL_CheckMode -> bool -> CL_CoreFns_CheckM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (SUC (n:num))
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (CL_defeqOffset_CheckM r depth a b) (\(r1:bool option).
    case r1 of
      SOME (v:bool) => CL_Except_ok (CL_LazyRes_verdict v)
    | NONE =>
          CL_Except_bind (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
               CL_reduceNat_CheckM r env depth a
             else
               CL_Except_ok NONE) (\(r2:CL_Expr option).
          case r2 of
            SOME (a2:CL_Expr) =>
                CL_Except_bind (r.defeq depth a2 b) (\(v:bool). CL_Except_ok (CL_LazyRes_verdict v))
          | NONE =>
                CL_Except_bind (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
                     CL_reduceNat_CheckM r env depth b
                   else
                     CL_Except_ok NONE) (\(r3:CL_Expr option).
                case r3 of
                  SOME (b2:CL_Expr) =>
                      CL_Except_bind (r.defeq depth a b2) (\(v:bool). CL_Except_ok (CL_LazyRes_verdict v))
                | NONE =>
                      CL_Except_bind (CL_lazyDeltaStep_CheckM mode r env depth a b) (\(r4:CL_DeltaStep).
                      case r4 of
                        CL_DeltaStep_cont a' b' =>
                            CL_lazyDeltaReduction_CheckM mode eager r env depth n a' b'
                      | CL_DeltaStep_eq => CL_Except_ok (CL_LazyRes_verdict T)
                      | CL_DeltaStep_diff => CL_Except_ok (CL_LazyRes_verdict F)
                      | CL_DeltaStep_unknown => CL_Except_ok (CL_LazyRes_unknown a b)))))
End

Definition CL_lazyDeltaReduction_FueledM_def:
  (CL_lazyDeltaReduction_FueledM : CL_CheckMode -> bool -> CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    0
    _
    _ =
    CL_FueledM_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop")) /\
  (CL_lazyDeltaReduction_FueledM : CL_CheckMode -> bool -> CL_CoreFns_FueledM -> CL_Env -> num -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, CL_LazyRes) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (SUC (n:num))
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (CL_defeqOffset_FueledM r depth a b)
      (\(r1:bool option).
         case r1 of
           SOME (v:bool) => CL_FueledM_pure (CL_LazyRes_verdict v)
         | NONE =>
               CL_FueledM_bind
                 (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
                    CL_reduceNat_FueledM r env depth a
                  else
                    CL_FueledM_pure NONE)
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (a2:CL_Expr) =>
                          CL_FueledM_bind (r.defeq depth a2 b)
                            (\(v:bool). CL_FueledM_pure (CL_LazyRes_verdict v))
                    | NONE =>
                          CL_FueledM_bind
                            (if eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b then
                               CL_reduceNat_FueledM r env depth b
                             else
                               CL_FueledM_pure NONE)
                            (\(r3:CL_Expr option).
                               case r3 of
                                 SOME (b2:CL_Expr) =>
                                     CL_FueledM_bind (r.defeq depth a b2)
                                       (\(v:bool). CL_FueledM_pure (CL_LazyRes_verdict v))
                               | NONE =>
                                     CL_FueledM_bind (CL_lazyDeltaStep_FueledM mode r env depth a b)
                                       (\(r4:CL_DeltaStep).
                                          case r4 of
                                            CL_DeltaStep_cont a' b' =>
                                                CL_lazyDeltaReduction_FueledM mode eager r env depth n a' b'
                                          | CL_DeltaStep_eq => CL_FueledM_pure (CL_LazyRes_verdict T)
                                          | CL_DeltaStep_diff => CL_FueledM_pure (CL_LazyRes_verdict F)
                                          | CL_DeltaStep_unknown => CL_FueledM_pure (CL_LazyRes_unknown a b)))))
End

(* Lean: ConLeche.lazyDeltaProjReduction  Kernel_Core.lean:1689 *)
Definition CL_lazyDeltaProjReduction_CheckM_def:
  (CL_lazyDeltaProjReduction_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    0
    _
    _ =
    CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop")) /\
  (CL_lazyDeltaProjReduction_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    (SUC (n:num))
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (CL_lazyDeltaStep_CheckM mode r env depth a b) (\(r1:CL_DeltaStep).
    case r1 of
      CL_DeltaStep_cont a' b' => CL_lazyDeltaProjReduction_CheckM mode r env depth sn i n a' b'
    | CL_DeltaStep_eq => CL_Except_ok T
    | CL_DeltaStep_diff =>
          CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i a) (\(r2:CL_Expr option).
          case r2 of
            SOME (x:CL_Expr) =>
                CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i b) (\(r3:CL_Expr option).
                case r3 of SOME (y:CL_Expr) => r.defeq depth x y | NONE => r.defeq depth a b)
          | NONE => r.defeq depth a b)
    | CL_DeltaStep_unknown =>
          CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i a) (\(r2:CL_Expr option).
          case r2 of
            SOME (x:CL_Expr) =>
                CL_Except_bind (CL_reduceProjCore_CheckM mode r env depth sn i b) (\(r3:CL_Expr option).
                case r3 of SOME (y:CL_Expr) => r.defeq depth x y | NONE => r.defeq depth a b)
          | NONE => r.defeq depth a b))
End

Definition CL_lazyDeltaProjReduction_FueledM_def:
  (CL_lazyDeltaProjReduction_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    0
    _
    _ =
    CL_FueledM_throw (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop")) /\
  (CL_lazyDeltaProjReduction_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (sn:CL_Name)
    (i:num)
    (SUC (n:num))
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (CL_lazyDeltaStep_FueledM mode r env depth a b)
      (\(r1:CL_DeltaStep).
         case r1 of
           CL_DeltaStep_cont a' b' => CL_lazyDeltaProjReduction_FueledM mode r env depth sn i n a' b'
         | CL_DeltaStep_eq => CL_FueledM_pure T
         | CL_DeltaStep_diff =>
               CL_FueledM_bind (CL_reduceProjCore_FueledM mode r env depth sn i a)
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (x:CL_Expr) =>
                          CL_FueledM_bind (CL_reduceProjCore_FueledM mode r env depth sn i b)
                            (\(r3:CL_Expr option).
                               case r3 of SOME (y:CL_Expr) => r.defeq depth x y | NONE => r.defeq depth a b)
                    | NONE => r.defeq depth a b)
         | CL_DeltaStep_unknown =>
               CL_FueledM_bind (CL_reduceProjCore_FueledM mode r env depth sn i a)
                 (\(r2:CL_Expr option).
                    case r2 of
                      SOME (x:CL_Expr) =>
                          CL_FueledM_bind (CL_reduceProjCore_FueledM mode r env depth sn i b)
                            (\(r3:CL_Expr option).
                               case r3 of SOME (y:CL_Expr) => r.defeq depth x y | NONE => r.defeq depth a b)
                    | NONE => r.defeq depth a b))
End

(* Lean: ConLeche.defeqProjPair  Kernel_Core.lean:1709 *)
Definition CL_defeqProjPair_CheckM_def:
  (CL_defeqProjPair_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj s1 i1 e1)
    (CL_Expr_proj s2 i2 e2) =
    (if s1 = s2 /\ i1 = i2 then
       CL_lazyDeltaProjReduction_CheckM mode r env depth s1 i1 CL_defeqLoopFuel e1 e2
     else
       CL_Except_ok F) /\
  (CL_defeqProjPair_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_Except_ok F
End

Definition CL_defeqProjPair_FueledM_def:
  (CL_defeqProjPair_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_proj s1 i1 e1)
    (CL_Expr_proj s2 i2 e2) =
    (if s1 = s2 /\ i1 = i2 then
       CL_lazyDeltaProjReduction_FueledM mode r env depth s1 i1 CL_defeqLoopFuel e1 e2
     else
       CL_FueledM_pure F) /\
  (CL_defeqProjPair_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.defeqStuck  Kernel_Core.lean:1720 *)
Definition CL_defeqStuck_CheckM_def:
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit l)
    (CL_Expr_app f x) =
    (case (l, f) of
       (CL_Literal_strVal st, CL_Expr_const cO usO) =>
           (if cO = CL_stringOfListName /\ usO = [] /\ CL_strLitStored env then
              r.defeq depth (CL_strLitToConstructor st) (CL_Expr_app (CL_Expr_const cO usO) x)
            else
              CL_stuckIrrel_CheckM r env depth (CL_Expr_lit (CL_Literal_strVal st))
                (CL_Expr_app (CL_Expr_const cO usO) x))
     | (_, _) => CL_stuckIrrel_CheckM r env depth (CL_Expr_lit l) (CL_Expr_app f x)) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f x)
    (CL_Expr_lit l) =
    (case (l, f) of
       (CL_Literal_strVal st, CL_Expr_const cO usO) =>
           (if cO = CL_stringOfListName /\ usO = [] /\ CL_strLitStored env then
              r.defeq depth (CL_Expr_app (CL_Expr_const cO usO) x) (CL_strLitToConstructor st)
            else
              CL_stuckIrrel_CheckM r env depth (CL_Expr_app (CL_Expr_const cO usO) x)
                (CL_Expr_lit (CL_Literal_strVal st)))
     | (_, _) => CL_stuckIrrel_CheckM r env depth (CL_Expr_app f x) (CL_Expr_lit l)) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar i ty1)
    (CL_Expr_fvar j ty2) =
    (if i = j then
       CL_Except_ok T
     else
       CL_stuckIrrel_CheckM r env depth (CL_Expr_fvar i ty1) (CL_Expr_fvar j ty2)) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us)
    (CL_Expr_const n' us') =
    (if n = n' then
       CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquivList us us')) (\(r1:bool).
       if r1 then
         CL_Except_ok T
       else
         CL_stuckIrrel_CheckM r env depth (CL_Expr_const n us) (CL_Expr_const n' us'))
     else
       CL_stuckIrrel_CheckM r env depth (CL_Expr_const n us) (CL_Expr_const n' us')) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f1 a1)
    (CL_Expr_app f2 a2) =
    (if LENGTH (CL_Expr_getAppArgs (CL_Expr_app f1 a1)) = LENGTH (CL_Expr_getAppArgs (CL_Expr_app f2 a2)) then
       CL_Except_bind (r.defeq depth (CL_Expr_getAppFn (CL_Expr_app f1 a1)) (CL_Expr_getAppFn (CL_Expr_app f2 a2))) (\(r1:bool).
       if r1 then
         CL_Except_bind (CL_defEqList_CheckM r env depth (CL_Expr_getAppArgs (CL_Expr_app f1 a1))
              (CL_Expr_getAppArgs (CL_Expr_app f2 a2))) (\(r2:bool).
         if r2 then
           CL_Except_ok T
         else
           CL_stuckIrrel_CheckM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
       else
         CL_stuckIrrel_CheckM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
     else
       CL_stuckIrrel_CheckM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2)) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty1 body1)
    (b2:CL_Expr) =
    CL_Except_bind (CL_etaCert_CheckM mode r env depth ty1 body1 b2) (\(r1:bool).
    if r1 then CL_Except_ok T else CL_stuckIrrel_CheckM r env depth (CL_Expr_lam ty1 body1) b2) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a1:CL_Expr)
    (CL_Expr_lam ty2 body2) =
    CL_Except_bind (CL_etaCert_CheckM mode r env depth ty2 body2 a1) (\(r1:bool).
    if r1 then CL_Except_ok T else CL_stuckIrrel_CheckM r env depth a1 (CL_Expr_lam ty2 body2)) /\
  (CL_defeqStuck_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (e1:CL_Expr)
    (e2:CL_Expr) =
    CL_stuckIrrel_CheckM r env depth e1 e2
End

Definition CL_defeqStuck_FueledM_def:
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lit l)
    (CL_Expr_app f x) =
    (case (l, f) of
       (CL_Literal_strVal st, CL_Expr_const cO usO) =>
           (if cO = CL_stringOfListName /\ usO = [] /\ CL_strLitStored env then
              r.defeq depth (CL_strLitToConstructor st) (CL_Expr_app (CL_Expr_const cO usO) x)
            else
              CL_stuckIrrel_FueledM r env depth (CL_Expr_lit (CL_Literal_strVal st))
                (CL_Expr_app (CL_Expr_const cO usO) x))
     | (_, _) => CL_stuckIrrel_FueledM r env depth (CL_Expr_lit l) (CL_Expr_app f x)) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f x)
    (CL_Expr_lit l) =
    (case (l, f) of
       (CL_Literal_strVal st, CL_Expr_const cO usO) =>
           (if cO = CL_stringOfListName /\ usO = [] /\ CL_strLitStored env then
              r.defeq depth (CL_Expr_app (CL_Expr_const cO usO) x) (CL_strLitToConstructor st)
            else
              CL_stuckIrrel_FueledM r env depth (CL_Expr_app (CL_Expr_const cO usO) x)
                (CL_Expr_lit (CL_Literal_strVal st)))
     | (_, _) => CL_stuckIrrel_FueledM r env depth (CL_Expr_app f x) (CL_Expr_lit l)) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_fvar i ty1)
    (CL_Expr_fvar j ty2) =
    (if i = j then
       CL_FueledM_pure T
     else
       CL_stuckIrrel_FueledM r env depth (CL_Expr_fvar i ty1) (CL_Expr_fvar j ty2)) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_const n us)
    (CL_Expr_const n' us') =
    (if n = n' then
       CL_FueledM_bind (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquivList us us'))
         (\(r1:bool).
            if r1 then
              CL_FueledM_pure T
            else
              CL_stuckIrrel_FueledM r env depth (CL_Expr_const n us) (CL_Expr_const n' us'))
     else
       CL_stuckIrrel_FueledM r env depth (CL_Expr_const n us) (CL_Expr_const n' us')) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_app f1 a1)
    (CL_Expr_app f2 a2) =
    (if LENGTH (CL_Expr_getAppArgs (CL_Expr_app f1 a1)) = LENGTH (CL_Expr_getAppArgs (CL_Expr_app f2 a2)) then
       CL_FueledM_bind
         (r.defeq depth (CL_Expr_getAppFn (CL_Expr_app f1 a1)) (CL_Expr_getAppFn (CL_Expr_app f2 a2)))
         (\(r1:bool).
            if r1 then
              CL_FueledM_bind
                (CL_defEqList_FueledM r env depth (CL_Expr_getAppArgs (CL_Expr_app f1 a1))
                   (CL_Expr_getAppArgs (CL_Expr_app f2 a2)))
                (\(r2:bool).
                   if r2 then
                     CL_FueledM_pure T
                   else
                     CL_stuckIrrel_FueledM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
            else
              CL_stuckIrrel_FueledM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
     else
       CL_stuckIrrel_FueledM r env depth (CL_Expr_app f1 a1) (CL_Expr_app f2 a2)) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (CL_Expr_lam ty1 body1)
    (b2:CL_Expr) =
    CL_FueledM_bind (CL_etaCert_FueledM mode r env depth ty1 body1 b2)
      (\(r1:bool).
         if r1 then CL_FueledM_pure T else CL_stuckIrrel_FueledM r env depth (CL_Expr_lam ty1 body1) b2) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a1:CL_Expr)
    (CL_Expr_lam ty2 body2) =
    CL_FueledM_bind (CL_etaCert_FueledM mode r env depth ty2 body2 a1)
      (\(r1:bool).
         if r1 then CL_FueledM_pure T else CL_stuckIrrel_FueledM r env depth a1 (CL_Expr_lam ty2 body2)) /\
  (CL_defeqStuck_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (e1:CL_Expr)
    (e2:CL_Expr) =
    CL_stuckIrrel_FueledM r env depth e1 e2
End

(* Lean: ConLeche.defeqLazy  Kernel_Core.lean:1789 *)
Definition CL_defeqLazy_CheckM_def:
  (CL_defeqLazy_CheckM : CL_CheckMode -> bool -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_Except_bind (CL_quickDefEq_CheckM mode r depth a b) (\(r1:bool option).
    case r1 of
      SOME (v:bool) => CL_Except_ok v
    | NONE =>
          CL_Except_bind (CL_propIrrel_CheckM r env depth a b) (\(r2:bool).
          if r2 then
            CL_Except_ok T
          else
            CL_Except_bind (r.whnfCore T depth a) (\(a':CL_Expr).
            CL_Except_bind (r.whnfCore T depth b) (\(b':CL_Expr).
            CL_Except_bind (CL_quickDefEq_CheckM mode r depth a' b') (\(r3:bool option).
            case r3 of
              SOME (v:bool) => CL_Except_ok v
            | NONE =>
                  CL_Except_bind (CL_lazyDeltaReduction_CheckM mode eager r env depth CL_defeqLoopFuel a' b') (\(r4:CL_LazyRes).
                  case r4 of
                    CL_LazyRes_verdict v => CL_Except_ok v
                  | CL_LazyRes_unknown a1 b1 =>
                        CL_Except_bind (CL_defeqProjPair_CheckM mode r env depth a1 b1) (\(r5:bool).
                        if r5 then
                          CL_Except_ok T
                        else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
                          CL_defeqStuck_CheckM mode r env depth a1 b1
                        else
                          CL_Except_bind (r.whnfCore F depth a1) (\(a2:CL_Expr).
                          CL_Except_bind (r.whnfCore F depth b1) (\(b2:CL_Expr).
                          if a2 = a1 /\ b2 = b1 then
                            CL_defeqStuck_CheckM mode r env depth a1 b1
                          else
                            r.defeq depth a2 b2)))))))))
End

Definition CL_defeqLazy_FueledM_def:
  (CL_defeqLazy_FueledM : CL_CheckMode -> bool -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    CL_FueledM_bind (CL_quickDefEq_FueledM mode r depth a b)
      (\(r1:bool option).
         case r1 of
           SOME (v:bool) => CL_FueledM_pure v
         | NONE =>
               CL_FueledM_bind (CL_propIrrel_FueledM r env depth a b)
                 (\(r2:bool).
                    if r2 then
                      CL_FueledM_pure T
                    else
                      CL_FueledM_bind (r.whnfCore T depth a)
                        (\(a':CL_Expr).
                           CL_FueledM_bind (r.whnfCore T depth b)
                             (\(b':CL_Expr).
                                CL_FueledM_bind (CL_quickDefEq_FueledM mode r depth a' b')
                                  (\(r3:bool option).
                                     case r3 of
                                       SOME (v:bool) => CL_FueledM_pure v
                                     | NONE =>
                                           CL_FueledM_bind
                                             (CL_lazyDeltaReduction_FueledM mode eager r env depth
                                                CL_defeqLoopFuel
                                                a'
                                                b')
                                             (\(r4:CL_LazyRes).
                                                case r4 of
                                                  CL_LazyRes_verdict v => CL_FueledM_pure v
                                                | CL_LazyRes_unknown a1 b1 =>
                                                      CL_FueledM_bind
                                                        (CL_defeqProjPair_FueledM mode r env depth a1 b1)
                                                        (\(r5:bool).
                                                           if r5 then
                                                             CL_FueledM_pure T
                                                           else if ~CL_Expr_headIsProj a1 /\
                                                              ~CL_Expr_headIsProj b1 then
                                                             CL_defeqStuck_FueledM mode r env depth a1 b1
                                                           else
                                                             CL_FueledM_bind (r.whnfCore F depth a1)
                                                               (\(a2:CL_Expr).
                                                                  CL_FueledM_bind (r.whnfCore F depth b1)
                                                                    (\(b2:CL_Expr).
                                                                       if a2 = a1 /\ b2 = b1 then
                                                                         CL_defeqStuck_FueledM mode r env
                                                                           depth
                                                                           a1
                                                                           b1
                                                                       else
                                                                         r.defeq depth a2 b2)))))))))
End

(* Lean: ConLeche.defeqBody  Kernel_Core.lean:1842 *)
Definition CL_defeqBody_CheckM_def:
  (CL_defeqBody_CheckM : CL_CheckMode -> bool -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_Except_ok T
    else
      case CL_ctorTargetFor env eager a b of
        SOME (c:CL_Name) =>
            CL_Except_bind (r.whnf depth a) (\(w:CL_Expr).
            case CL_ctorHeadAgainst env c w of
              SOME T => CL_defeqLazy_CheckM mode eager r env depth w b
            | SOME F => CL_Except_ok F
            | NONE => CL_defeqLazy_CheckM mode eager r env depth a b)
      | NONE =>
            (case CL_ctorTargetFor env eager b a of
               SOME (c:CL_Name) =>
                   CL_Except_bind (r.whnf depth b) (\(w:CL_Expr).
                   case CL_ctorHeadAgainst env c w of
                     SOME T => CL_defeqLazy_CheckM mode eager r env depth a w
                   | SOME F => CL_Except_ok F
                   | NONE => CL_defeqLazy_CheckM mode eager r env depth a b)
             | NONE => CL_defeqLazy_CheckM mode eager r env depth a b)
End

Definition CL_defeqBody_FueledM_def:
  (CL_defeqBody_FueledM : CL_CheckMode -> bool -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if a = b then
      CL_FueledM_pure T
    else
      case CL_ctorTargetFor env eager a b of
        SOME (c:CL_Name) =>
            CL_FueledM_bind (r.whnf depth a)
              (\(w:CL_Expr).
                 case CL_ctorHeadAgainst env c w of
                   SOME T => CL_defeqLazy_FueledM mode eager r env depth w b
                 | SOME F => CL_FueledM_pure F
                 | NONE => CL_defeqLazy_FueledM mode eager r env depth a b)
      | NONE =>
            (case CL_ctorTargetFor env eager b a of
               SOME (c:CL_Name) =>
                   CL_FueledM_bind (r.whnf depth b)
                     (\(w:CL_Expr).
                        case CL_ctorHeadAgainst env c w of
                          SOME T => CL_defeqLazy_FueledM mode eager r env depth a w
                        | SOME F => CL_FueledM_pure F
                        | NONE => CL_defeqLazy_FueledM mode eager r env depth a b)
             | NONE => CL_defeqLazy_FueledM mode eager r env depth a b)
End

(* Lean: ConLeche.coreKnot  Kernel_Core.lean:1888 *)
Definition CL_coreKnot_CheckM_def:
  (CL_coreKnot_CheckM : CL_CheckMode -> bool -> CL_Env -> (CL_CoreFns_CheckM -> CL_CoreFns_CheckM) -> num -> CL_CoreFns_CheckM)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (wrap:CL_CoreFns_CheckM -> CL_CoreFns_CheckM)
    0 =
    <| whnfCore := (\(x:bool) (x1:num) (x2:CL_Expr).
                    CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))) ;
       whnf := (\(x:num) (x1:CL_Expr).
                CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))) ;
       infer := (\(x:num) (x1:CL_Expr).
                 CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))) ;
       defeq := (\(x:num) (x1:CL_Expr) (x2:CL_Expr).
                 CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))) ;
       defeqE := (\(x:num) (x1:CL_Expr) (x2:CL_Expr).
                  CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))) ;
       inferIO := (\(x:num) (x1:CL_Expr).
                   CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))) |> /\
  (CL_coreKnot_CheckM : CL_CheckMode -> bool -> CL_Env -> (CL_CoreFns_CheckM -> CL_CoreFns_CheckM) -> num -> CL_CoreFns_CheckM)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (wrap:CL_CoreFns_CheckM -> CL_CoreFns_CheckM)
    (SUC (fuel:num)) =
    wrap
      <| whnfCore := (\(c:bool) (d:num) (e:CL_Expr).
                      CL_whnfCoreBody_CheckM mode (CL_coreKnot_CheckM mode eager env wrap fuel) env c d e) ;
         whnf := (\(d:num) (e:CL_Expr).
                  CL_whnfBody_CheckM (CL_coreKnot_CheckM mode eager env wrap fuel) env d e) ;
         infer := (\(d:num) (e:CL_Expr).
                   CL_inferBody_CheckM (CL_coreKnot_CheckM mode eager env wrap fuel) env d e) ;
         defeq := (\(d:num) (a:CL_Expr) (b:CL_Expr).
                   CL_defeqBody_CheckM mode eager (CL_coreKnot_CheckM mode eager env wrap fuel) env d a b) ;
         defeqE := (\(d:num) (a:CL_Expr) (b:CL_Expr).
                    CL_defeqBody_CheckM mode T (CL_coreKnot_CheckM mode T env wrap fuel) env d a b) ;
         inferIO := (\(d:num) (e:CL_Expr).
                     CL_inferBodyIO_CheckM
                       (CL_CoreFns_ioView_CheckM (CL_coreKnot_CheckM mode eager env wrap fuel))
                       env
                       d
                       e) |>
End
