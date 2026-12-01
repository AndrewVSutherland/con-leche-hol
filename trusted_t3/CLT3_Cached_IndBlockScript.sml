Theory CLT3_Cached_IndBlock
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_IndPass CLT3_Cached_IndPositivity CLT3_Cached_IndRec CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.classKeyCanonC  ConLeche/Cached/IndBlock.lean:258-260 *)
Definition CL_Cached_classKeyCanonC_def:
  CL_Cached_classKeyCanonC params (k:CL_ClassKey) =
    (<| ind := k.ind ; lvls := k.lvls ; ds := MAP (CL_Cached_targetCanonParamsC params) k.ds |> : CL_ClassKey)
End

(* Lean: ConLeche.Cached.classKeyOfC  ConLeche/Cached/IndBlock.lean:262-268 *)
Definition CL_Cached_classKeyOfC_def:
  (CL_Cached_classKeyOfC : num -> CL_Expr list -> CL_ClassKey -> CL_Cached_CState -> (CL_CheckError, CL_ClassKey # CL_Cached_CState) CL_Except)
    nP
    params
    (k:CL_ClassKey) =
    let k1 = CL_Cached_classKeyCanonC params k in
    let xdo_jp = (\xr. CL_StateT_pure k1) in
    if EVERY (\x. CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= nP) k1.ds then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str "target rec: the major's parameters mention more than the recursor's parameters"))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.targetOutsideInstC  ConLeche/Cached/IndBlock.lean:270-285 *)
Definition CL_Cached_targetOutsideInstC_def:
  CL_Cached_targetOutsideInstC mode (fe:CL_FEnv) II us ds =
    case CL_FEnv_findQ fe II of
      SOME (CL_ConstantInfo_indInfo cvI capsI) =>
          CL_StateT_bind (CL_Cached_familyTelescopeC mode fe cvI capsI) (\tyI.
          case CL_Expr_instPisWithC ds (CL_Expr_instLevelParams cvI.levelParams us tyI) of
            SOME ty =>
                (let (ibs, s) = CL_Expr_piBinders ty in
                 case s of
                   CL_Expr_sort s1 => CL_StateT_pure (LENGTH ibs, s1)
                 | _ =>
                       CL_StateT_throw
                         (CL_CheckError_invalid
                            (CL_Str
                               "target rec: the major's type former is not a telescope ending in a sort (official: type expected)")))
          | _ =>
                CL_StateT_throw
                  (CL_CheckError_invalid
                     (CL_Str
                        "target rec: the major's type former does not bind its parameters (official: ill-formed inductive type)")))
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid (CL_Str "target rec: the recursor's major is not a stored inductive"))
End

(* Lean: ConLeche.Cached.targetMajorOfC  ConLeche/Cached/IndBlock.lean:287-323 *)
Definition CL_Cached_targetMajorOfC_def:
  CL_Cached_targetMajorOfC mode (fe:CL_FEnv) (p:CL_BlockShape) pfvs fvs mty =
    let args = CL_Expr_getAppArgsC mty in
    case CL_Expr_getAppFn mty of
      CL_Expr_const II us =>
          (case CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p) of
             SOME t =>
                 CL_StateT_bind (CL_unwrapOr (oEL t p.members) (CL_CheckError_internal (CL_Str "target rec: member"))) (\(ms:CL_MemberShape).
                 let xdo_jp = (\xr.
                          CL_StateT_pure
                            (<| ind := II ; lvls := us ; ds := TAKE p.nP fvs ; nPc := p.nP ; nIdx := ms.nIdx ; ctors := ms.ctors ; member := SOME t ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                 if us = MAP CL_Level_param (CL_BlockShape_lps p) /\ TAKE p.nP args = TAKE p.nP fvs then
                   xdo_jp ()
                 else
                   CL_StateT_bind (CL_StateT_throw
                        (CL_CheckError_invalid
                           (CL_Str
                              "target rec: the recursor's major premise is not the member at its parameters and its index binders"))) (\xr.
                   xdo_jp xr))
           | NONE =>
                 (let xdo_jp = (\xr.
                           case CL_targetCtorsOf fe II of
                             SOME (nPc, (ctors:(CL_ConstantVal # num) list)) =>
                                 (let ds = TAKE nPc args in
                                  let xdo_jp = (\xr1.
                                           let xdo_jp = (\xr2.
                                                    CL_StateT_bind (CL_Cached_targetOutsideInstC mode fe II us ds) (\xx.
                                                    let (nIdx, sI) = xx in
                                                    CL_StateT_bind (CL_liftFueled (CL_Str "level comparison")
                                                         (CL_Level_isEquiv sI p.resSort)) (\r.
                                                    let xdo_jp = (\xr3.
                                                             CL_StateT_pure
                                                               (<| ind := II ; lvls := us ; ds := ds ; nPc := nPc ; nIdx := nIdx ; ctors := ctors ; member := NONE ; nfs := [] ; pfvs := pfvs |> : CL_TargetMajor)) in
                                                    if r then
                                                      xdo_jp ()
                                                    else
                                                      CL_StateT_bind (CL_StateT_throw
                                                           (CL_CheckError_invalid
                                                              (CL_Str
                                                                 "target rec: the recursor's major lives in another universe than the block (Q1)"))) (\xr3.
                                                      xdo_jp xr3)))) in
                                           if EXISTS
                                                (\x. CL_Expr_nestOccC (CL_BlockShape_memberNames p) 0 0 x)
                                                ds then
                                             xdo_jp ()
                                           else
                                             CL_StateT_bind (CL_StateT_throw
                                                  (CL_CheckError_invalid
                                                     [CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 39;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 106;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 112;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 98;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 107;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 40;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 102;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 103;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 104;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 120;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 97;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 121;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 111;
                                                      CL_Char_ofNat 114;
                                                      CL_Char_ofNat 58;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 108;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 109;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 117;
                                                      CL_Char_ofNat 99;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 118;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 44;
                                                      CL_Char_ofNat 32;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 105;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 95;
                                                      CL_Char_ofNat 110;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 115;
                                                      CL_Char_ofNat 116;
                                                      CL_Char_ofNat 101;
                                                      CL_Char_ofNat 100;
                                                      CL_Char_ofNat 96;
                                                      CL_Char_ofNat 41])) (\xr2.
                                             xdo_jp xr2)) in
                                  if LENGTH ds = nPc /\
                                     EVERY (\x. CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) ds then
                                    xdo_jp ()
                                  else
                                    CL_StateT_bind (CL_StateT_throw
                                         (CL_CheckError_invalid
                                            (CL_Str
                                               "target rec: the major's parameters mention more than the recursor's parameters"))) (\xr1.
                                    xdo_jp xr1))
                           | _ =>
                                 CL_StateT_throw
                                   (CL_CheckError_invalid
                                      (CL_Str "target rec: the recursor's major is not a stored inductive"))) in
                  if II = CL_quotName then
                    CL_StateT_bind (CL_StateT_throw
                         (CL_CheckError_invalid
                            (CL_Str "target rec: the recursor's major is Quot, which is no inductive"))) (\xr.
                    xdo_jp xr)
                  else
                    xdo_jp ()))
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "target rec: the recursor's major premise is not an inductive's application"))
End

(* Lean: ConLeche.Cached.targetPinTysC  ConLeche/Cached/IndBlock.lean:325-330 *)
Definition CL_Cached_targetPinTysC_def:
  CL_Cached_targetPinTysC mode (fe:CL_FEnv) d [] = CL_StateT_pure () /\
  CL_Cached_targetPinTysC mode (fe:CL_FEnv) d (x :: xs) =
    CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F d x) (\xx.
    CL_Cached_targetPinTysC mode fe d xs)
End

(* Lean: ConLeche.Cached.targetMajorPinsC  ConLeche/Cached/IndBlock.lean:332-337 *)
Definition CL_Cached_targetMajorPinsC_def:
  CL_Cached_targetMajorPinsC mode (fe:CL_FEnv) rP (M:CL_TargetMajor) =
    if IS_NONE M.member then
      CL_StateT_bind (CL_Cached_targetPinTysC mode fe rP M.ds) (\xr.
      CL_Cached_familyKeyCheckC mode fe (CL_FEnv_findQ fe) rP M.ind M.lvls M.ds)
    else
      CL_StateT_pure ()
End

(* Lean: ConLeche.Cached.classMajorsC  ConLeche/Cached/IndBlock.lean:339-347 *)
Definition CL_Cached_classMajorsC_def:
  CL_Cached_classMajorsC mode (fe:CL_FEnv) (p:CL_BlockShape) pfvs [] = CL_StateT_pure [] /\
  CL_Cached_classMajorsC mode (fe:CL_FEnv) (p:CL_BlockShape) pfvs
    ((key:CL_ClassKey) :: (keys:CL_ClassKey list)) =
    CL_StateT_bind (CL_Cached_targetMajorOfC mode fe p pfvs pfvs (CL_Expr_mkAppN (CL_Expr_const key.ind key.lvls) key.ds)) (\(M:CL_TargetMajor).
    CL_StateT_bind (CL_Cached_targetMajorPinsC mode fe p.nP M) (\xr.
    CL_StateT_bind (CL_Cached_classMajorsC mode fe p pfvs keys) (\(Ms:CL_TargetMajor list).
    CL_StateT_pure (M :: Ms))))
End

(* Lean: ConLeche.Cached.classReadMinorC  ConLeche/Cached/IndBlock.lean:201-223 *)
Definition CL_Cached_classReadMinorC_def:
  CL_Cached_classReadMinorC nP motPos d dom =
    let n = LENGTH (FST (CL_Expr_piBinders dom)) in
    case CL_openPisAtFvarsC n dom d of
      NONE => NONE
    | SOME xx =>
          (let (fvs, concl) = xx in
           case CL_Expr_getAppFn concl of
             CL_Expr_fvar p _ =>
                 (case CL_classOfMotiveVar nP motPos p of
                    NONE => NONE
                  | SOME c =>
                        (case CL_List_getLastQ (CL_Expr_getAppArgsC concl) of
                           NONE => NONE
                         | SOME r =>
                               (case CL_Expr_getAppFn r of
                                  CL_Expr_const CC _ =>
                                      (let ihs = CL_List_filterMap
                                               (\q.
                                                  case CL_Expr_getAppFn (CL_Expr_piResult (CL_Expr_fvarTypeD (CL_List_getD fvs q CL_instInhabitedExpr))) of
                                                    CL_Expr_fvar p' _ =>
                                                        (case CL_classOfMotiveVar nP motPos p' of
                                                           SOME t =>
                                                               (case CL_List_getLastQ (CL_Expr_getAppArgsC (CL_Expr_piResult (CL_Expr_fvarTypeD (CL_List_getD fvs q CL_instInhabitedExpr)))) of
                                                                  SOME a =>
                                                                      (case CL_Expr_getAppFn a of
                                                                         CL_Expr_fvar f _ =>
                                                                             (if d <= f then
                                                                                SOME (f - d, t)
                                                                              else
                                                                                NONE)
                                                                       | _ => NONE)
                                                                | NONE => NONE)
                                                         | NONE => NONE)
                                                  | _ => NONE)
                                               (COUNT_LIST (LENGTH fvs)) in
                                       SOME (CL_ClassSlot_minor c CC ihs))
                                | _ => NONE)))
           | _ => NONE)
End

(* Lean: ConLeche.Cached.classReadSlotsC  ConLeche/Cached/IndBlock.lean:225-240 *)
Definition CL_Cached_classReadSlotsC_def:
  CL_Cached_classReadSlotsC nPc np 0 _ _ _ = SOME [] /\
  CL_Cached_classReadSlotsC nPc np (SUC n) motPos d (CL_Expr_forallE dom body) =
    (let xdo_jp = (\slot.
              let motPos' = (case slot of CL_ClassSlot_motive _ => motPos ++ [d - np] | _ => motPos) in
              case CL_Cached_classReadSlotsC nPc np n motPos' (d + 1) (CL_Expr_instantiate1C body (CL_Expr_fvar d dom) 0) of
                NONE => NONE
              | SOME rest => SOME (slot :: rest)) in
     case CL_Expr_piResult dom of
       CL_Expr_sort _ =>
           (let (bs, _) = CL_Expr_piBinders dom in
            case CL_List_getLastQ bs of
              NONE => NONE
            | SOME mdom =>
                  (case CL_Expr_getAppFn mdom of
                     CL_Expr_const II us =>
                         (case SOME (CL_ClassSlot_motive (<| ind := II ; lvls := us ; ds := TAKE (nPc II) (CL_Expr_getAppArgsC mdom) |> : CL_ClassKey)) of
                            NONE => NONE
                          | SOME slot => xdo_jp slot)
                   | _ => (case NONE of NONE => NONE | SOME slot => xdo_jp slot)))
     | _ => (case CL_Cached_classReadMinorC np motPos d dom of NONE => NONE | SOME slot => xdo_jp slot)) /\
  CL_Cached_classReadSlotsC nPc np (SUC _) _ _ _ = NONE
End

(* Lean: ConLeche.Cached.classReadC  ConLeche/Cached/IndBlock.lean:242-254 *)
Definition CL_Cached_classReadC_def:
  CL_Cached_classReadC nP nPc recs =
    case CL_List_headQ recs of
      NONE => NONE
    | SOME rc0 =>
          (case CL_openPisAtFvarsC nP rc0.cvR.type 0 of
             NONE => NONE
           | SOME xx =>
                 (let (_, body) = xx in
                  case CL_Cached_classReadSlotsC nPc nP (rc0.rP - nP) [] nP body of
                    NONE => NONE
                  | SOME slots =>
                        (let motPos = FILTER (\s. case oEL s slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
                                 (COUNT_LIST (LENGTH slots)) in
                         case CL_List_mapM_opt (\rc. case CL_openPisAtFvarsC (rc.mI + 1) rc.cvR.type 0 of NONE => NONE | SOME xx1 => (let (_, concl) = xx1 in case CL_Expr_getAppFn concl of CL_Expr_fvar p _ => CL_classOfMotiveVar nP motPos p | _ => NONE)) recs of
                           NONE => NONE
                         | SOME recCls => SOME (<| slots := slots ; recCls := recCls |> : CL_ClassRead))))
End

(* Lean: ConLeche.Cached.checkBlockClassesC  ConLeche/Cached/IndBlock.lean:349-361 *)
Definition CL_Cached_checkBlockClassesC_def:
  CL_Cached_checkBlockClassesC mode (fe1:CL_FEnv) (p:CL_BlockShape) params =
    CL_StateT_bind (CL_unwrapOr (CL_Cached_classReadC p.nP (CL_classNPcOf p fe1) p.recs)
         (CL_CheckError_invalid
            (CL_Str
               "generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"))) (\(rd:CL_ClassRead).
    CL_StateT_bind (CL_List_mapM_st (CL_Cached_classKeyOfC p.nP params) (CL_ClassRead_classes rd)) (\(keys:CL_ClassKey list).
    CL_StateT_bind (CL_Cached_classMajorsC mode fe1 p params keys) (\(Ms:CL_TargetMajor list).
    let xdo_jp = (\xr. CL_StateT_pure (rd, Ms)) in
    if EVERY (\t. LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms) = 1)
         (COUNT_LIST (CL_BlockShape_k p)) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str
                 "generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"))) (\xr.
      xdo_jp xr))))
End

(* Lean: ConLeche.Cached.checkStructDomsAtC  ConLeche/Cached/IndBlock.lean:117-125 *)
Definition CL_Cached_checkStructDomsAtC_def:
  CL_Cached_checkStructDomsAtC mode (fe:CL_FEnv) off fvs doms 0 = CL_StateT_pure () /\
  CL_Cached_checkStructDomsAtC mode (fe:CL_FEnv) off fvs doms (SUC j) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "direct structure: domain index"))) (\a.
    CL_StateT_bind (CL_unwrapOr (oEL j doms) (CL_CheckError_internal (CL_Str "direct structure: domain index"))) (\b.
    CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel (off + j) (CL_Expr_fvarTypeD a) b) (\r.
    let xdo_jp = (\xr. CL_Cached_checkStructDomsAtC mode fe off fvs doms j) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "direct structure: binder domain mismatch"))) (\xr.
      xdo_jp xr))))
End

(* Lean: ConLeche.Cached.checkStructFieldSortsC  ConLeche/Cached/IndBlock.lean:127-142 *)
Definition CL_Cached_checkStructFieldSortsC_def:
  CL_Cached_checkStructFieldSortsC mode (fe:CL_FEnv) isProp large s nP fvs idxArgs 0 = CL_StateT_pure () /\
  CL_Cached_checkStructFieldSortsC mode (fe:CL_FEnv) isProp large s nP fvs idxArgs (SUC j) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "direct sum: field index"))) (\fv.
    CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F (nP + j) (CL_Expr_fvarTypeD fv)) (\ty.
    CL_StateT_bind (CL_Cached_ensureSortI mode fe F CL_checkFuel (nP + j) ty) (\u.
    let xdo_jp = (\xr. CL_Cached_checkStructFieldSortsC mode fe isProp large s nP fvs idxArgs j) in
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

(* Lean: ConLeche.Cached.checkSumCtorC  ConLeche/Cached/IndBlock.lean:144-170 *)
Definition CL_Cached_checkSumCtorC_def:
  CL_Cached_checkSumCtorC mode (fe0:CL_FEnv) (fe:CL_FEnv) TT lps nP nIdx resSort isProp large
    (cvC:CL_ConstantVal)
    nF
    (cvTa:CL_ConstantVal) =
    CL_StateT_bind (CL_Cached_checkConstantValC mode fe cvC F F F) (\xr.
    CL_StateT_bind (CL_unwrapOr (CL_Expr_stripPis (nP + nF) cvC.type)
         (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope"))) (\xx.
    let (_, cbody) = xx in
    let xdo_jp = (\xr1.
             CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC nP cvC.type 0)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: constructor telescope"))) (\cq.
             CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC nP cvTa.type 0)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: type former telescope"))) (\tq.
             CL_StateT_bind (CL_Cached_checkStructDomsAtC mode fe 0 (FST cq) (MAP CL_Expr_fvarTypeD (FST tq)) nP) (\xr2.
             CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC nF (SND cq) nP)
                  (CL_CheckError_notImplemented (CL_Str "direct sum: constructor field telescope"))) (\xq.
             let args = CL_Expr_getAppArgsC (SND xq) in
             let xdo_jp = (\xr3.
                      let xdo_jp = (\xr4.
                               let xdo_jp = (\xr5.
                                        CL_Cached_checkStructFieldSortsC mode fe isProp large resSort nP
                                          (FST xq)
                                          (DROP nP args)
                                          nF) in
                               if EVERY (\e. CL_Cached_constsResolveFC fe0 e) (DROP nP args) then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (CL_Str "direct sum: index expression mentions the block"))) (\xr5.
                                 xdo_jp xr5)) in
                      if EVERY (\x. CL_Cached_constsResolveFC fe0 (CL_Expr_fvarTypeD x)) (FST xq) then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_notImplemented
                                (CL_Str "direct sum: field domain after the block"))) (\xr4.
                        xdo_jp xr4)) in
             if (CL_Expr_getAppFn (SND xq) = CL_Expr_const TT (MAP CL_Level_param lps) /\
                 TAKE nP args = FST cq) /\
                LENGTH args = nP + nIdx then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_notImplemented (CL_Str "direct sum: opened constructor residual"))) (\xr3.
               xdo_jp xr3)))))) in
    if CL_structCtorResidOk TT lps nP nF nIdx cbody then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "direct sum: invalid constructor return type"))) (\xr1.
      xdo_jp xr1)))
End

(* Lean: ConLeche.Cached.checkSumCtorsC  ConLeche/Cached/IndBlock.lean:172-179 *)
Definition CL_Cached_checkSumCtorsC_def:
  CL_Cached_checkSumCtorsC mode (fe0:CL_FEnv) (fe:CL_FEnv) TT lps nP nIdx resSort isProp large
    (cvTa:CL_ConstantVal)
    [] =
    CL_StateT_pure () /\
  CL_Cached_checkSumCtorsC mode (fe0:CL_FEnv) (fe:CL_FEnv) TT lps nP nIdx resSort isProp large
    (cvTa:CL_ConstantVal)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_StateT_bind (CL_Cached_checkSumCtorC mode fe0 fe TT lps nP nIdx resSort isProp large (FST c) (SND c) cvTa) (\xr.
    CL_Cached_checkSumCtorsC mode fe0 fe TT lps nP nIdx resSort isProp large cvTa cs)
End

(* Lean: ConLeche.Cached.checkBlockCtorsC  ConLeche/Cached/IndBlock.lean:181-187 *)
Definition CL_Cached_checkBlockCtorsC_def:
  CL_Cached_checkBlockCtorsC mode (fe0:CL_FEnv) (fe:CL_FEnv) (p:CL_BlockShape) [] = CL_StateT_pure () /\
  CL_Cached_checkBlockCtorsC mode (fe0:CL_FEnv) (fe:CL_FEnv) (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind (CL_Cached_checkSumCtorsC mode fe0 fe ms.cvT.name (CL_BlockShape_lps p) p.nP ms.nIdx p.resSort p.isProp
         p.large
         ms.cvT
         ms.ctors) (\xr.
    CL_Cached_checkBlockCtorsC mode fe0 fe p rest)
End

(* Lean: ConLeche.Cached.checkBlockDomsAtC  ConLeche/Cached/IndBlock.lean:76-84 *)
Definition CL_Cached_checkBlockDomsAtC_def:
  CL_Cached_checkBlockDomsAtC mode (fe:CL_FEnv) off fvs doms 0 = CL_StateT_pure () /\
  CL_Cached_checkBlockDomsAtC mode (fe:CL_FEnv) off fvs doms (SUC j) =
    CL_StateT_bind (CL_unwrapOr (oEL j fvs) (CL_CheckError_internal (CL_Str "block: domain index"))) (\a.
    CL_StateT_bind (CL_unwrapOr (oEL j doms) (CL_CheckError_internal (CL_Str "block: domain index"))) (\b.
    CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel (off + j) (CL_Expr_fvarTypeD a) b) (\r.
    let xdo_jp = (\xr. CL_Cached_checkBlockDomsAtC mode fe off fvs doms j) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\xr.
      xdo_jp xr))))
End

(* Lean: ConLeche.Cached.checkBlockAgreeC  ConLeche/Cached/IndBlock.lean:86-101 *)
Definition CL_Cached_checkBlockAgreeC_def:
  CL_Cached_checkBlockAgreeC mode (fe:CL_FEnv) nP (cvTa0:CL_ConstantVal) s0 [] = CL_StateT_pure () /\
  CL_Cached_checkBlockAgreeC mode (fe:CL_FEnv) nP (cvTa0:CL_ConstantVal) s0
    (((cvTa:CL_ConstantVal), s) :: (rest:(CL_ConstantVal # CL_Level) list)) =
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC nP cvTa0.type 0)
         (CL_CheckError_internal (CL_Str "block: type former telescope"))) (\tq0.
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC nP cvTa.type 0)
         (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\tq.
    let xdo_jp = (\xr.
             CL_StateT_bind (CL_Cached_checkBlockDomsAtC mode fe 0 (FST tq) (MAP CL_Expr_fvarTypeD (FST tq0)) nP) (\xr1.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv s s0)) (\r.
             let xdo_jp = (\xr2. CL_Cached_checkBlockAgreeC mode fe nP cvTa0 s0 rest) in
             if r then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid (CL_Str "mutually inductive types must live in the same universe"))) (\xr2.
               xdo_jp xr2)))) in
    if LENGTH (FST tq) = LENGTH (FST tq0) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "parameters of all inductive datatypes must match"))) (\xr.
      xdo_jp xr)))
End

(* Lean: ConLeche.Cached.checkBlockTeleC  ConLeche/Cached/IndBlock.lean:56-65 *)
Definition CL_Cached_checkBlockTeleC_def:
  CL_Cached_checkBlockTeleC mode (fe:CL_FEnv) nP (ms:CL_MemberShape) =
    CL_StateT_bind (CL_Cached_checkConstantValC mode fe ms.cvT F F F) (\xr.
    CL_StateT_bind (CL_checkSumTele (nP + ms.nIdx) ms.cvT) (\(xx:CL_ConstantVal # CL_Level).
    let ((cvTa:CL_ConstantVal), s) = xx in
    CL_StateT_bind (CL_unwrapOr (CL_Expr_stripPis (nP + ms.nIdx) cvTa.type)
         (CL_CheckError_internal (CL_Str "direct sum: type former telescope"))) (\xx1.
    let (_, tbody) = xx1 in
    let xdo_jp = (\xr1. CL_StateT_pure (cvTa, s)) in
    if tbody = CL_Expr_sort s then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_internal (CL_Str "direct sum: type former result sort"))) (\xr1.
      xdo_jp xr1))))
End

(* Lean: ConLeche.Cached.checkBlockTelesC  ConLeche/Cached/IndBlock.lean:67-74 *)
Definition CL_Cached_checkBlockTelesC_def:
  CL_Cached_checkBlockTelesC mode (fe:CL_FEnv) nP [] = CL_StateT_pure [] /\
  CL_Cached_checkBlockTelesC mode (fe:CL_FEnv) nP ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind (CL_Cached_checkBlockTeleC mode fe nP ms) (\(r:CL_ConstantVal # CL_Level).
    CL_StateT_bind (CL_Cached_checkBlockTelesC mode fe nP rest) (\(rs:(CL_ConstantVal # CL_Level) list).
    CL_StateT_pure (r :: rs)))
End

(* Lean: ConLeche.Cached.consBlockIndsF  ConLeche/Cached/IndBlock.lean:42-47 *)
Definition CL_Cached_consBlockIndsF_def:
  CL_Cached_consBlockIndsF (p1:CL_BlockShape) isRec [] _ (fe:CL_FEnv) = fe /\
  CL_Cached_consBlockIndsF (p1:CL_BlockShape) isRec ((cvTa:CL_ConstantVal) :: (rest:CL_ConstantVal list)) i
    (fe:CL_FEnv) =
    CL_Cached_consBlockIndsF p1 isRec rest (i + 1)
      (CL_FEnv_push fe (CL_ConstantInfo_indInfo cvTa (CL_blockCapsAt p1 i isRec)))
End

(* Lean: ConLeche.Cached.checkBlockIndsC  ConLeche/Cached/IndBlock.lean:103-113 *)
Definition CL_Cached_checkBlockIndsC_def:
  CL_Cached_checkBlockIndsC mode (fe:CL_FEnv) (p:CL_BlockShape) isRec =
    case p.members of
      [] => CL_StateT_throw (CL_CheckError_internal (CL_Str "block: no type former"))
    | (ms0:CL_MemberShape) :: (rest:CL_MemberShape list) =>
          CL_StateT_bind (CL_Cached_checkBlockTeleC mode fe p.nP ms0) (\(xx:CL_ConstantVal # CL_Level).
          let ((cvTa0:CL_ConstantVal), s0) = xx in
          CL_StateT_bind (CL_Cached_checkBlockTelesC mode fe p.nP rest) (\(cvs:(CL_ConstantVal # CL_Level) list).
          CL_StateT_bind (CL_Cached_checkBlockAgreeC mode fe p.nP cvTa0 s0 cvs) (\xr.
          let p1 = CL_BlockShape_withSort p s0 in
          CL_StateT_pure
            (CL_Cached_consBlockIndsF p1 isRec (MAP (\(x:CL_MemberShape). x.declared) p.members) 0 fe, p1))))
End

(* Lean: ConLeche.Cached.checkBlockIdxSortsC  ConLeche/Cached/IndBlock.lean:189-197 *)
Definition CL_Cached_checkBlockIdxSortsC_def:
  CL_Cached_checkBlockIdxSortsC mode (fe1:CL_FEnv) (p:CL_BlockShape) [] = CL_StateT_pure () /\
  CL_Cached_checkBlockIdxSortsC mode (fe1:CL_FEnv) (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC (p.nP + ms.nIdx) ms.cvT.type 0)
         (CL_CheckError_internal (CL_Str "direct rec: type former telescope"))) (\tq.
    CL_StateT_bind (CL_Cached_checkStructFieldSortsIC mode fe1 T F p.resSort p.nP (DROP p.nP (FST tq)) [] ms.nIdx) (\xr.
    CL_Cached_checkBlockIdxSortsC mode fe1 p rest))
End

(* Lean: ConLeche.Cached.consSumCtorsF  ConLeche/Cached/IndBlock.lean:37-40 *)
Definition CL_Cached_consSumCtorsF_def:
  CL_Cached_consSumCtorsF nP TT [] (fe:CL_FEnv) = fe /\
  CL_Cached_consSumCtorsF nP TT ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) (fe:CL_FEnv) =
    CL_Cached_consSumCtorsF nP TT cs (CL_FEnv_push fe (CL_ConstantInfo_ctorInfo (FST c) nP (SND c) TT))
End

(* Lean: ConLeche.Cached.consBlockCtorsF  ConLeche/Cached/IndBlock.lean:49-52 *)
Definition CL_Cached_consBlockCtorsF_def:
  CL_Cached_consBlockCtorsF nP [] (fe:CL_FEnv) = fe /\
  CL_Cached_consBlockCtorsF nP
    ((TT, (ctorList:(CL_ConstantVal # num) list)) :: (rest:(CL_Name # (CL_ConstantVal # num) list) list))
    (fe:CL_FEnv) =
    CL_Cached_consBlockCtorsF nP rest (CL_Cached_consSumCtorsF nP TT ctorList fe)
End
