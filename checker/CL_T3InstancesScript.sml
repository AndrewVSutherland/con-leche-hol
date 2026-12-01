Theory CL_T3Instances
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CL_T3Lemmas CLT3_Kernel_Checker CLT3_Kernel_CheckerBase CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.CheckerOps  (trusted, monad-generic; instance at CheckM) *)
Datatype:
  CL_CheckerOps_CheckM = <|
    inferType : CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except ;
    isDefEq : CL_Env -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except ;
    ensureSort : CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Level) CL_Except ;
    whnf : CL_Env -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except
  |>
End

(* Lean: ConLeche.CheckerOps  (trusted, monad-generic; instance at FueledM) *)
Datatype:
  CL_CheckerOps_FueledM = <|
    inferType : CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except ;
    isDefEq : CL_Env -> num -> CL_Expr -> CL_Expr -> num -> (CL_CheckError, bool) CL_Except ;
    ensureSort : CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Level) CL_Except ;
    whnf : CL_Env -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except
  |>
End

(* Lean: ConLeche.checkSumTele  (trusted, monad-generic; instance at CheckM) *)
Definition CL_checkSumTele_CheckM_def:
  (CL_checkSumTele_CheckM : num -> CL_ConstantVal -> (CL_CheckError, CL_ConstantVal # CL_Level) CL_Except)
    (n:num)
    (cvTa0:CL_ConstantVal) =
    case CL_Expr_stripPis n cvTa0.type of
      SOME (_, CL_Expr_sort s) => CL_Except_ok (cvTa0, s)
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a sort after its parameters and indices"))
End

(* Lean: ConLeche.checkSumTele  (trusted, monad-generic; instance at FueledM) *)
Definition CL_checkSumTele_FueledM_def:
  (CL_checkSumTele_FueledM : num -> CL_ConstantVal -> num -> (CL_CheckError, CL_ConstantVal # CL_Level) CL_Except)
    (n:num)
    (cvTa0:CL_ConstantVal) =
    case CL_Expr_stripPis n cvTa0.type of
      SOME (_, CL_Expr_sort s) => CL_FueledM_pure (cvTa0, s)
    | _ =>
          CL_FueledM_throw
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a sort after its parameters and indices"))
End

(* Lean: ConLeche.certifyNatEqs  (trusted, monad-generic; instance at CheckM) *)
Definition CL_certifyNatEqs_CheckM_def:
  (CL_certifyNatEqs_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Expr # CL_Expr) list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    [] =
    CL_Except_ok T /\
  (CL_certifyNatEqs_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Expr # CL_Expr) list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    ((eq:CL_Expr # CL_Expr) :: (rest:(CL_Expr # CL_Expr) list)) =
    CL_Except_bind (ops.isDefEq env 2 (FST eq) (SND eq)) (\(r:bool).
    if r then CL_certifyNatEqs_CheckM ops env rest else CL_Except_ok F)
End

(* Lean: ConLeche.certifyNatEqs  (trusted, monad-generic; instance at FueledM) *)
Definition CL_certifyNatEqs_FueledM_def:
  (CL_certifyNatEqs_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Expr # CL_Expr) list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    [] =
    CL_FueledM_pure T /\
  (CL_certifyNatEqs_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Expr # CL_Expr) list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    ((eq:CL_Expr # CL_Expr) :: (rest:(CL_Expr # CL_Expr) list)) =
    CL_FueledM_bind (ops.isDefEq env 2 (FST eq) (SND eq))
      (\(r:bool). if r then CL_certifyNatEqs_FueledM ops env rest else CL_FueledM_pure F)
End

(* Lean: ConLeche.unwrapOr  (trusted, monad-generic; instance at CheckM) *)
Definition CL_unwrapOr_CheckM_def:
  (CL_unwrapOr_CheckM : 'alpha option -> CL_CheckError -> (CL_CheckError, 'alpha) CL_Except)
    (SOME (a:'alpha))
    (err:CL_CheckError) =
    CL_Except_ok a /\
  (CL_unwrapOr_CheckM : 'alpha option -> CL_CheckError -> (CL_CheckError, 'alpha) CL_Except) NONE
    (err:CL_CheckError) =
    CL_Except_error err
End

(* Lean: ConLeche.unwrapOr  (trusted, monad-generic; instance at FueledM) *)
Definition CL_unwrapOr_FueledM_def:
  (CL_unwrapOr_FueledM : 'alpha option -> CL_CheckError -> num -> (CL_CheckError, 'alpha) CL_Except)
    (SOME (a:'alpha))
    (err:CL_CheckError) =
    CL_FueledM_pure a /\
  (CL_unwrapOr_FueledM : 'alpha option -> CL_CheckError -> num -> (CL_CheckError, 'alpha) CL_Except) NONE
    (err:CL_CheckError) =
    CL_FueledM_throw err
End

(* Lean: ConLeche.liftFueled  (trusted, monad-generic; instance at CheckM) *)
Definition CL_liftFueled_CheckM_def:
  (CL_liftFueled_CheckM : CL_String -> 'alpha option -> (CL_CheckError, 'alpha) CL_Except) (what:CL_String)
    (SOME (a:'alpha)) =
    CL_Except_ok a /\
  (CL_liftFueled_CheckM : CL_String -> 'alpha option -> (CL_CheckError, 'alpha) CL_Except) (what:CL_String)
    NONE =
    CL_Except_error (CL_CheckError_notImplemented (I (CL_Str "resource limit: fuel exhausted: ") ++ I what))
End

(* Lean: ConLeche.liftFueled  (trusted, monad-generic; instance at FueledM) *)
Definition CL_liftFueled_FueledM_def:
  (CL_liftFueled_FueledM : CL_String -> 'alpha option -> num -> (CL_CheckError, 'alpha) CL_Except)
    (what:CL_String)
    (SOME (a:'alpha)) =
    CL_FueledM_pure a /\
  (CL_liftFueled_FueledM : CL_String -> 'alpha option -> num -> (CL_CheckError, 'alpha) CL_Except)
    (what:CL_String)
    NONE =
    CL_FueledM_throw
      (CL_CheckError_notImplemented (I (CL_Str "resource limit: fuel exhausted: ") ++ I what))
End

(* Lean: ConLeche.streamKCheck  (trusted, monad-generic; instance at CheckM) *)
Definition CL_streamKCheck_CheckM_def:
  (CL_streamKCheck_CheckM : CL_BlockShape -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_CheckError, unit) CL_Except)
    (p:CL_BlockShape)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    (let xdo_jp = (\(xr:unit). CL_streamKCheck_CheckM p rcs gs) in
     if rc.isK <=> CL_recKExpected p (FST (SND g)) then
       xdo_jp ()
     else
       CL_Except_bind (CL_Except_error
            (CL_CheckError_invalid
               (I (CL_Str "recursor ") ++ CL_Name_render rc.cvR.name ++ I (CL_Str " declares k := ") ++
                  CL_Bool_toString rc.isK ++
                  I (CL_Str "; the generated recursor of this block is") ++
                  I (if CL_recKExpected p (FST (SND g)) then CL_Str "" else CL_Str " not") ++
                  I (CL_Str " K-like")))) (\(xr:unit).
       xdo_jp xr)) /\
  (CL_streamKCheck_CheckM : CL_BlockShape -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_CheckError, unit) CL_Except)
    (p:CL_BlockShape)
    _
    _ =
    CL_Except_ok ()
End

(* Lean: ConLeche.streamKCheck  (trusted, monad-generic; instance at FueledM) *)
Definition CL_streamKCheck_FueledM_def:
  (CL_streamKCheck_FueledM : CL_BlockShape -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> (CL_CheckError, unit) CL_Except)
    (p:CL_BlockShape)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    (let xdo_jp = (\(xr:unit). CL_streamKCheck_FueledM p rcs gs) in
     if rc.isK <=> CL_recKExpected p (FST (SND g)) then
       xdo_jp ()
     else
       CL_FueledM_bind
         (CL_FueledM_throw
            (CL_CheckError_invalid
               (I (CL_Str "recursor ") ++ CL_Name_render rc.cvR.name ++ I (CL_Str " declares k := ") ++
                  CL_Bool_toString rc.isK ++
                  I (CL_Str "; the generated recursor of this block is") ++
                  I (if CL_recKExpected p (FST (SND g)) then CL_Str "" else CL_Str " not") ++
                  I (CL_Str " K-like"))))
         (\(xr:unit). xdo_jp xr)) /\
  (CL_streamKCheck_FueledM : CL_BlockShape -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> (CL_CheckError, unit) CL_Except)
    (p:CL_BlockShape)
    _
    _ =
    CL_FueledM_pure ()
End

(* Lean: ConLeche.classMinorSlot  (trusted, monad-generic; instance at CheckM) *)
Definition CL_classMinorSlot_CheckM_def:
  (CL_classMinorSlot_CheckM : CL_ClassRead -> num -> CL_Name -> (CL_CheckError, num # (num # num) list) CL_Except)
    (rd:CL_ClassRead)
    (c:num)
    (CC:CL_Name) =
    let hits = CL_List_filterMap
            (\(s:num).
               case oEL s rd.slots of
                 SOME (CL_ClassSlot_minor c' C' ihs) => (if c' = c /\ C' = CC then SOME (s, ihs) else NONE)
               | _ => NONE)
            (COUNT_LIST (LENGTH rd.slots)) in
    case hits of
      [(x:num # (num # num) list)] => CL_Except_ok x
    | _ =>
          CL_Except_error
            (CL_CheckError_invalid
               (I
                  (CL_Str
                     "generated recursor: the recursors' prefix does not have exactly one minor premise for ") ++
                  CL_Name_render CC ++
                  I (CL_Str " (official: invalid recursor)")))
End

(* Lean: ConLeche.classMinorSlot  (trusted, monad-generic; instance at FueledM) *)
Definition CL_classMinorSlot_FueledM_def:
  (CL_classMinorSlot_FueledM : CL_ClassRead -> num -> CL_Name -> num -> (CL_CheckError, num # (num # num) list) CL_Except)
    (rd:CL_ClassRead)
    (c:num)
    (CC:CL_Name) =
    let hits = CL_List_filterMap
            (\(s:num).
               case oEL s rd.slots of
                 SOME (CL_ClassSlot_minor c' C' ihs) => (if c' = c /\ C' = CC then SOME (s, ihs) else NONE)
               | _ => NONE)
            (COUNT_LIST (LENGTH rd.slots)) in
    case hits of
      [(x:num # (num # num) list)] => CL_FueledM_pure x
    | _ =>
          CL_FueledM_throw
            (CL_CheckError_invalid
               (I
                  (CL_Str
                     "generated recursor: the recursors' prefix does not have exactly one minor premise for ") ++
                  CL_Name_render CC ++
                  I (CL_Str " (official: invalid recursor)")))
End

(* Lean: ConLeche.targetRecPins  (trusted, monad-generic; instance at CheckM) *)
Definition CL_targetRecPins_CheckM_def:
  (CL_targetRecPins_CheckM : CL_BlockShape -> CL_ConstantInfo list -> (CL_CheckError, unit) CL_Except)
    (p:CL_BlockShape)
    (block:CL_ConstantInfo list) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let own = FILTER (\(rc:CL_RecShape). rc.tgt < CL_BlockShape_k p) p.recs in
                      let aux = FILTER (\(rc:CL_RecShape). ~(rc.tgt < CL_BlockShape_k p)) p.recs in
                      let xdo_jp = (\(xr2:unit).
                               let n0 = CL_Option_getD (CL_List_headQ (CL_BlockShape_memberNames p))
                                       CL_Name_anonymous in
                               let wantAux = MAP
                                       (\(i:num). CL_Name_str n0 (I (CL_Str "rec_") ++ CL_Nat_repr (i + 1)))
                                       (COUNT_LIST (LENGTH aux)) in
                               let gotAux = MAP (\(x:CL_RecShape). x.cvR.name) aux in
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 case CL_blockSplit block of
                                                   SOME ((cvTs:CL_ConstantVal list), ((cs:(CL_ConstantVal # (num # num)) list), (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list))) =>
                                                       (if (LENGTH cvTs = CL_BlockShape_k p /\
                                                            LENGTH rs = LENGTH p.recs) /\
                                                           MAP (\(x:CL_ConstantVal # num). (FST x).name)
                                                             (CL_BlockShape_allCtors p) =
                                                             MAP
                                                               (\(x:CL_ConstantVal # (num # num)).
                                                                  (FST x).name)
                                                               cs then
                                                          CL_Except_ok ()
                                                        else
                                                          CL_Except_error
                                                            (CL_CheckError_invalid
                                                               (CL_Str
                                                                  "target rec: the recursor record is not the generated recursor (constructor grouping)")))
                                                 | NONE =>
                                                       CL_Except_error
                                                         (CL_CheckError_invalid
                                                            (CL_Str "target rec: the block does not split"))) in
                                        if ALL_DISTINCT (MAP (\(x:CL_RecShape). x.cvR.name) p.recs) then
                                          xdo_jp ()
                                        else
                                          CL_Except_bind (CL_Except_error
                                               (CL_CheckError_invalid
                                                  (CL_Str
                                                     "target rec: two recursors of the block share a name"))) (\(xr4:unit).
                                          xdo_jp xr4)) in
                               if (LENGTH gotAux = LENGTH wantAux /\
                                   EVERY (\(x:CL_Name). MEM x gotAux) wantAux) /\
                                  EVERY (\(x:CL_Name). MEM x wantAux) gotAux then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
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
                                          CL_Char_ofNat 98;
                                          CL_Char_ofNat 108;
                                          CL_Char_ofNat 111;
                                          CL_Char_ofNat 99;
                                          CL_Char_ofNat 107;
                                          CL_Char_ofNat 39;
                                          CL_Char_ofNat 115;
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
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 97;
                                          CL_Char_ofNat 109;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 115;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 97;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 111;
                                          CL_Char_ofNat 116;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 116;
                                          CL_Char_ofNat 104;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 103;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 97;
                                          CL_Char_ofNat 116;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 100;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 111;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 115;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 40;
                                          CL_Char_ofNat 84;
                                          CL_Char_ofNat 46;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 99;
                                          CL_Char_ofNat 95;
                                          CL_Char_ofNat 49;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 8230;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 84;
                                          CL_Char_ofNat 46;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 99;
                                          CL_Char_ofNat 95;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 41])) (\(xr3:unit).
                                 xdo_jp xr3)) in
                      if CL_blockRecNameSetOk
                           (<| members := p.members ; recs := own ; nP := p.nP ; elim := p.elim ; resSort := p.resSort ; large := p.large ; isProp := p.isProp |> : CL_BlockShape) then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (CL_Str
                                   "target rec: the block's recursor names are not the generated ones (one T.rec per member)"))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_blockRecNamesUnreserved p then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (CL_Str
                          "target rec: a recursor is named for a literal guard's slot or a certified Nat operation"))) (\(xr1:unit).
               xdo_jp xr1)) in
    if CL_blockRecLpsOk p then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (CL_Str "target rec: the recursor's level parameters are not the generated ones"))) (\(xr:unit).
      xdo_jp xr)
End

(* Lean: ConLeche.targetRecPins  (trusted, monad-generic; instance at FueledM) *)
Definition CL_targetRecPins_FueledM_def:
  (CL_targetRecPins_FueledM : CL_BlockShape -> CL_ConstantInfo list -> num -> (CL_CheckError, unit) CL_Except)
    (p:CL_BlockShape)
    (block:CL_ConstantInfo list) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let own = FILTER (\(rc:CL_RecShape). rc.tgt < CL_BlockShape_k p) p.recs in
                      let aux = FILTER (\(rc:CL_RecShape). ~(rc.tgt < CL_BlockShape_k p)) p.recs in
                      let xdo_jp = (\(xr2:unit).
                               let n0 = CL_Option_getD (CL_List_headQ (CL_BlockShape_memberNames p))
                                       CL_Name_anonymous in
                               let wantAux = MAP
                                       (\(i:num). CL_Name_str n0 (I (CL_Str "rec_") ++ CL_Nat_repr (i + 1)))
                                       (COUNT_LIST (LENGTH aux)) in
                               let gotAux = MAP (\(x:CL_RecShape). x.cvR.name) aux in
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 case CL_blockSplit block of
                                                   SOME ((cvTs:CL_ConstantVal list), ((cs:(CL_ConstantVal # (num # num)) list), (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list))) =>
                                                       (if (LENGTH cvTs = CL_BlockShape_k p /\
                                                            LENGTH rs = LENGTH p.recs) /\
                                                           MAP (\(x:CL_ConstantVal # num). (FST x).name)
                                                             (CL_BlockShape_allCtors p) =
                                                             MAP
                                                               (\(x:CL_ConstantVal # (num # num)).
                                                                  (FST x).name)
                                                               cs then
                                                          CL_FueledM_pure ()
                                                        else
                                                          CL_FueledM_throw
                                                            (CL_CheckError_invalid
                                                               (CL_Str
                                                                  "target rec: the recursor record is not the generated recursor (constructor grouping)")))
                                                 | NONE =>
                                                       CL_FueledM_throw
                                                         (CL_CheckError_invalid
                                                            (CL_Str "target rec: the block does not split"))) in
                                        if ALL_DISTINCT (MAP (\(x:CL_RecShape). x.cvR.name) p.recs) then
                                          xdo_jp ()
                                        else
                                          CL_FueledM_bind
                                            (CL_FueledM_throw
                                               (CL_CheckError_invalid
                                                  (CL_Str
                                                     "target rec: two recursors of the block share a name")))
                                            (\(xr4:unit). xdo_jp xr4)) in
                               if (LENGTH gotAux = LENGTH wantAux /\
                                   EVERY (\(x:CL_Name). MEM x gotAux) wantAux) /\
                                  EVERY (\(x:CL_Name). MEM x wantAux) gotAux then
                                 xdo_jp ()
                               else
                                 CL_FueledM_bind
                                   (CL_FueledM_throw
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
                                          CL_Char_ofNat 98;
                                          CL_Char_ofNat 108;
                                          CL_Char_ofNat 111;
                                          CL_Char_ofNat 99;
                                          CL_Char_ofNat 107;
                                          CL_Char_ofNat 39;
                                          CL_Char_ofNat 115;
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
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 97;
                                          CL_Char_ofNat 109;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 115;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 97;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 111;
                                          CL_Char_ofNat 116;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 116;
                                          CL_Char_ofNat 104;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 103;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 97;
                                          CL_Char_ofNat 116;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 100;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 111;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 115;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 40;
                                          CL_Char_ofNat 84;
                                          CL_Char_ofNat 46;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 99;
                                          CL_Char_ofNat 95;
                                          CL_Char_ofNat 49;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 8230;
                                          CL_Char_ofNat 32;
                                          CL_Char_ofNat 84;
                                          CL_Char_ofNat 46;
                                          CL_Char_ofNat 114;
                                          CL_Char_ofNat 101;
                                          CL_Char_ofNat 99;
                                          CL_Char_ofNat 95;
                                          CL_Char_ofNat 110;
                                          CL_Char_ofNat 41]))
                                   (\(xr3:unit). xdo_jp xr3)) in
                      if CL_blockRecNameSetOk
                           (<| members := p.members ; recs := own ; nP := p.nP ; elim := p.elim ; resSort := p.resSort ; large := p.large ; isProp := p.isProp |> : CL_BlockShape) then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "target rec: the block's recursor names are not the generated ones (one T.rec per member)")))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_blockRecNamesUnreserved p then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "target rec: a recursor is named for a literal guard's slot or a certified Nat operation")))
                 (\(xr1:unit). xdo_jp xr1)) in
    if CL_blockRecLpsOk p then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid
              (CL_Str "target rec: the recursor's level parameters are not the generated ones")))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.ruleBinds  (trusted, monad-generic; instance at CheckM) *)
Definition CL_ruleBinds_CheckM_def:
  (CL_ruleBinds_CheckM : CL_Name -> num -> CL_RecRule -> (CL_CheckError, unit) CL_Except) (rec:CL_Name)
    (rP:num)
    (r:CL_RecRule) =
    if IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs) then
      CL_Except_ok ()
    else
      CL_Except_error
        (CL_CheckError_invalid
           (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
              CL_Name_render r.ctor ++
              I (CL_Str " is not written as a function of the recursor's ") ++
              CL_Nat_repr rP ++
              I (CL_Str " leading arguments and the constructor's ") ++
              CL_Nat_repr r.nfields ++
              I (CL_Str " fields")))
End

(* Lean: ConLeche.ruleBinds  (trusted, monad-generic; instance at FueledM) *)
Definition CL_ruleBinds_FueledM_def:
  (CL_ruleBinds_FueledM : CL_Name -> num -> CL_RecRule -> num -> (CL_CheckError, unit) CL_Except)
    (rec:CL_Name)
    (rP:num)
    (r:CL_RecRule) =
    if IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs) then
      CL_FueledM_pure ()
    else
      CL_FueledM_throw
        (CL_CheckError_invalid
           (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
              CL_Name_render r.ctor ++
              I (CL_Str " is not written as a function of the recursor's ") ++
              CL_Nat_repr rP ++
              I (CL_Str " leading arguments and the constructor's ") ++
              CL_Nat_repr r.nfields ++
              I (CL_Str " fields")))
End

(* Lean: ConLeche.nestGroupCtors  (trusted, monad-generic; instance at CheckM) *)
Definition CL_nestGroupCtors_CheckM_def:
  (CL_nestGroupCtors_CheckM : CL_NestCtx -> num -> CL_Name list -> (CL_CheckError, (CL_ConstantVal # num) list) CL_Except)
    (ctx:CL_NestCtx)
    (nPc:num)
    [] =
    CL_Except_ok [] /\
  (CL_nestGroupCtors_CheckM : CL_NestCtx -> num -> CL_Name list -> (CL_CheckError, (CL_ConstantVal # num) list) CL_Except)
    (ctx:CL_NestCtx)
    (nPc:num)
    ((c:CL_Name) :: (cs:CL_Name list)) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_nestContainer ctx c) CL_nestNonValid) (\(q:num # (CL_ConstantVal # num) list).
    let ((nPc':num), (ctors:(CL_ConstantVal # num) list)) = q in
    let xdo_jp = (\(xr:unit).
             CL_Except_bind (CL_nestGroupCtors_CheckM ctx nPc cs) (\(rest:(CL_ConstantVal # num) list).
             CL_Except_ok (ctors ++ rest))) in
    if nPc' = nPc \/ NULL ctors then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (CL_Str
                 "nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)"))) (\(xr:unit).
      xdo_jp xr))
End

(* Lean: ConLeche.nestGroupCtors  (trusted, monad-generic; instance at FueledM) *)
Definition CL_nestGroupCtors_FueledM_def:
  (CL_nestGroupCtors_FueledM : CL_NestCtx -> num -> CL_Name list -> num -> (CL_CheckError, (CL_ConstantVal # num) list) CL_Except)
    (ctx:CL_NestCtx)
    (nPc:num)
    [] =
    CL_FueledM_pure [] /\
  (CL_nestGroupCtors_FueledM : CL_NestCtx -> num -> CL_Name list -> num -> (CL_CheckError, (CL_ConstantVal # num) list) CL_Except)
    (ctx:CL_NestCtx)
    (nPc:num)
    ((c:CL_Name) :: (cs:CL_Name list)) =
    CL_FueledM_bind (CL_unwrapOr_FueledM (CL_nestContainer ctx c) CL_nestNonValid)
      (\(q:num # (CL_ConstantVal # num) list).
         let ((nPc':num), (ctors:(CL_ConstantVal # num) list)) = q in
         let xdo_jp = (\(xr:unit).
                  CL_FueledM_bind (CL_nestGroupCtors_FueledM ctx nPc cs)
                    (\(rest:(CL_ConstantVal # num) list). CL_FueledM_pure (ctors ++ rest))) in
         if nPc' = nPc \/ NULL ctors then
           xdo_jp ()
         else
           CL_FueledM_bind
             (CL_FueledM_throw
                (CL_CheckError_invalid
                   (CL_Str
                      "nested positivity: number of parameters mismatch in inductive datatype declaration (a container's group)")))
             (\(xr:unit). xdo_jp xr))
End
