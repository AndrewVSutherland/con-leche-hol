Theory CLT3_Kernel_Inductives_RecCheck
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.TargetMajor  ConLeche/Kernel/Inductives/RecCheck.lean:95-115 *)
Datatype:
  CL_TargetMajor = <|
    ind : CL_Name ;
    lvls : CL_Level list ;
    ds : CL_Expr list ;
    nPc : num ;
    nIdx : num ;
    ctors : (CL_ConstantVal # num) list ;
    member : num option ;
    nfs : CL_NestCtorNf list ;
    pfvs : CL_Expr list
  |>
End

(* Lean: ConLeche.targetCtorsOf  ConLeche/Kernel/Inductives/RecCheck.lean:210-214 *)
Definition CL_targetCtorsOf_def:
  CL_targetCtorsOf (fe:CL_FEnv) II =
    CL_nestContainer
      (<| names := [] ; lps := [] ; nP := 0 ; nIdxs := [] ; params := [] ; sort := CL_Level_zero ; findQ := CL_FEnv_findQ fe ; formers := [] |> : CL_NestCtx)
      II
End

(* Lean: ConLeche.recKExpected  ConLeche/Kernel/Inductives/RecCheck.lean:457-466 *)
Definition CL_recKExpected_def:
  CL_recKExpected (p:CL_BlockShape) (M:CL_TargetMajor) <=>
    case (M.member, M.ctors) of
      (SOME _, [(c:CL_ConstantVal # num)]) => (CL_BlockShape_k p = 1 /\ p.isProp) /\ SND c = 0
    | (_, _) => F
End

(* Lean: ConLeche.instInhabitedTargetMajor  ConLeche/Kernel/Inductives/RecCheck.lean:115-115 *)
Definition CL_instInhabitedTargetMajor_def:
  CL_instInhabitedTargetMajor =
    (<| ind := CL_instInhabitedName ; lvls := [] ; ds := [] ; nPc := 0 ; nIdx := 0 ; ctors := [] ; member := NONE ; nfs := [] ; pfvs := [] |> : CL_TargetMajor)
End

(* Lean: ConLeche.targetHoles  ConLeche/Kernel/Inductives/RecCheck.lean:88-91 *)
Definition CL_targetHoles_def:
  CL_targetHoles formerTys base =
    MAP (\t. CL_Expr_fvar (base + t) (CL_List_getD formerTys t CL_instInhabitedExpr))
      (COUNT_LIST (LENGTH formerTys))
End

(* Lean: ConLeche.targetRecPins  ConLeche/Kernel/Inductives/RecCheck.lean:332-370 *)
Definition CL_targetRecPins_def:
  (CL_targetRecPins : CL_BlockShape -> CL_ConstantInfo list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    block =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let own = FILTER (\rc. rc.tgt < CL_BlockShape_k p) p.recs in
                      let aux = FILTER (\rc. ~(rc.tgt < CL_BlockShape_k p)) p.recs in
                      let xdo_jp = (\xr2.
                               let n0 = CL_Option_getD (CL_List_headQ (CL_BlockShape_memberNames p))
                                       CL_Name_anonymous in
                               let wantAux = MAP (\i. CL_Name_str n0 (I (CL_Str "rec_") ++ CL_Nat_repr (i + 1)))
                                       (COUNT_LIST (LENGTH aux)) in
                               let gotAux = MAP (\x. x.cvR.name) aux in
                               let xdo_jp = (\xr3.
                                        let xdo_jp = (\xr4.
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
                                                          CL_StateT_pure ()
                                                        else
                                                          CL_StateT_throw
                                                            (CL_CheckError_invalid
                                                               (CL_Str
                                                                  "target rec: the recursor record is not the generated recursor (constructor grouping)")))
                                                 | NONE =>
                                                       CL_StateT_throw
                                                         (CL_CheckError_invalid
                                                            (CL_Str "target rec: the block does not split"))) in
                                        if ALL_DISTINCT (MAP (\x. x.cvR.name) p.recs) then
                                          xdo_jp ()
                                        else
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_invalid
                                                  (CL_Str
                                                     "target rec: two recursors of the block share a name"))) (\xr4.
                                          xdo_jp xr4)) in
                               if (LENGTH gotAux = LENGTH wantAux /\ EVERY (\x. MEM x gotAux) wantAux) /\
                                  EVERY (\x. MEM x wantAux) gotAux then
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
                                          CL_Char_ofNat 41])) (\xr3.
                                 xdo_jp xr3)) in
                      if CL_blockRecNameSetOk
                           (<| members := p.members ; recs := own ; nP := p.nP ; elim := p.elim ; resSort := p.resSort ; large := p.large ; isProp := p.isProp |> : CL_BlockShape) then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "target rec: the block's recursor names are not the generated ones (one T.rec per member)"))) (\xr2.
                        xdo_jp xr2)) in
             if CL_blockRecNamesUnreserved p then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "target rec: a recursor is named for a literal guard's slot or a certified Nat operation"))) (\xr1.
               xdo_jp xr1)) in
    if CL_blockRecLpsOk p then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str "target rec: the recursor's level parameters are not the generated ones"))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.ruleBinds  ConLeche/Kernel/Inductives/RecCheck.lean:499-508 *)
Definition CL_ruleBinds_def:
  (CL_ruleBinds : CL_Name -> num -> CL_RecRule -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    rec
    rP
    (r:CL_RecRule) =
    if IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs) then
      CL_StateT_pure ()
    else
      CL_StateT_throw
        (CL_CheckError_invalid
           (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
              CL_Name_render r.ctor ++
              I (CL_Str " is not written as a function of the recursor's ") ++
              CL_Nat_repr rP ++
              I (CL_Str " leading arguments and the constructor's ") ++
              CL_Nat_repr r.nfields ++
              I (CL_Str " fields")))
End

(* Lean: ConLeche.blockNestedBit  ConLeche/Kernel/Inductives/RecCheck.lean:479-485 *)
Definition CL_blockNestedBit_def:
  CL_blockNestedBit (p:CL_BlockShape) kinds <=>
    ~CL_nestKindsFlat kinds \/ EXISTS (\rc. ~(rc.tgt < CL_BlockShape_k p)) p.recs
End
