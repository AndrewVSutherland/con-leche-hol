Theory CLT3_Kernel_FEnv
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.FBase  ConLeche/Kernel/FEnv.lean:28-40 *)
Datatype:
  CL_FBase = <|
    idx : (CL_Name |-> (num # CL_ConstantInfo)) ;
    tbls : (CL_Name |-> (num # CL_ProjTable)) ;
    below : num ;
    belowRec : num
  |>
End

(* Lean: ConLeche.FBase.find?  ConLeche/Kernel/FEnv.lean:42-46 *)
Definition CL_FBase_findQ_def:
  CL_FBase_findQ (b:CL_FBase) n =
    case FLOOKUP b.idx n of SOME (c, ci) => (if c < b.below then SOME ci else NONE) | NONE => NONE
End

(* Lean: ConLeche.lookupIn  ConLeche/Kernel/FEnv.lean:102-110 *)
Definition CL_lookupIn_def:
  CL_lookupIn idx (base:CL_FBase) n =
    if idx = FEMPTY then
      CL_FBase_findQ base n
    else
      case FLOOKUP idx n of SOME ci => SOME ci | NONE => CL_FBase_findQ base n
End

(* Lean: ConLeche.findIn  ConLeche/Kernel/FEnv.lean:112-121 *)
Definition CL_findIn_def:
  CL_findIn idx (base:CL_FBase) [] n = CL_lookupIn idx base n /\
  CL_findIn idx (base:CL_FBase) (head :: tail) n =
    (case FIND (\x. CL_ConstantInfo_name x = n) (head :: tail) of
       SOME ci => SOME ci
     | NONE => CL_lookupIn idx base n)
End

(* Lean: ConLeche.natLitStoredBy  ConLeche/Kernel/FEnv.lean:123-126 *)
Definition CL_natLitStoredBy_def:
  (CL_natLitStoredBy : (CL_Name -> CL_ConstantInfo option) -> bool) find <=>
    (IS_SOME (find CL_natName) /\ IS_SOME (find CL_natZeroName)) /\ IS_SOME (find CL_natSuccName)
End

(* Lean: ConLeche.strLitStoredBy  ConLeche/Kernel/FEnv.lean:128-134 *)
Definition CL_strLitStoredBy_def:
  (CL_strLitStoredBy : (CL_Name -> CL_ConstantInfo option) -> bool) find <=>
    ((((((CL_natLitStoredBy find /\ IS_SOME (find CL_stringName)) /\ IS_SOME (find CL_stringOfListName)) /\
        IS_SOME (find CL_listName)) /\
       IS_SOME (find CL_listNilName)) /\
      IS_SOME (find CL_listConsName)) /\
     IS_SOME (find CL_charName)) /\
    IS_SOME (find CL_charOfNatName)
End

(* Lean: ConLeche.FEnv  ConLeche/Kernel/FEnv.lean:189-218 *)
Datatype:
  CL_FEnv = <|
    env : CL_Env ;
    idx : (CL_Name |-> CL_ConstantInfo) ;
    base : CL_FBase ;
    ovl : CL_ConstantInfo list ;
    tbls : (CL_Name |-> CL_ProjTable) ;
    natLit : bool ;
    strLit : bool
  |>
End

(* Lean: ConLeche.FEnv.find?  ConLeche/Kernel/FEnv.lean:278-283 *)
Definition CL_FEnv_findQ_def:
  CL_FEnv_findQ (fe:CL_FEnv) n = CL_findIn fe.idx fe.base fe.ovl n
End

(* Lean: ConLeche.FBase.findTable?  ConLeche/Kernel/FEnv.lean:48-52 *)
Definition CL_FBase_findTableQ_def:
  CL_FBase_findTableQ (b:CL_FBase) TT =
    case FLOOKUP b.tbls TT of
      SOME (r, (t:CL_ProjTable)) => (if r < b.belowRec then SOME t else NONE)
    | NONE => NONE
End

(* Lean: ConLeche.FEnv.rawTable?  ConLeche/Kernel/FEnv.lean:406-411 *)
Definition CL_FEnv_rawTableQ_def:
  CL_FEnv_rawTableQ (fe:CL_FEnv) TT =
    case FLOOKUP fe.tbls TT of SOME (t:CL_ProjTable) => SOME t | NONE => CL_FBase_findTableQ fe.base TT
End

(* Lean: ConLeche.FEnv.findTable?  ConLeche/Kernel/FEnv.lean:413-417 *)
Definition CL_FEnv_findTableQ_def:
  CL_FEnv_findTableQ (fe:CL_FEnv) TT =
    if IS_SOME (CL_FEnv_findQ fe TT) then CL_FEnv_rawTableQ fe TT else NONE
End

(* Lean: ConLeche.FEnv.findProj?  ConLeche/Kernel/FEnv.lean:419-423 *)
Definition CL_FEnv_findProjQ_def:
  CL_FEnv_findProjQ (fe:CL_FEnv) TT i =
    case CL_FEnv_findTableQ fe TT of
      SOME (tbl:CL_ProjTable) => (if i < tbl.numFields then SOME (CL_ProjTable_entry tbl i) else NONE)
    | NONE => NONE
End

(* Lean: ConLeche.FEnv.andRescueSlotsF  ConLeche/Kernel/FEnv.lean:425-427 *)
Definition CL_FEnv_andRescueSlotsF_def:
  CL_FEnv_andRescueSlotsF (fe:CL_FEnv) ctor nP <=> CL_andRescueSlotsOf (CL_FEnv_findProjQ fe) ctor nP
End

(* Lean: ConLeche.natLitSupportedF  ConLeche/Kernel/FEnv.lean:433-436 *)
Definition CL_natLitSupportedF_def:
  CL_natLitSupportedF (fe:CL_FEnv) <=>
    (CL_natIndOk (CL_FEnv_findQ fe CL_natName) /\ CL_natZeroOk (CL_FEnv_findQ fe CL_natZeroName)) /\
    CL_natSuccOk (CL_FEnv_findQ fe CL_natSuccName)
End

(* Lean: ConLeche.natOpGuardF  ConLeche/Kernel/FEnv.lean:438-451 *)
Definition CL_natOpGuardF_def:
  CL_natOpGuardF (fe:CL_FEnv) c <=>
    (CL_natLitSupportedF fe /\ EVERY (\n. IS_SOME (CL_FEnv_findQ fe n)) (CL_natOpDeps c)) /\
    (if (c = CL_natBeqName \/ c = CL_natBleName) \/ MEM c CL_natDivModNames then
       (case CL_FEnv_findQ fe CL_boolTrueName of
          SOME ci =>
              NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
              (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
        | NONE => F) /\
       (case CL_FEnv_findQ fe CL_boolFalseName of
          SOME ci =>
              NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
              (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
        | NONE => F)
     else
       T)
End

(* Lean: ConLeche.litName  ConLeche/Kernel/FEnv.lean:144-148 *)
Definition CL_litName_def:
  CL_litName n <=>
    ((((((((n = CL_natName \/ n = CL_natZeroName) \/ n = CL_natSuccName) \/ n = CL_stringName) \/
         n = CL_stringOfListName) \/
        n = CL_listName) \/
       n = CL_listNilName) \/
      n = CL_listConsName) \/
     n = CL_charName) \/
    n = CL_charOfNatName
End

(* Lean: ConLeche.FEnv.push  ConLeche/Kernel/FEnv.lean:352-371 *)
Definition CL_FEnv_push_def:
  CL_FEnv_push (fe:CL_FEnv) ci =
    let idx = fe.idx |+ (CL_ConstantInfo_name ci, ci) in
    (<| env := <| consts := (ci :: fe.env.consts) ; tables := fe.env.tables |> ; idx := idx ; base := fe.base ; ovl := fe.ovl ; tbls := fe.tbls ; natLit := (if ~fe.strLit /\ CL_litName (CL_ConstantInfo_name ci) then CL_natLitStoredBy (CL_findIn idx fe.base fe.ovl) else fe.natLit) ; strLit := (if ~fe.strLit /\ CL_litName (CL_ConstantInfo_name ci) then CL_strLitStoredBy (CL_findIn idx fe.base fe.ovl) else fe.strLit) |> : CL_FEnv)
End

(* Lean: ConLeche.FEnv.ofParts  ConLeche/Kernel/FEnv.lean:220-230 *)
Definition CL_FEnv_ofParts_def:
  CL_FEnv_ofParts env idx (base:CL_FBase) ovl (tbls:(CL_Name |-> CL_ProjTable)) =
    let nat = CL_natLitStoredBy (CL_findIn idx base ovl) in
    (<| env := env ; idx := idx ; base := base ; ovl := ovl ; tbls := tbls ; natLit := nat ; strLit := (((((((nat /\ IS_SOME (CL_findIn idx base ovl CL_stringName)) /\ IS_SOME (CL_findIn idx base ovl CL_stringOfListName)) /\ IS_SOME (CL_findIn idx base ovl CL_listName)) /\ IS_SOME (CL_findIn idx base ovl CL_listNilName)) /\ IS_SOME (CL_findIn idx base ovl CL_listConsName)) /\ IS_SOME (CL_findIn idx base ovl CL_charName)) /\ IS_SOME (CL_findIn idx base ovl CL_charOfNatName)) |> : CL_FEnv)
End

(* Lean: ConLeche.FEnv.overlay  ConLeche/Kernel/FEnv.lean:400-404 *)
Definition CL_FEnv_overlay_def:
  CL_FEnv_overlay (fe:CL_FEnv) new =
    CL_FEnv_ofParts <| consts := (new ++ fe.env.consts) ; tables := fe.env.tables |> fe.idx fe.base
      (new ++ fe.ovl)
      fe.tbls
End

(* Lean: ConLeche.FEnv.pushAll  ConLeche/Kernel/FEnv.lean:388-391 *)
Definition CL_FEnv_pushAll_def:
  CL_FEnv_pushAll [] (fe:CL_FEnv) = fe /\
  CL_FEnv_pushAll (ci :: rest) (fe:CL_FEnv) = CL_FEnv_pushAll rest (CL_FEnv_push fe ci)
End

(* Lean: ConLeche.FEnv.pushTable  ConLeche/Kernel/FEnv.lean:373-379 *)
Definition CL_FEnv_pushTable_def:
  CL_FEnv_pushTable (fe:CL_FEnv) (t:CL_ProjTable) =
    (<| env := <| consts := fe.env.consts ; tables := (t :: fe.env.tables) |> ; idx := fe.idx ; base := fe.base ; ovl := fe.ovl ; tbls := (fe.tbls |+ (t.structName, t)) ; natLit := fe.natLit ; strLit := fe.strLit |> : CL_FEnv)
End

(* Lean: ConLeche.FEnv.pushTables  ConLeche/Kernel/FEnv.lean:381-386 *)
Definition CL_FEnv_pushTables_def:
  CL_FEnv_pushTables [] (fe:CL_FEnv) = fe /\
  CL_FEnv_pushTables ((t:CL_ProjTable) :: (Q:CL_ProjTable list)) (fe:CL_FEnv) =
    CL_FEnv_pushTables Q (CL_FEnv_pushTable fe t)
End

(* Lean: ConLeche.FEnv.pushDelta  ConLeche/Kernel/FEnv.lean:393-398 *)
Definition CL_FEnv_pushDelta_def:
  CL_FEnv_pushDelta L (Q:CL_ProjTable list) (fe:CL_FEnv) = CL_FEnv_pushTables Q (CL_FEnv_pushAll L fe)
End

(* Lean: ConLeche.mkIdxGo  ConLeche/Kernel/FEnv.lean:237-243 *)
Definition CL_mkIdxGo_def:
  CL_mkIdxGo [] = FEMPTY /\
  CL_mkIdxGo (ci :: cs) = CL_mkIdxGo cs |+ (CL_ConstantInfo_name ci, ci)
End

(* Lean: ConLeche.mkTblsGo  ConLeche/Kernel/FEnv.lean:245-249 *)
Definition CL_mkTblsGo_def:
  CL_mkTblsGo [] = FEMPTY /\
  CL_mkTblsGo ((t:CL_ProjTable) :: (ts:CL_ProjTable list)) = CL_mkTblsGo ts |+ (t.structName, t)
End

(* Lean: ConLeche.mkFEnv  ConLeche/Kernel/FEnv.lean:251-253 *)
Definition CL_mkFEnv_def:
  CL_mkFEnv env =
    CL_FEnv_ofParts env (CL_mkIdxGo env.consts)
      (<| idx := FEMPTY ; tbls := FEMPTY ; below := 0 ; belowRec := 0 |> : CL_FBase)
      []
      (CL_mkTblsGo env.tables)
End
