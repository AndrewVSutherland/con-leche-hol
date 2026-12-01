Theory CLT3_Kernel_Inductives_BlockShape
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.MemberShape  ConLeche/Kernel/Inductives/BlockShape.lean:53-70 *)
Datatype:
  CL_MemberShape = <|
    cvT : CL_ConstantVal ;
    declared : CL_ConstantVal ;
    nIdx : num ;
    ctors : (CL_ConstantVal # num) list
  |>
End

(* Lean: ConLeche.RecShape  ConLeche/Kernel/Inductives/BlockShape.lean:72-102 *)
Datatype:
  CL_RecShape = <|
    cvR : CL_ConstantVal ;
    rP : num ;
    mI : num ;
    tgt : num ;
    rules : CL_RecRule list ;
    isK : bool
  |>
End

(* Lean: ConLeche.BlockShape  ConLeche/Kernel/Inductives/BlockShape.lean:110-133 *)
Datatype:
  CL_BlockShape = <|
    members : CL_MemberShape list ;
    recs : CL_RecShape list ;
    nP : num ;
    elim : CL_Name ;
    resSort : CL_Level ;
    large : bool ;
    isProp : bool
  |>
End

(* Lean: ConLeche.BlockShape.k  ConLeche/Kernel/Inductives/BlockShape.lean:155-156 *)
Definition CL_BlockShape_k_def:
  CL_BlockShape_k (p:CL_BlockShape) = LENGTH p.members
End

(* Lean: ConLeche.BlockShape.allCtors  ConLeche/Kernel/Inductives/BlockShape.lean:167-169 *)
Definition CL_BlockShape_allCtors_def:
  CL_BlockShape_allCtors (p:CL_BlockShape) = FLAT (MAP (\(x:CL_MemberShape). x.ctors) p.members)
End

(* Lean: ConLeche.BlockShape.memberNames  ConLeche/Kernel/Inductives/BlockShape.lean:159-160 *)
Definition CL_BlockShape_memberNames_def:
  CL_BlockShape_memberNames (p:CL_BlockShape) = MAP (\(x:CL_MemberShape). x.cvT.name) p.members
End

(* Lean: ConLeche.BlockShape.ctorGroups  ConLeche/Kernel/Inductives/BlockShape.lean:142-145 *)
Definition CL_BlockShape_ctorGroups_def:
  CL_BlockShape_ctorGroups (p:CL_BlockShape) =
    MAP (\(ms:CL_MemberShape). (ms.cvT.name, ms.ctors)) p.members
End

(* Lean: ConLeche.instInhabitedMemberShape  ConLeche/Kernel/Inductives/BlockShape.lean:70-70 *)
Definition CL_instInhabitedMemberShape_def:
  CL_instInhabitedMemberShape =
    (<| cvT := CL_instInhabitedConstantVal ; declared := CL_instInhabitedConstantVal ; nIdx := 0 ; ctors := [] |> : CL_MemberShape)
End

(* Lean: ConLeche.BlockShape.lps  ConLeche/Kernel/Inductives/BlockShape.lean:163-166 *)
Definition CL_BlockShape_lps_def:
  CL_BlockShape_lps (p:CL_BlockShape) =
    CL_Option_getD (OPTION_MAP (\(x:CL_MemberShape). x.cvT.levelParams) (CL_List_headQ p.members)) []
End

(* Lean: ConLeche.MemberShape.structCtor?  ConLeche/Kernel/Inductives/BlockShape.lean:104-108 *)
Definition CL_MemberShape_structCtorQ_def:
  CL_MemberShape_structCtorQ (ms:CL_MemberShape) =
    case ms.ctors of [(c:CL_ConstantVal # num)] => (if ms.nIdx = 0 then SOME c else NONE) | _ => NONE
End

(* Lean: ConLeche.BlockShape.formers  ConLeche/Kernel/Inductives/BlockShape.lean:135-136 *)
Definition CL_BlockShape_formers_def:
  CL_BlockShape_formers (p:CL_BlockShape) = MAP (\(x:CL_MemberShape). x.cvT) p.members
End

(* Lean: ConLeche.BlockShape.nIdxs  ConLeche/Kernel/Inductives/BlockShape.lean:161-162 *)
Definition CL_BlockShape_nIdxs_def:
  CL_BlockShape_nIdxs (p:CL_BlockShape) = MAP (\(x:CL_MemberShape). x.nIdx) p.members
End

(* Lean: ConLeche.BlockShape.withSort  ConLeche/Kernel/Inductives/BlockShape.lean:189-193 *)
Definition CL_BlockShape_withSort_def:
  CL_BlockShape_withSort (p:CL_BlockShape) s =
    (<| members := p.members ; recs := p.recs ; nP := p.nP ; elim := p.elim ; resSort := s ; large := p.large ; isProp := (CL_Level_isEquiv s CL_Level_zero = SOME T) |> : CL_BlockShape)
End

(* Lean: ConLeche.BlockShape.memberCtors  ConLeche/Kernel/Inductives/BlockShape.lean:138-140 *)
Definition CL_BlockShape_memberCtors_def:
  CL_BlockShape_memberCtors (p:CL_BlockShape) = MAP (\(x:CL_MemberShape). x.ctors) p.members
End

(* Lean: ConLeche.instInhabitedRecShape  ConLeche/Kernel/Inductives/BlockShape.lean:102-102 *)
Definition CL_instInhabitedRecShape_def:
  CL_instInhabitedRecShape =
    <| cvR := CL_instInhabitedConstantVal ; rP := 0 ; mI := 0 ; tgt := 0 ; rules := [] ; isK := F |>
End

(* Lean: ConLeche.BlockShape.majorIdxAt  ConLeche/Kernel/Inductives/BlockShape.lean:184-187 *)
Definition CL_BlockShape_majorIdxAt_def:
  CL_BlockShape_majorIdxAt (p:CL_BlockShape) r = (CL_List_getD p.recs r CL_instInhabitedRecShape).mI
End

(* Lean: ConLeche.BlockShape.rulePrefixAt  ConLeche/Kernel/Inductives/BlockShape.lean:176-182 *)
Definition CL_BlockShape_rulePrefixAt_def:
  CL_BlockShape_rulePrefixAt (p:CL_BlockShape) r = (CL_List_getD p.recs r CL_instInhabitedRecShape).rP
End

(* Lean: ConLeche.numCtorsOf  ConLeche/Kernel/Inductives/BlockShape.lean:147-151 *)
Definition CL_numCtorsOf_def:
  CL_numCtorsOf [] = 0 /\
  CL_numCtorsOf ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) = LENGTH ms.ctors + CL_numCtorsOf rest
End

(* Lean: ConLeche.BlockShape.numCtors  ConLeche/Kernel/Inductives/BlockShape.lean:157-158 *)
Definition CL_BlockShape_numCtors_def:
  CL_BlockShape_numCtors (p:CL_BlockShape) = CL_numCtorsOf p.members
End

(* Lean: ConLeche.blockRecLpsOk  ConLeche/Kernel/Inductives/BlockShape.lean:329-337 *)
Definition CL_blockRecLpsOk_def:
  CL_blockRecLpsOk (p:CL_BlockShape) <=>
    EVERY
      (\rc.
         if p.large then
           rc.cvR.levelParams = p.elim :: CL_BlockShape_lps p
         else
           rc.cvR.levelParams = CL_BlockShape_lps p)
      p.recs
End

(* Lean: ConLeche.blockRecNameSetOk  ConLeche/Kernel/Inductives/BlockShape.lean:339-361 *)
Definition CL_blockRecNameSetOk_def:
  CL_blockRecNameSetOk (p:CL_BlockShape) <=>
    let want = MAP (\(ms:CL_MemberShape). CL_Name_str ms.cvT.name (CL_Str "rec")) p.members in
    let got = MAP (\rc. rc.cvR.name) p.recs in
    (LENGTH got = LENGTH want /\ EVERY (\n. MEM n got) want) /\ EVERY (\n. MEM n want) got
End

(* Lean: ConLeche.blockRecNamesUnreserved  ConLeche/Kernel/Inductives/BlockShape.lean:363-372 *)
Definition CL_blockRecNamesUnreserved_def:
  CL_blockRecNamesUnreserved (p:CL_BlockShape) <=> EVERY (\rc. CL_reservedRecName rc.cvR.name <=> F) p.recs
End

(* Lean: ConLeche.blockSplitRecs  ConLeche/Kernel/Inductives/BlockShape.lean:226-232 *)
Definition CL_blockSplitRecs_def:
  CL_blockSplitRecs [] = SOME [] /\
  CL_blockSplitRecs (CL_ConstantInfo_recInfo cvR mI rP isK rules :: rest) =
    OPTION_MAP
      (\(rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
         (cvR, (mI, (rP, (isK, rules)))) :: rs)
      (CL_blockSplitRecs rest) /\
  CL_blockSplitRecs _ = NONE
End

(* Lean: ConLeche.blockSplitCtors  ConLeche/Kernel/Inductives/BlockShape.lean:234-239 *)
Definition CL_blockSplitCtors_def:
  CL_blockSplitCtors (CL_ConstantInfo_ctorInfo cvC nP nF _ :: rest) =
    OPTION_MAP
      (\(q:(CL_ConstantVal # (num # num)) list # (CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
         ((cvC, (nP, nF)) :: FST q, SND q))
      (CL_blockSplitCtors rest) /\
  CL_blockSplitCtors rest =
    OPTION_MAP (\(rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list). ([], rs))
      (CL_blockSplitRecs rest)
End

(* Lean: ConLeche.blockSplit  ConLeche/Kernel/Inductives/BlockShape.lean:241-247 *)
Definition CL_blockSplit_def:
  CL_blockSplit (CL_ConstantInfo_indInfo cvT _ :: rest) =
    OPTION_MAP
      (\(q:CL_ConstantVal list # ((CL_ConstantVal # (num # num)) list # (CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list)).
         (cvT :: FST q, SND q))
      (CL_blockSplit rest) /\
  CL_blockSplit rest =
    OPTION_MAP
      (\(q:(CL_ConstantVal # (num # num)) list # (CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
         ([], (FST q, SND q)))
      (CL_blockSplitCtors rest)
End

(* Lean: ConLeche.ctorMember?  ConLeche/Kernel/Inductives/BlockShape.lean:305-312 *)
Definition CL_ctorMemberQ_def:
  CL_ctorMemberQ names lps nP (c:CL_ConstantVal # num) =
    case CL_Expr_stripPis (nP + SND c) (FST c).type of
      SOME (_, cbody) => CL_memberIdxAtQ names (MAP CL_Level_param lps) (CL_Expr_getAppFn cbody)
    | NONE => NONE
End

(* Lean: ConLeche.blockGroups  ConLeche/Kernel/Inductives/BlockShape.lean:314-327 *)
Definition CL_blockGroups_def:
  CL_blockGroups names lps nP k (cs:(CL_ConstantVal # num) list) =
    if k = 1 then
      [cs]
    else
      MAP (\m. FILTER (\(c:CL_ConstantVal # num). CL_ctorMemberQ names lps nP c = SOME m) cs) (COUNT_LIST k)
End

(* Lean: ConLeche.blockCounts.recCountsError  ConLeche/Kernel/Inductives/BlockShape.lean:301-303 *)
Definition CL_blockCounts_recCountsError_def:
  CL_blockCounts_recCountsError rn TT k nC nPd =
    CL_CheckError_invalid
      (I (CL_Str "the argument counts of recursor ") ++ CL_Name_render rn ++
         I (CL_Str " do not fit the block of ") ++
         CL_Name_render TT ++
         I (CL_Str " (") ++
         CL_Nat_repr k ++
         I (CL_Str " inductive types, ") ++
         CL_Nat_repr nC ++
         I (CL_Str " constructors, ") ++
         CL_Nat_repr nPd ++
         I (CL_Str " parameters)"))
End

(* Lean: ConLeche.blockCounts  ConLeche/Kernel/Inductives/BlockShape.lean:268-303 *)
Definition CL_blockCounts_def:
  CL_blockCounts nPd k nC nR (cvT:CL_ConstantVal) r =
    case CL_Expr_piBinders cvT.type of
      (bs, CL_Expr_sort _) =>
          (if nPd <= LENGTH bs then
             CL_Except_ok (nPd, LENGTH bs - nPd)
           else
             CL_Except_error
               (CL_CheckError_invalid
                  (I (CL_Str "inductive type ") ++ CL_Name_render cvT.name ++ I (CL_Str " declares ") ++
                     CL_Nat_repr nPd ++
                     I (CL_Str " parameters, but its type has ") ++
                     CL_Nat_repr (LENGTH bs) ++
                     I (CL_Str " binders"))))
    | _ =>
          (case r of
             NONE =>
                 CL_Except_error
                   (CL_CheckError_invalid
                      (I (CL_Str "no recursor of the block eliminates ") ++ CL_Name_render cvT.name))
           | SOME (rn, (mI, rP)) =>
                 (if rP < nC + k \/ mI < rP then
                    CL_Except_error (CL_blockCounts_recCountsError rn cvT.name k nC nPd)
                  else if rP - (nC + k) = nPd then
                    CL_Except_ok (nPd, mI - rP)
                  else if k < nR /\ nPd + nR + nC <= rP then
                    CL_Except_ok (nPd, mI - rP)
                  else
                    CL_Except_error (CL_blockCounts_recCountsError rn cvT.name k nC nPd)))
End

(* Lean: ConLeche.recTargetOf  ConLeche/Kernel/Inductives/BlockShape.lean:249-266 *)
Definition CL_recTargetOf_def:
  CL_recTargetOf names mI ty =
    case CL_Expr_stripPis mI ty of
      SOME (_, CL_Expr_forallE dom _) =>
          CL_Option_getD
            (case CL_Expr_getAppFn dom of
               CL_Expr_const n _ => CL_List_findIdxQ (\x. x = n) names
             | _ => NONE)
            (LENGTH names)
    | _ => LENGTH names
End

(* Lean: ConLeche.blockMemberCounts  ConLeche/Kernel/Inductives/BlockShape.lean:374-388 *)
Definition CL_blockMemberCounts_def:
  CL_blockMemberCounts nPd k nC names (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list)
    _
    [] =
    CL_Except_ok [] /\
  CL_blockMemberCounts nPd k nC names (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list)
    m
    ((cvT:CL_ConstantVal) :: (ts:CL_ConstantVal list)) =
    (let r = OPTION_MAP
             (\(q:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
                ((FST q).name, (FST (SND q), FST (SND (SND q)))))
             (FIND
                (\(q:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
                   CL_recTargetOf names (FST (SND q)) (FST q).type = m)
                rs) in
     case CL_blockCounts nPd k nC (LENGTH rs) cvT r of
       CL_Except_ok c =>
           CL_Except_map (\ns. SND c :: ns) (CL_blockMemberCounts nPd k nC names rs (m + 1) ts)
     | CL_Except_error e => CL_Except_error e)
End

(* Lean: ConLeche.readBlock  ConLeche/Kernel/Inductives/BlockShape.lean:390-463 *)
Definition CL_readBlock_def:
  CL_readBlock nPd block =
    let head = CL_Option_getD (OPTION_MAP (\x. CL_ConstantInfo_name x) (CL_List_headQ block)) CL_Name_anonymous in
    case CL_blockSplit block of
      SOME ((cvTs:CL_ConstantVal list), ((cs:(CL_ConstantVal # (num # num)) list), (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list))) =>
          (case (cvTs, rs) of
             ((cvT0:CL_ConstantVal) :: _, ((cvR0:CL_ConstantVal), (_, (_, _))) :: _) =>
                 (let lps = cvT0.levelParams in
                  let names = MAP (\(x:CL_ConstantVal). x.name) cvTs in
                  let k = LENGTH cvTs in
                  case CL_blockMemberCounts nPd k (LENGTH cs) names rs 0 cvTs of
                    CL_Except_error e => CL_Except_error e
                  | CL_Except_ok nIdxs =>
                        (let nP = nPd in
                         case FIND (\(c:CL_ConstantVal). c.levelParams <> lps) cvTs of
                           SOME (c:CL_ConstantVal) =>
                               CL_Except_error
                                 (CL_CheckError_invalid
                                    (I (CL_Str "inductive type ") ++ CL_Name_render c.name ++
                                       I (CL_Str " declares universe parameters ") ++
                                       CL_List_toString CL_Name_render c.levelParams ++
                                       I (CL_Str ", but ") ++
                                       CL_Name_render cvT0.name ++
                                       I (CL_Str " declares ") ++
                                       CL_List_toString CL_Name_render lps))
                         | NONE =>
                               (case FIND (\(c:CL_ConstantVal # (num # num)). FST (SND c) <> nP) cs of
                                  SOME (c:CL_ConstantVal # (num # num)) =>
                                      CL_Except_error
                                        (CL_CheckError_invalid
                                           (I (CL_Str "constructor ") ++ CL_Name_render (FST c).name ++
                                              I (CL_Str " declares ") ++
                                              CL_Nat_repr (FST (SND c)) ++
                                              I (CL_Str " parameters, but the block declares ") ++
                                              CL_Nat_repr nP))
                                | NONE =>
                                      (case FIND (\(c:CL_ConstantVal # (num # num)). (FST c).levelParams <> lps) cs of
                                         SOME (c:CL_ConstantVal # (num # num)) =>
                                             (let owner = (if k = 1 then
                                                       I (CL_Str "its type ") ++ CL_Name_render cvT0.name ++
                                                         I (CL_Str " declares")
                                                     else
                                                       CL_Str "the block's inductive types declare") in
                                              CL_Except_error
                                                (CL_CheckError_invalid
                                                   (I (CL_Str "constructor ") ++ CL_Name_render (FST c).name ++
                                                      I (CL_Str " declares universe parameters ") ++
                                                      CL_List_toString CL_Name_render (FST c).levelParams ++
                                                      I (CL_Str ", but ") ++
                                                      I owner ++
                                                      I (CL_Str " ") ++
                                                      CL_List_toString CL_Name_render lps)))
                                       | NONE =>
                                             (let s = (case CL_Expr_stripPis (nP + CL_List_headD nIdxs 0) cvT0.type of
                                                       SOME (_, CL_Expr_sort s) => s
                                                     | _ => CL_Level_zero) in
                                              let isProp = (CL_Level_isEquiv s CL_Level_zero = SOME T) in
                                              let ctors = MAP
                                                      (\(c:CL_ConstantVal # (num # num)).
                                                         (FST c, SND (SND c)))
                                                      cs in
                                              let groups = CL_blockGroups names lps nP k ctors in
                                              let members = MAP
                                                      (\(a:(CL_ConstantVal # num) # (CL_ConstantVal # num) list).
                                                         (<| cvT := FST (FST a) ; declared := FST (FST a) ; nIdx := SND (FST a) ; ctors := SND a |> : CL_MemberShape))
                                                      (ZIP (ZIP (cvTs, nIdxs), groups)) in
                                              let recsL = MAP
                                                      (\(r:CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))).
                                                         <| cvR := FST r ;
                                                            rP := FST (SND (SND r)) ;
                                                            mI := FST (SND r) ;
                                                            tgt := CL_recTargetOf names (FST (SND r))
                                                                   (FST r).type ;
                                                            rules := SND (SND (SND (SND r))) ;
                                                            isK := FST (SND (SND (SND r))) |>)
                                                      rs in
                                              let largeQ = (case cvR0.levelParams of
                                                       elim :: relps =>
                                                           (if relps = lps /\ ~MEM elim lps then
                                                              SOME elim
                                                            else
                                                              NONE)
                                                     | [] => NONE) in
                                              case largeQ of
                                                SOME elim =>
                                                    CL_Except_ok
                                                      (<| members := members ; recs := recsL ; nP := nP ; elim := elim ; resSort := s ; large := T ; isProp := isProp |> : CL_BlockShape)
                                              | NONE =>
                                                    CL_Except_ok
                                                      (<| members := members ; recs := recsL ; nP := nP ; elim := CL_Name_anonymous ; resSort := s ; large := F ; isProp := isProp |> : CL_BlockShape))))))
           | ([], _) =>
                 CL_Except_error
                   (CL_CheckError_invalid
                      (I (CL_Str "inductive block ") ++ CL_Name_render head ++
                         I (CL_Str " declares no inductive type")))
           | (_ :: _, []) =>
                 CL_Except_error
                   (CL_CheckError_invalid
                      (I (CL_Str "inductive block ") ++ CL_Name_render head ++
                         I
                           (CL_Str
                              " carries no recursor records; the input must carry the recursors of every inductive block"))))
    | NONE =>
          CL_Except_error
            (CL_CheckError_invalid
               (I (CL_Str "inductive block ") ++ CL_Name_render head ++
                  I
                    (CL_Str
                       ": its records are not the inductive types, then the constructors, then the recursors")))
End
