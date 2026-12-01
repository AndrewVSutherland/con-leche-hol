Theory CLT3_Cached_CheckerC
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_IndBlock CLT3_Cached_IndPass CLT3_Cached_IndPositivity CLT3_Cached_IndRec CLT3_Cached_IndTail CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Install CLT3_Kernel_Name CLT_Kernel_Basis CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Expr.dropVarsC  ConLeche/Cached/CheckerC.lean:71-75 *)
Definition CL_Cached_Expr_dropVarsC_def:
  CL_Cached_Expr_dropVarsC 0 e = e /\
  CL_Cached_Expr_dropVarsC (SUC n) e =
    CL_Cached_Expr_dropVarsC n (CL_Expr_instantiate1C e (CL_Expr_sort CL_Level_zero) 0)
End

(* Lean: ConLeche.Cached.recFireC  ConLeche/Cached/CheckerC.lean:77-90 *)
Definition CL_Cached_recFireC_def:
  CL_Cached_recFireC (p:CL_BlockShape) rc =
    if rc.tgt < CL_BlockShape_k p then
      CL_RecRuleFire_plain
    else
      case CL_Expr_stripPis rc.mI rc.cvR.type of
        SOME (_, CL_Expr_forallE dom _) =>
            (case CL_Expr_getAppFn dom of
               CL_Expr_const _ us =>
                   (let nI = rc.mI - rc.rP in
                    let args = CL_Expr_getAppArgs dom in
                    CL_RecRuleFire_nested us
                      (MAP (CL_Cached_Expr_dropVarsC nI) (TAKE (LENGTH args - nI) args)))
             | _ => CL_RecRuleFire_plain)
      | _ => CL_RecRuleFire_plain
End

(* Lean: ConLeche.Cached.blockRecsC  ConLeche/Cached/CheckerC.lean:92-97 *)
Definition CL_Cached_blockRecsC_def:
  CL_Cached_blockRecsC (p:CL_BlockShape) [] = [] /\
  CL_Cached_blockRecsC (p:CL_BlockShape) (rc :: rest) =
    CL_ConstantInfo_recInfo rc.cvR rc.mI rc.rP rc.isK
      (MAP
         (\(x:CL_RecRule).
            (<| ctor := x.ctor ; nfields := x.nfields ; fire := CL_Cached_recFireC p rc ; rhs := x.rhs |> : CL_RecRule))
         rc.rules) ::
      CL_Cached_blockRecsC p rest
End

(* Lean: ConLeche.Cached.blockIsRecC  ConLeche/Cached/CheckerC.lean:65-69 *)
Definition CL_Cached_blockIsRecC_def:
  CL_Cached_blockIsRecC (p:CL_BlockShape) <=>
    EXISTS
      (\(ms:CL_MemberShape).
         EXISTS
           (\(c:CL_ConstantVal # num). CL_Expr_piDomsMentionAnyC (CL_BlockShape_memberNames p) (FST c).type)
           ms.ctors)
      p.members
End

(* Lean: ConLeche.Cached.blockConstantsC  ConLeche/Cached/CheckerC.lean:99-102 *)
Definition CL_Cached_blockConstantsC_def:
  CL_Cached_blockConstantsC (p:CL_BlockShape) =
    CL_blockFormers p (CL_Cached_blockIsRecC p) ++ CL_blockCtors p ++ CL_Cached_blockRecsC p p.recs
End

(* Lean: ConLeche.Cached.structProjBodiesGoC  ConLeche/Cached/CheckerC.lean:28-35 *)
Definition CL_Cached_structProjBodiesGoC_def:
  CL_Cached_structProjBodiesGoC TT vs 0 _ _ = SOME [] /\
  CL_Cached_structProjBodiesGoC TT vs (SUC k) i (CL_Expr_forallE fdom body) =
    OPTION_MAP (\x. CL_Expr_instantiateLiftC fdom vs 0 :: x)
      (CL_Cached_structProjBodiesGoC TT (CL_structProjArgP TT i :: vs) k (i + 1) body) /\
  CL_Cached_structProjBodiesGoC TT vs (SUC _) _ _ = NONE
End

(* Lean: ConLeche.Cached.structProjBodiesC  ConLeche/Cached/CheckerC.lean:37-42 *)
Definition CL_Cached_structProjBodiesC_def:
  CL_Cached_structProjBodiesC TT nP nF cty =
    case CL_Expr_stripPis nP cty of
      SOME (_, r) =>
          OPTION_MAP (\x. x) (CL_Cached_structProjBodiesGoC TT (REVERSE (CL_structProjPs nP)) nF 0 r)
    | NONE => NONE
End

(* Lean: ConLeche.Cached.blockTablesC  ConLeche/Cached/CheckerC.lean:44-55 *)
Definition CL_Cached_blockTablesC_def:
  CL_Cached_blockTablesC (p:CL_BlockShape) [] = SOME [] /\
  CL_Cached_blockTablesC (p:CL_BlockShape) ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    (case CL_MemberShape_structCtorQ ms of
       SOME (c:CL_ConstantVal # num) =>
           (case CL_Cached_structProjBodiesC ms.declared.name p.nP (SND c) (FST c).type of
              NONE => NONE
            | SOME bodies =>
                  OPTION_MAP
                    (\(x:CL_ProjTable list).
                       (<| structName := ms.declared.name ; levelParams := CL_BlockShape_lps p ; numParams := p.nP ; ctor := (FST c).name ; numFields := SND c ; bodies := bodies |> : CL_ProjTable) ::
                         x)
                    (CL_Cached_blockTablesC p rest))
     | NONE => CL_Cached_blockTablesC p rest)
End

(* Lean: ConLeche.Cached.checkBlockPassS  ConLeche/Cached/CheckerC.lean:216-230 *)
Definition CL_Cached_checkBlockPassS_def:
  CL_Cached_checkBlockPassS mode (fe:CL_FEnv) (p0:CL_BlockShape) isRec =
    CL_StateT_bind (CL_Cached_checkBlockIndsC mode fe p0 isRec) (\(xx:CL_FEnv # CL_BlockShape).
    let ((fe1:CL_FEnv), (p1:CL_BlockShape)) = xx in
    CL_StateT_bind CL_Cached_flushC (\xr.
    CL_StateT_bind (CL_Cached_checkBlockCtorsC mode fe1 fe1 p1 p1.members) (\xr1.
    CL_StateT_bind (CL_Cached_blockNestCtxC p1 (CL_FEnv_findQ fe1)) (\(xx1:CL_NestCtx # CL_Expr list).
    let ((ctx:CL_NestCtx), holes) = xx1 in
    CL_StateT_bind (CL_Cached_checkBlockClassesC mode fe1 p1 ctx.params) (\(xx2:CL_ClassRead # CL_TargetMajor list).
    let ((rd:CL_ClassRead), (Ms:CL_TargetMajor list)) = xx2 in
    CL_StateT_bind (CL_Cached_checkBlockPositivityC mode fe1 (CL_FEnv_findQ fe1) p1) (\xx3.
    let (outs, pos) = xx3 in
    CL_StateT_bind (CL_Cached_nestSeedsC mode fe1 ctx (CL_Cached_classSeedsC ctx holes Ms) pos) (\st.
    CL_StateT_pure
      <| env1 := fe1 ;
         p := p1 ;
         kinds := CL_nestOutKinds outs ;
         params := ctx.params ;
         rd := rd ;
         cls := Ms ;
         tbl := st.ctorNfs |>)))))))
End

(* Lean: ConLeche.Cached.checkBlockTailS  ConLeche/Cached/CheckerC.lean:232-252 *)
Definition CL_Cached_checkBlockTailS_def:
  CL_Cached_checkBlockTailS mode block (CL_BlockPass env1 p kinds params rd cls tbl) (Q:CL_ProjTable list) =
    CL_StateT_bind (CL_Cached_checkBlockIdxSortsC mode env1 p p.members) (\xr.
    let fe2 = CL_Cached_consBlockCtorsF p.nP (CL_BlockShape_ctorGroups p) env1 in
    CL_StateT_bind CL_Cached_flushC (\xr1.
    CL_StateT_bind (CL_Cached_genRecCheckC mode fe2 p (CL_blockNestedBit p kinds) params tbl rd cls block) (\(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_StateT_bind (CL_streamKCheck p p.recs out) (\xr2.
    let feG = CL_FEnv_overlay fe2 (REVERSE (CL_Cached_blockRecInfosTC p 0 out)) in
    CL_StateT_bind CL_Cached_flushC (\xr3.
    CL_StateT_bind (CL_Cached_streamRecsCheckC mode feG p.recs out) (\xr4.
    CL_StateT_bind CL_Cached_flushC (\xr5. CL_Cached_checkBlockTablesC fe2 Q)))))))
End

(* Lean: ConLeche.Cached.reduceMemberS  ConLeche/Cached/CheckerC.lean:254-265 *)
Definition CL_Cached_reduceMemberS_def:
  CL_Cached_reduceMemberS mode (fe:CL_FEnv) (ms:CL_MemberShape) nP =
    if CL_formerDefHeaded ms.cvT then
      if MEM ms.cvT.name CL_declinedAtDefinition then
        CL_StateT_throw
          (CL_CheckError_notImplemented
             (I (CL_Str "this family stored at a definition (") ++ CL_Name_render ms.cvT.name ++
                I (CL_Str ")")))
      else
        CL_StateT_bind (CL_Cached_checkConstantValC mode fe ms.cvT F F F) (\xr.
        CL_StateT_bind (CL_Cached_reducedFormerC mode fe ms.cvT (nP + ms.nIdx)) (\(cvR:CL_ConstantVal).
        CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 ms.cvT.type cvR.type) (\r.
        let xdo_jp = (\xr1.
                 CL_StateT_pure
                   (<| cvT := cvR ; declared := ms.declared ; nIdx := ms.nIdx ; ctors := ms.ctors |> : CL_MemberShape)) in
        if r then
          xdo_jp ()
        else
          CL_StateT_bind (CL_StateT_throw
               (CL_CheckError_invalid
                  (CL_Str "direct sum: a type former's declared type and its reduct differ"))) (\xr1.
          xdo_jp xr1))))
    else
      CL_StateT_pure ms
End

(* Lean: ConLeche.Cached.reduceMembersS  ConLeche/Cached/CheckerC.lean:267-274 *)
Definition CL_Cached_reduceMembersS_def:
  CL_Cached_reduceMembersS mode (fe:CL_FEnv) nP [] = CL_StateT_pure [] /\
  CL_Cached_reduceMembersS mode (fe:CL_FEnv) nP ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    CL_StateT_bind CL_Cached_flushC (\xr.
    CL_StateT_bind (CL_Cached_reduceMemberS mode fe ms nP) (\(ms':CL_MemberShape).
    CL_StateT_bind (CL_Cached_reduceMembersS mode fe nP rest) (\(rest':CL_MemberShape list).
    CL_StateT_pure (ms' :: rest'))))
End

(* Lean: ConLeche.Cached.checkBlockKS  ConLeche/Cached/CheckerC.lean:276-288 *)
Definition CL_Cached_checkBlockKS_def:
  CL_Cached_checkBlockKS mode (fe:CL_FEnv) block (p0:CL_BlockShape) =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      CL_StateT_bind (CL_Cached_reduceMembersS mode fe p0.nP p0.members) (\(ms:CL_MemberShape list).
                      CL_StateT_bind CL_Cached_flushC (\xr2.
                      CL_StateT_bind (CL_Cached_checkBlockPassS mode fe
                           (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)
                           (CL_Cached_blockIsRecC p0)) (\(q:CL_FEnv CL_BlockPass).
                      CL_StateT_bind (CL_unwrapOr (CL_Cached_blockTablesC p0 p0.members)
                           (CL_CheckError_internal (CL_Str "direct structure: projection bodies"))) (\(Q:CL_ProjTable list).
                      CL_StateT_bind (CL_Cached_checkBlockTailS mode block q Q) (\xr3.
                      CL_StateT_pure (CL_FEnv_pushDelta (CL_Cached_blockConstantsC p0) Q fe))))))) in
             if ~MEM CL_boolTrueName (CL_BlockShape_memberNames p0) /\
                ~MEM CL_boolFalseName (CL_BlockShape_memberNames p0) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       [CL_Char_ofNat 100;
                        CL_Char_ofNat 105;
                        CL_Char_ofNat 114;
                        CL_Char_ofNat 101;
                        CL_Char_ofNat 99;
                        CL_Char_ofNat 116;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 114;
                        CL_Char_ofNat 101;
                        CL_Char_ofNat 99;
                        CL_Char_ofNat 58;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 102;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 109;
                        CL_Char_ofNat 105;
                        CL_Char_ofNat 108;
                        CL_Char_ofNat 121;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 116;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 32;
                        CL_Char_ofNat 96;
                        CL_Char_ofNat 66;
                        CL_Char_ofNat 111;
                        CL_Char_ofNat 111;
                        CL_Char_ofNat 108;
                        CL_Char_ofNat 96;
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
                        CL_Char_ofNat 110;
                        CL_Char_ofNat 97;
                        CL_Char_ofNat 109;
                        CL_Char_ofNat 101])) (\xr1.
               xdo_jp xr1)) in
    if ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p0)) /\
       ALL_DISTINCT (CL_BlockShape_memberNames p0) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "direct rec: duplicate constructor"))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.opB  ConLeche/Cached/CheckerC.lean:164-166 *)
Definition CL_Cached_opB_def:
  CL_Cached_opB mode (fe:CL_FEnv) d a b = CL_Cached_defeqI mode fe F CL_checkFuel d a b
End

(* Lean: ConLeche.Cached.opI  ConLeche/Cached/CheckerC.lean:155-158 *)
Definition CL_Cached_opI_def:
  CL_Cached_opI mode (fe:CL_FEnv) d e = CL_Cached_inferI mode fe F CL_checkFuel F d e
End

(* Lean: ConLeche.Cached.opS  ConLeche/Cached/CheckerC.lean:168-170 *)
Definition CL_Cached_opS_def:
  CL_Cached_opS mode (fe:CL_FEnv) d e = CL_Cached_ensureSortI mode fe F CL_checkFuel d e
End

(* Lean: ConLeche.Cached.opW  ConLeche/Cached/CheckerC.lean:160-162 *)
Definition CL_Cached_opW_def:
  CL_Cached_opW mode (fe:CL_FEnv) d e = CL_Cached_whnfI mode fe F CL_checkFuel d e
End

(* Lean: ConLeche.Cached.sharedOpsC  ConLeche/Cached/CheckerC.lean:172-178 *)
Definition CL_Cached_sharedOpsC_def:
  CL_Cached_sharedOpsC mode (fe:CL_FEnv) =
    <| inferType := (\x d e. CL_Cached_opI mode fe d e) ;
       isDefEq := (\x d a b. CL_Cached_opB mode fe d a b) ;
       ensureSort := (\x d e. CL_Cached_opS mode fe d e) ;
       whnf := (\x d e. CL_Cached_opW mode fe d e) |>
End

(* Lean: ConLeche.ConstantVal.atLpsC  ConLeche/Cached/CheckerC.lean:123-126 *)
Definition CL_ConstantVal_atLpsC_def:
  CL_ConstantVal_atLpsC (cv:CL_ConstantVal) ps =
    (<| name := cv.name ; levelParams := ps ; type := CL_Expr_instLevelParams cv.levelParams (MAP CL_Level_param ps) cv.type |> : CL_ConstantVal)
End

(* Lean: ConLeche.ConstantInfo.atLpsC  ConLeche/Cached/CheckerC.lean:128-142 *)
Definition CL_ConstantInfo_atLpsC_def:
  CL_ConstantInfo_atLpsC ci ps =
    let lps = (CL_ConstantInfo_toConstantVal ci).levelParams in
    let us = MAP CL_Level_param ps in
    case ci of
      CL_ConstantInfo_axiomInfo cv => CL_ConstantInfo_axiomInfo (CL_ConstantVal_atLpsC cv ps)
    | CL_ConstantInfo_defnInfo cv v h =>
          CL_ConstantInfo_defnInfo (CL_ConstantVal_atLpsC cv ps) (CL_Expr_instLevelParams lps us v) h
    | CL_ConstantInfo_thmInfo cv => CL_ConstantInfo_thmInfo (CL_ConstantVal_atLpsC cv ps)
    | CL_ConstantInfo_indInfo cv caps => CL_ConstantInfo_indInfo (CL_ConstantVal_atLpsC cv ps) caps
    | CL_ConstantInfo_ctorInfo cv nP nF TT =>
          CL_ConstantInfo_ctorInfo (CL_ConstantVal_atLpsC cv ps) nP nF TT
    | CL_ConstantInfo_recInfo cv mI rP isK rules =>
          CL_ConstantInfo_recInfo (CL_ConstantVal_atLpsC cv ps) mI rP isK
            (MAP
               (\(rl:CL_RecRule).
                  (<| ctor := rl.ctor ; nfields := rl.nfields ; fire := CL_RecRuleFire_atLps lps us rl.fire ; rhs := CL_Expr_instLevelParams lps us rl.rhs |> : CL_RecRule))
               rules)
End
