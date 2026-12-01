Theory CLT3_Cached_IndRec
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_IndPass CLT3_Cached_IndPositivity CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockRec CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.targetCanonParamsC  ConLeche/Cached/IndRec.lean:157-159 *)
Definition CL_Cached_targetCanonParamsC_def:
  CL_Cached_targetCanonParamsC pfvs e = CL_Expr_replaceFVarsC (\i. oEL i pfvs) e
End

(* Lean: ConLeche.Cached.blockRecInfosBare  ConLeche/Cached/IndRec.lean:41-45 *)
Definition CL_Cached_blockRecInfosBare_def:
  CL_Cached_blockRecInfosBare (p:CL_BlockShape) _ [] = [] /\
  CL_Cached_blockRecInfosBare (p:CL_BlockShape) m
    (((cvRa:CL_ConstantVal), _) :: (rest:(CL_ConstantVal # num) list)) =
    CL_ConstantInfo_recInfo cvRa (CL_BlockShape_majorIdxAt p m) (CL_BlockShape_rulePrefixAt p m) F [] ::
      CL_Cached_blockRecInfosBare p (m + 1) rest
End

(* Lean: ConLeche.Cached.classFeROvl  ConLeche/Cached/IndRec.lean:47-57 *)
Definition CL_Cached_classFeROvl_def:
  CL_Cached_classFeROvl (p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) recCls
    (fe:CL_FEnv) =
    CL_FEnv_overlay fe
      (REVERSE
         (CL_Cached_blockRecInfosBare p 0
            (MAP
               (\(x:CL_ConstantVal # num).
                  let ((cv:CL_ConstantVal), c) = x in
                  (cv, (CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx))
               (ZIP (cvGs, recCls)))))
End

(* Lean: ConLeche.Cached.classFormerTyC  ConLeche/Cached/IndRec.lean:316-324 *)
Definition CL_Cached_classFormerTyC_def:
  CL_Cached_classFormerTyC mode (fe:CL_FEnv) (formers:CL_ConstantVal list) (M:CL_TargetMajor) =
    case M.member of
      SOME t => CL_StateT_pure (CL_List_getD formers t CL_instInhabitedConstantVal).type
    | NONE =>
          (case CL_FEnv_findQ fe M.ind of
             SOME (CL_ConstantInfo_indInfo cv caps) =>
                 CL_StateT_bind (CL_Cached_familyTelescopeC mode fe cv caps) (\ty.
                 CL_StateT_pure (CL_Expr_instLevelParams cv.levelParams M.lvls ty))
           | _ =>
                 CL_StateT_throw
                   (CL_CheckError_internal (CL_Str "generated recursor: a class's former vanished")))
End

(* Lean: ConLeche.ClassGen.majorC  ConLeche/Cached/IndRec.lean:68-74 *)
Definition CL_ClassGen_majorC_def:
  CL_ClassGen_majorC (g:CL_ClassGen) c d =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    case CL_Expr_instPisWithC ci.ds (CL_List_getD g.formerTys c CL_instInhabitedExpr) of
      NONE => NONE
    | SOME ty =>
          (case CL_openPisAtFvarsC ci.nIdx ty d of
             NONE => NONE
           | SOME xx =>
                 (let (ifs, _) = xx in
                  SOME (ifs, CL_Expr_mkAppN (CL_Expr_const ci.ind ci.lvls) (ci.ds ++ ifs))))
End

(* Lean: ConLeche.Cached.classGenRecTyC  ConLeche/Cached/IndRec.lean:122-129 *)
Definition CL_Cached_classGenRecTyC_def:
  CL_Cached_classGenRecTyC (g:CL_ClassGen) c =
    let pre = g.pre in
    let rP = LENGTH pre in
    case CL_ClassGen_majorC g c rP of
      NONE => NONE
    | SOME xx =>
          (let (ifs, maj) = xx in
           let t = CL_Expr_fvar (rP + LENGTH ifs) maj in
           SOME
             (CL_Expr_closeTelescopeC (pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) 0
                (CL_Expr_mkAppN (CL_ClassGen_motVar g c) (ifs ++ [t]))))
End

(* Lean: ConLeche.Cached.classConstOkC  ConLeche/Cached/IndRec.lean:328-345 *)
Definition CL_Cached_classConstOkC_def:
  CL_Cached_classConstOkC mode (fe:CL_FEnv) (cv:CL_ConstantVal) =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               let xdo_jp = (\xr3.
                                        let xdo_jp = (\xr4.
                                                 let xdo_jp = (\xr5.
                                                          let xdo_jp = (\xr6.
                                                                   CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel
                                                                        F
                                                                        0
                                                                        cv.type) (\stype.
                                                                   CL_StateT_bind (CL_Cached_ensureSortI mode fe F
                                                                        CL_checkFuel
                                                                        0
                                                                        stype) (\xu.
                                                                   CL_StateT_pure ()))) in
                                                          if CL_Cached_constsResolveFC fe cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_StateT_bind (CL_StateT_throw
                                                                 (CL_Cached_unresolvedConstsErrorLC T
                                                                    (I (CL_Str "type of ") ++
                                                                       CL_Name_render cv.name)
                                                                    cv.type)) (\xr6.
                                                            xdo_jp xr6)) in
                                                 if CL_Expr_allLevelParamsDefinedC cv.levelParams cv.type then
                                                   xdo_jp ()
                                                 else
                                                   CL_StateT_bind (CL_StateT_throw
                                                        (CL_CheckError_invalid
                                                           (I
                                                              (CL_Str
                                                                 "undeclared universe parameter in type of ") ++
                                                              CL_Name_render cv.name))) (\xr5.
                                                   xdo_jp xr5)) in
                                        if CL_Expr_hasFvar cv.type then
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_internal
                                                  (I
                                                     (CL_Str "generated recursor: free variable in type of ") ++
                                                     CL_Name_render cv.name))) (\xr4.
                                          xdo_jp xr4)
                                        else
                                          xdo_jp ()) in
                               if CL_Expr_looseBVarsBounded 0 cv.type then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_internal
                                         (I (CL_Str "generated recursor: loose bound variable in type of ") ++
                                            CL_Name_render cv.name))) (\xr3.
                                 xdo_jp xr3)) in
                      if CL_Name_nodup cv.levelParams then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "duplicate universe parameters in ") ++ CL_Name_render cv.name))) (\xr2.
                        xdo_jp xr2)) in
             if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_notImplemented
                       (I (CL_Str "a declaration at a literal's name with another shape (") ++
                          CL_Name_render cv.name ++
                          I (CL_Str ")")))) (\xr1.
               xdo_jp xr1)) in
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\xr.
      xdo_jp xr)
    else
      xdo_jp ()
End

(* Lean: ConLeche.Cached.classRecTyCheckC  ConLeche/Cached/IndRec.lean:347-352 *)
Definition CL_Cached_classRecTyCheckC_def:
  CL_Cached_classRecTyCheckC mode (fe:CL_FEnv) (cvRi:CL_ConstantVal) (cvG:CL_ConstantVal) =
    CL_StateT_bind (CL_Cached_classConstOkC mode fe cvG) (\xr.
    CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 cvRi.type cvG.type) (\r.
    if r then
      CL_StateT_pure ()
    else
      CL_StateT_throw
        (CL_CheckError_invalid
           (I (CL_Str "generated recursor: the type of ") ++ CL_Name_render cvG.name ++
              I (CL_Str " is not the generated one (official: invalid recursor)")))))
End

(* Lean: ConLeche.Cached.classRecTyOkC  ConLeche/Cached/IndRec.lean:354-366 *)
Definition CL_Cached_classRecTyOkC_def:
  CL_Cached_classRecTyOkC mode (fe:CL_FEnv) (g:CL_ClassGen) k rc (cvRi:CL_ConstantVal) c =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      CL_StateT_bind (CL_unwrapOr (CL_Cached_classGenRecTyC g c)
                           (CL_CheckError_internal (CL_Str "generated recursor: recursor type"))) (\gty.
                      let cvG = (let xsrc = rc.cvR in
                             (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := gty |> : CL_ConstantVal)) in
                      CL_StateT_bind (CL_Cached_classRecTyCheckC mode fe cvRi cvG) (\xr2.
                      CL_StateT_pure cvG))) in
             if rc.rP = g.nP + LENGTH g.slots /\ rc.mI = rc.rP + ci.nIdx then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: the recursor record's rule prefix or major index is not the generated one"))) (\xr1.
               xdo_jp xr1)) in
    if rc.tgt = CL_Option_getD ci.member k then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str "generated recursor: the recursor record's member is not its class's"))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.classRecTysOkC  ConLeche/Cached/IndRec.lean:368-376 *)
Definition CL_Cached_classRecTysOkC_def:
  CL_Cached_classRecTysOkC mode (fe:CL_FEnv) (g:CL_ClassGen) k (rc :: rcs)
    ((cvRi:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    (c :: cs) =
    CL_StateT_bind (CL_Cached_classRecTyOkC mode fe g k rc cvRi c) (\(x:CL_ConstantVal).
    CL_StateT_bind (CL_Cached_classRecTysOkC mode fe g k rcs cvs cs) (\(xs:CL_ConstantVal list).
    CL_StateT_pure (x :: xs))) /\
  CL_Cached_classRecTysOkC mode (fe:CL_FEnv) (g:CL_ClassGen) k [] _ _ = CL_StateT_pure [] /\
  CL_Cached_classRecTysOkC mode (fe:CL_FEnv) (g:CL_ClassGen) k _ _ _ =
    CL_StateT_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list"))
End

(* Lean: ConLeche.ClassGen.ihPartsC  ConLeche/Cached/IndRec.lean:81-85 *)
Definition CL_ClassGen_ihPartsC_def:
  CL_ClassGen_ihPartsC (g:CL_ClassGen) t tele w d =
    case CL_openPisAtFvarsC tele w d of
      NONE => NONE
    | SOME xx =>
          (let (xs, leaf) = xx in
           SOME (xs, DROP (CL_List_getD g.cls t CL_instInhabitedTargetMajor).nPc (CL_Expr_getAppArgsC leaf)))
End

(* Lean: ConLeche.Cached.classGenRuleC  ConLeche/Cached/IndRec.lean:131-151 *)
Definition CL_Cached_classGenRuleC_def:
  CL_Cached_classGenRuleC (g:CL_ClassGen) recOf rlvls c (x:CL_ClassCtor) =
    let pre = g.pre in
    let rP = LENGTH pre in
    case FIND (\x1. let (_, sl) = x1 in case sl of CL_ClassSlot_minor c' CC _ => c' = c /\ CC = x.cv.name | _ => F) (ZIP (COUNT_LIST (LENGTH g.slots), g.slots)) of
      NONE => NONE
    | SOME xx =>
          (let (s, _) = xx in
           case CL_openPisAtFvarsC x.nF x.tyD rP of
             NONE => NONE
           | SOME xx1 =>
                 (let (fvs, _) = xx1 in
                  case CL_Expr_targetPiDomsWithC fvs x.tyN of
                    NONE => NONE
                  | SOME ws =>
                        (let pvars = MAP
                                 (\i.
                                    if i < g.nP then
                                      CL_List_getD g.params i CL_instInhabitedExpr
                                    else
                                      CL_ClassGen_slotVar g (i - g.nP))
                                 (COUNT_LIST rP) in
                         case CL_List_filterMapM_opt (\i. case CL_List_getD x.kinds i CL_ClassField_ordinary of CL_ClassField_ordinary => SOME NONE | CL_ClassField_recursive t tele => (let f = CL_List_getD fvs i CL_instInhabitedExpr in case CL_ClassGen_ihPartsC g t tele (CL_List_getD ws i CL_instInhabitedExpr) (rP + x.nF) of NONE => NONE | SOME xx2 => (let (xs, idx) = xx2 in case recOf t of NONE => NONE | SOME r => SOME (SOME (CL_Expr_closeLamsC (MAP (CL_ClassGen_binder g) xs) (rP + x.nF) (CL_Expr_mkAppN (CL_Expr_const r rlvls) (pvars ++ idx ++ [CL_Expr_mkAppN f xs]))))))) (COUNT_LIST x.nF) of
                           NONE => NONE
                         | SOME ihs =>
                               SOME
                                 (CL_Expr_closeLamsC (pre ++ MAP (CL_ClassGen_binder g) fvs) 0
                                    (CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs))))))
End

(* Lean: ConLeche.Cached.classRuleCheckC  ConLeche/Cached/IndRec.lean:378-398 *)
Definition CL_Cached_classRuleCheckC_def:
  CL_Cached_classRuleCheckC mode (feT:CL_FEnv) (feR:CL_FEnv) (cvR:CL_ConstantVal) n gen =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               CL_StateT_bind CL_Cached_flushC (\xr3.
                               CL_StateT_bind (CL_Cached_inferI mode feR F CL_checkFuel F 0 gen) (\xx.
                               CL_StateT_bind CL_Cached_flushC (\xr4.
                               CL_StateT_bind (CL_unwrapOr (CL_Expr_stripLams n gen)
                                    (CL_CheckError_internal
                                       (I (CL_Str "generated recursor: a rule of ") ++
                                          CL_Name_render cvR.name ++
                                          I
                                            [CL_Char_ofNat 32;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 97;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 955;
                                             CL_Char_ofNat 45;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 108;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 112;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 118;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 114;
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
                                             CL_Char_ofNat 112;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 102;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 120;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 97;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 100;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 104;
                                             CL_Char_ofNat 101;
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
                                             CL_Char_ofNat 102;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 108;
                                             CL_Char_ofNat 100;
                                             CL_Char_ofNat 115]))) (\xx1.
                               let (rbs, _) = xx1 in
                               if EVERY (\b. CL_Cached_constsResolveFC feT b) rbs then
                                 CL_StateT_pure ()
                               else
                                 CL_StateT_throw
                                   (CL_Cached_unresolvedConstsErrorLC T
                                      (I (CL_Str "the domains of a generated rule of ") ++
                                         CL_Name_render cvR.name)
                                      gen)))))) in
                      if CL_Cached_constsResolveFC feR gen then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_Cached_unresolvedConstsErrorLC T
                                (I (CL_Str "generated rule of ") ++ CL_Name_render cvR.name)
                                gen)) (\xr2.
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefinedC cvR.levelParams gen then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_internal
                       (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                          I (CL_Str " names an undeclared universe parameter")))) (\xr1.
               xdo_jp xr1)) in
    if CL_Expr_looseBVarsBounded 0 gen /\ ~CL_Expr_hasFvar gen then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_internal
              (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                 I (CL_Str " is not closed")))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.classRulesOkC  ConLeche/Cached/IndRec.lean:400-411 *)
Definition CL_Cached_classRulesOkC_def:
  CL_Cached_classRulesOkC mode (feT:CL_FEnv) (feR:CL_FEnv) (g:CL_ClassGen) recOf (cvR:CL_ConstantVal) c [] =
    CL_StateT_pure [] /\
  CL_Cached_classRulesOkC mode (feT:CL_FEnv) (feR:CL_FEnv) (g:CL_ClassGen) recOf (cvR:CL_ConstantVal) c
    ((x:CL_ClassCtor) :: (xs:CL_ClassCtor list)) =
    CL_StateT_bind (CL_unwrapOr (CL_Cached_classGenRuleC g recOf (MAP CL_Level_param cvR.levelParams) c x)
         (CL_CheckError_invalid
            (I (CL_Str "generated recursor: the rule of ") ++ CL_Name_render x.cv.name ++
               I (CL_Str " calls a class whose recursor the stream omits (official: unknown constant)")))) (\gen.
    CL_StateT_bind (CL_Cached_classRuleCheckC mode feT feR cvR (g.nP + LENGTH g.slots + x.nF) gen) (\xr.
    CL_StateT_bind (CL_Cached_classRulesOkC mode feT feR g recOf cvR c xs) (\rs. CL_StateT_pure (gen :: rs))))
End

(* Lean: ConLeche.Cached.classRecsRulesOkC  ConLeche/Cached/IndRec.lean:413-420 *)
Definition CL_Cached_classRecsRulesOkC_def:
  CL_Cached_classRecsRulesOkC mode (feT:CL_FEnv) (feR:CL_FEnv) (g:CL_ClassGen) recOf
    ((cvG:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    (c :: cs) =
    CL_StateT_bind (CL_Cached_classRulesOkC mode feT feR g recOf cvG c (CL_List_getD g.ctors c [])) (\rhss.
    CL_StateT_bind (CL_Cached_classRecsRulesOkC mode feT feR g recOf cvs cs) (\(xs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_StateT_pure ((cvG, (CL_List_getD g.cls c CL_instInhabitedTargetMajor, rhss)) :: xs))) /\
  CL_Cached_classRecsRulesOkC mode (feT:CL_FEnv) (feR:CL_FEnv) (g:CL_ClassGen) recOf _ _ = CL_StateT_pure []
End

(* Lean: ConLeche.Cached.classStreamRecsC  ConLeche/Cached/IndRec.lean:422-428 *)
Definition CL_Cached_classStreamRecsC_def:
  CL_Cached_classStreamRecsC mode (fe:CL_FEnv) [] = CL_StateT_pure [] /\
  CL_Cached_classStreamRecsC mode (fe:CL_FEnv) (rc :: rcs) =
    CL_StateT_bind (CL_Cached_checkConstantValC mode fe rc.cvR F F F) (\xr.
    CL_StateT_bind (CL_Cached_classStreamRecsC mode fe rcs) (\(cvs:CL_ConstantVal list).
    CL_StateT_pure (rc.cvR :: cvs)))
End

(* Lean: ConLeche.Cached.eraseFVarTysC  ConLeche/Cached/IndRec.lean:161-163 *)
Definition CL_Cached_eraseFVarTysC_def:
  CL_Cached_eraseFVarTysC e =
    CL_Expr_replaceFVarsC (\i. SOME (CL_Expr_fvar i (CL_Expr_sort CL_Level_zero))) e
End

(* Lean: ConLeche.Cached.targetParamsDefEqC  ConLeche/Cached/IndRec.lean:165-182 *)
Definition CL_Cached_targetParamsDefEqC_def:
  CL_Cached_targetParamsDefEqC mode (fe:CL_FEnv) d names lvls holes pfvs [] [] = CL_StateT_pure T /\
  CL_Cached_targetParamsDefEqC mode (fe:CL_FEnv) d names lvls holes pfvs (a :: ass) (b :: bs) =
    (if ((CL_Expr_bvarB a = 0 /\ CL_Expr_bvarB b = 0) /\ CL_Expr_fvarB a <= LENGTH pfvs) /\
        CL_Expr_fvarB b <= LENGTH pfvs then
       let a' = CL_Expr_targetAbsC names lvls holes (CL_Cached_targetCanonParamsC pfvs a) in
       let b' = CL_Expr_targetAbsC names lvls holes (CL_Cached_targetCanonParamsC pfvs b) in
       if a' = b' then
         CL_Cached_targetParamsDefEqC mode fe d names lvls holes pfvs ass bs
       else
         CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F d a') (\xx.
         CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F d b') (\xx1.
         CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel d a' b') (\r.
         if r then CL_Cached_targetParamsDefEqC mode fe d names lvls holes pfvs ass bs else CL_StateT_pure F)))
     else
       CL_StateT_pure F) /\
  CL_Cached_targetParamsDefEqC mode (fe:CL_FEnv) d names lvls holes pfvs _ _ = CL_StateT_pure F
End

(* Lean: ConLeche.Cached.targetClassMatchC  ConLeche/Cached/IndRec.lean:184-190 *)
Definition CL_Cached_targetClassMatchC_def:
  CL_Cached_targetClassMatchC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys pfvs us ds lvls eds =
    if CL_Level_isEquivList us lvls = SOME T then
      CL_Cached_targetParamsDefEqC mode fe (LENGTH pfvs + LENGTH formerTys) (CL_BlockShape_memberNames p)
        (MAP CL_Level_param (CL_BlockShape_lps p))
        (CL_targetHoles formerTys (LENGTH pfvs))
        pfvs
        ds
        eds
    else
      CL_StateT_pure F
End

(* Lean: ConLeche.Cached.targetK53C  ConLeche/Cached/IndRec.lean:204-223 *)
Definition CL_Cached_targetK53C_def:
  CL_Cached_targetK53C mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (Mc:CL_TargetMajor) tele majDom f =
    case CL_Expr_stripPis (LENGTH tele) f of
      NONE => CL_StateT_pure F
    | SOME (teleW, leafW) =>
          (if MAP CL_Cached_eraseFVarTysC teleW <> MAP CL_Cached_eraseFVarTysC tele then
             CL_StateT_pure F
           else
             case (CL_Expr_getAppFn leafW, CL_Expr_getAppFn majDom) of
               (CL_Expr_const I' us', CL_Expr_const II _) =>
                   (if ((I' = II /\
                         LENGTH (CL_Expr_getAppArgsC leafW) = LENGTH (CL_Expr_getAppArgsC majDom)) /\
                        MAP CL_Cached_eraseFVarTysC (DROP Mc.nPc (CL_Expr_getAppArgsC leafW)) =
                          MAP CL_Cached_eraseFVarTysC (DROP Mc.nPc (CL_Expr_getAppArgsC majDom))) /\
                       CL_Expr_nestOccC (CL_BlockShape_memberNames p) 0 0
                         (CL_Expr_mkAppN (CL_Expr_const I' us') (TAKE Mc.nPc (CL_Expr_getAppArgsC leafW))) then
                      CL_Cached_targetClassMatchC mode fe p formerTys Mc.pfvs Mc.lvls Mc.ds us'
                        (TAKE Mc.nPc (CL_Expr_getAppArgsC leafW))
                    else
                      CL_StateT_pure F)
             | (_, _) => CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.classNodesAgreeC  ConLeche/Cached/IndRec.lean:242-253 *)
Definition CL_Cached_classNodesAgreeC_def:
  CL_Cached_classNodesAgreeC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (Mc:CL_TargetMajor) tele leaf fvs
    i
    ctor
    [] =
    CL_StateT_pure () /\
  CL_Cached_classNodesAgreeC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (Mc:CL_TargetMajor) tele leaf fvs
    i
    ctor
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    (case oEL i (CL_Option_getD (CL_Expr_targetPiDomsWithC fvs e.ty) []) of
       SOME f =>
           CL_StateT_bind (CL_Cached_targetK53C mode fe p formerTys Mc tele leaf f) (\r.
           let xdo_jp = (\xr. CL_Cached_classNodesAgreeC mode fe p formerTys Mc tele leaf fvs i ctor es) in
           if r then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw
                  (CL_CheckError_invalid
                     (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                        CL_Name_render ctor ++
                        I
                          (CL_Str
                             " does not land at its inductive hypothesis's class at every node of the positivity check (official: invalid recursor)")))) (\xr.
             xdo_jp xr))
     | _ =>
           CL_StateT_throw
             (CL_CheckError_invalid
                (I (CL_Str "generated recursor: a recorded normal form of ") ++ CL_Name_render ctor ++
                   I (CL_Str " is too short"))))
End

(* Lean: ConLeche.Cached.classFieldsAgreeC  ConLeche/Cached/IndRec.lean:255-268 *)
Definition CL_Cached_classFieldsAgreeC_def:
  CL_Cached_classFieldsAgreeC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (Ms:CL_TargetMajor list) fvs
    ctor
    (E:CL_NestCtorNf list)
    _
    [] =
    CL_StateT_pure () /\
  CL_Cached_classFieldsAgreeC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (Ms:CL_TargetMajor list) fvs
    ctor
    (E:CL_NestCtorNf list)
    i
    (CL_ClassField_ordinary :: ks) =
    CL_Cached_classFieldsAgreeC mode fe p formerTys Ms fvs ctor E (i + 1) ks /\
  CL_Cached_classFieldsAgreeC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (Ms:CL_TargetMajor list) fvs
    ctor
    (E:CL_NestCtorNf list)
    i
    (CL_ClassField_recursive t tele :: ks) =
    CL_StateT_bind (CL_unwrapOr (CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs i CL_instInhabitedExpr)))
         (CL_CheckError_internal (CL_Str "generated recursor: field telescope"))) (\xx.
    let (teleB, leaf) = xx in
    let xdo_jp = (\xr.
             CL_StateT_bind (CL_Cached_classNodesAgreeC mode fe p formerTys
                  (CL_List_getD Ms t CL_instInhabitedTargetMajor)
                  teleB
                  leaf
                  fvs
                  i
                  ctor
                  E) (\xr1.
             CL_Cached_classFieldsAgreeC mode fe p formerTys Ms fvs ctor E (i + 1) ks)) in
    if CL_classLeafAt (CL_List_getD Ms t CL_instInhabitedTargetMajor) leaf then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " does not end in its inductive hypothesis's class (official: invalid recursor)")))) (\xr.
      xdo_jp xr))
End

(* Lean: ConLeche.Cached.classFieldsOfC  ConLeche/Cached/IndRec.lean:227-240 *)
Definition CL_Cached_classFieldsOfC_def:
  (CL_Cached_classFieldsOfC : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_ClassField list # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    ctor
    ihs
    _
    [] =
    CL_StateT_pure [] /\
  (CL_Cached_classFieldsOfC : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_ClassField list # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    ctor
    ihs
    i
    (f :: fs) =
    (let w = CL_Expr_fvarTypeD f in
     let xdo_jp = (\k'.
              CL_StateT_bind (CL_Cached_classFieldsOfC p ctor ihs (i + 1) fs) (\ks'.
              CL_StateT_pure (k' :: ks'))) in
     case (CL_Expr_nestOccC (CL_BlockShape_memberNames p) 0 0 w, FILTER (\x. FST x = i) ihs) of
       (F, []) => CL_StateT_bind (CL_StateT_pure CL_ClassField_ordinary) (\k'. xdo_jp k')
     | (T, [(_, t)]) =>
           CL_StateT_bind (CL_StateT_pure (CL_ClassField_recursive t (LENGTH (FST (CL_Expr_piBinders w))))) (\k'.
           xdo_jp k')
     | (_, _) =>
           CL_StateT_bind (CL_StateT_throw
                (CL_CheckError_invalid
                   (I (CL_Str "generated recursor: the inductive hypotheses of ") ++ CL_Name_render ctor ++
                      I
                        (CL_Str "'s minor premise are not its recursive fields (official: invalid recursor)")))) (\k'.
           xdo_jp k'))
End

(* Lean: ConLeche.Cached.targetCtorAtC  ConLeche/Cached/IndRec.lean:61-66 *)
Definition CL_Cached_targetCtorAtC_def:
  CL_Cached_targetCtorAtC (M:CL_TargetMajor) (c:CL_ConstantVal) =
    case M.member of SOME _ => c.type | NONE => CL_Expr_instLevelParams c.levelParams M.lvls c.type
End

(* Lean: ConLeche.Cached.classCtorOfC  ConLeche/Cached/IndRec.lean:270-285 *)
Definition CL_Cached_classCtorOfC_def:
  CL_Cached_classCtorOfC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    c
    (ctor:CL_ConstantVal # num) =
    let E = FILTER (\(x:CL_NestCtorNf). x.ctor = (FST ctor).name)
            (CL_List_getD Ms c CL_instInhabitedTargetMajor).nfs in
    CL_StateT_bind (CL_unwrapOr (CL_List_headQ E)
         (CL_CheckError_internal
            (I (CL_Str "generated recursor: the constructor ") ++ CL_Name_render (FST ctor).name ++
               I (CL_Str " of a class has no entry in the positivity check's table")))) (\(e0:CL_NestCtorNf).
    CL_StateT_bind (CL_classMinorSlot rd c (FST ctor).name) (\xx.
    let (_, ihs) = xx in
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvarsC (SND ctor) e0.ty (p.nP + CL_BlockShape_k p))
         (CL_CheckError_internal (CL_Str "generated recursor: datum telescope"))) (\xx1.
    let (fvs, _) = xx1 in
    CL_StateT_bind (CL_Cached_classFieldsOfC p (FST ctor).name ihs 0 fvs) (\kinds.
    CL_StateT_bind (CL_Cached_classFieldsAgreeC mode fe p formerTys Ms fvs (FST ctor).name E 0 kinds) (\xr.
    let M = CL_List_getD Ms c CL_instInhabitedTargetMajor in
    CL_StateT_bind (CL_unwrapOr (CL_Expr_instPisWithC M.ds (CL_Cached_targetCtorAtC M (FST ctor)))
         (CL_CheckError_internal (CL_Str "generated recursor: constructor parameter telescope"))) (\tyD.
    CL_StateT_pure
      (<| cv := FST ctor ; nF := SND ctor ; kinds := kinds ; tyD := tyD ; tyN := e0.ty |> : CL_ClassCtor)))))))
End

(* Lean: ConLeche.Cached.classCtorsOfC  ConLeche/Cached/IndRec.lean:287-295 *)
Definition CL_Cached_classCtorsOfC_def:
  CL_Cached_classCtorsOfC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    c
    [] =
    CL_StateT_pure [] /\
  CL_Cached_classCtorsOfC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    c
    ((ctor:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_StateT_bind (CL_Cached_classCtorOfC mode fe p formerTys rd Ms c ctor) (\(x:CL_ClassCtor).
    CL_StateT_bind (CL_Cached_classCtorsOfC mode fe p formerTys rd Ms c cs) (\(xs:CL_ClassCtor list).
    CL_StateT_pure (x :: xs)))
End

(* Lean: ConLeche.Cached.classesCtorsC  ConLeche/Cached/IndRec.lean:297-305 *)
Definition CL_Cached_classesCtorsC_def:
  CL_Cached_classesCtorsC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    _
    [] =
    CL_StateT_pure [] /\
  CL_Cached_classesCtorsC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    c
    ((M:CL_TargetMajor) :: (rest:CL_TargetMajor list)) =
    CL_StateT_bind (CL_Cached_classCtorsOfC mode fe p formerTys rd Ms c M.ctors) (\(xs:CL_ClassCtor list).
    CL_StateT_bind (CL_Cached_classesCtorsC mode fe p formerTys rd Ms (c + 1) rest) (\(xss:CL_ClassCtor list list).
    CL_StateT_pure (xs :: xss)))
End

(* Lean: ConLeche.Cached.targetMajorNfsC  ConLeche/Cached/IndRec.lean:192-202 *)
Definition CL_Cached_targetMajorNfsC_def:
  CL_Cached_targetMajorNfsC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys pfvs us ds
    (ctors:(CL_ConstantVal # num) list)
    [] =
    CL_StateT_pure [] /\
  CL_Cached_targetMajorNfsC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys pfvs us ds
    (ctors:(CL_ConstantVal # num) list)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    CL_StateT_bind (CL_Cached_targetMajorNfsC mode fe p formerTys pfvs us ds ctors es) (\(rest:CL_NestCtorNf list).
    if EXISTS (\(x:CL_ConstantVal # num). (FST x).name = e.ctor) ctors then
      CL_StateT_bind (CL_Cached_targetClassMatchC mode fe p formerTys pfvs us ds e.lvls e.ds) (\r.
      if r then CL_StateT_pure (e :: rest) else CL_StateT_pure rest)
    else
      CL_StateT_pure rest)
End

(* Lean: ConLeche.Cached.classesNfsC  ConLeche/Cached/IndRec.lean:307-314 *)
Definition CL_Cached_classesNfsC_def:
  CL_Cached_classesNfsC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (tbl:CL_NestCtorNf list) [] =
    CL_StateT_pure [] /\
  CL_Cached_classesNfsC mode (fe:CL_FEnv) (p:CL_BlockShape) formerTys (tbl:CL_NestCtorNf list)
    ((M:CL_TargetMajor) :: (Ms:CL_TargetMajor list)) =
    CL_StateT_bind (CL_Cached_targetMajorNfsC mode fe p formerTys M.pfvs M.lvls M.ds M.ctors tbl) (\(es:CL_NestCtorNf list).
    CL_StateT_bind (CL_Cached_classesNfsC mode fe p formerTys tbl Ms) (\(rest:CL_TargetMajor list).
    CL_StateT_pure
      ((<| ind := M.ind ; lvls := M.lvls ; ds := M.ds ; nPc := M.nPc ; nIdx := M.nIdx ; ctors := M.ctors ; member := M.member ; nfs := es ; pfvs := M.pfvs |> : CL_TargetMajor) ::
         rest)))
End

(* Lean: ConLeche.ClassGen.minorTyC  ConLeche/Cached/IndRec.lean:87-106 *)
Definition CL_ClassGen_minorTyC_def:
  CL_ClassGen_minorTyC (g:CL_ClassGen) c (x:CL_ClassCtor) d =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    case CL_openPisAtFvarsC x.nF x.tyD d of
      NONE => NONE
    | SOME xx =>
          (let (fvs, res) = xx in
           case CL_Expr_targetPiDomsWithC fvs x.tyN of
             NONE => NONE
           | SOME ws =>
                 (let recs = CL_List_filterMap
                          (\i.
                             case CL_List_getD x.kinds i CL_ClassField_ordinary of
                               CL_ClassField_recursive t tele => SOME (i, (t, tele))
                             | CL_ClassField_ordinary => NONE)
                          (COUNT_LIST x.nF) in
                  case CL_List_mapM_opt (\l. let (i, (t, tele)) = CL_List_getD recs l (0, (0, 0)) in let e = d + x.nF + l in case CL_ClassGen_ihPartsC g t tele (CL_List_getD ws i CL_instInhabitedExpr) e of NONE => NONE | SOME xx1 => (let (xs, idx) = xx1 in SOME (CL_Expr_closeTelescopeC (MAP (CL_ClassGen_binder g) xs) e (CL_Expr_mkAppN (CL_ClassGen_motVar g t) (idx ++ [CL_Expr_mkAppN (CL_List_getD fvs i CL_instInhabitedExpr) xs]))))) (COUNT_LIST (LENGTH recs)) of
                    NONE => NONE
                  | SOME ihs =>
                        (let concl = CL_Expr_mkAppN (CL_ClassGen_motVar g c)
                                 (DROP ci.nPc (CL_Expr_getAppArgsC res) ++
                                    [CL_Expr_mkAppN (CL_Expr_const x.cv.name ci.lvls) (ci.ds ++ fvs)]) in
                         SOME (CL_Expr_closeTelescopeC (MAP (CL_ClassGen_binder g) fvs ++ ihs) d concl))))
End

(* Lean: ConLeche.ClassGen.motiveTyC  ConLeche/Cached/IndRec.lean:76-79 *)
Definition CL_ClassGen_motiveTyC_def:
  CL_ClassGen_motiveTyC (g:CL_ClassGen) c d =
    case CL_ClassGen_majorC g c d of
      NONE => NONE
    | SOME xx =>
          (let (ifs, maj) = xx in
           SOME
             (CL_Expr_closeTelescopeC (MAP CL_classBinder ifs) d (CL_Expr_forallE maj (CL_Expr_sort g.elim))))
End

(* Lean: ConLeche.ClassGen.prefixBindersC  ConLeche/Cached/IndRec.lean:108-120 *)
Definition CL_ClassGen_prefixBindersC_def:
  CL_ClassGen_prefixBindersC (g:CL_ClassGen) =
    case CL_List_mapM_opt (\s. let d = g.nP + s in case CL_List_getD g.slots s CL_instInhabitedClassSlot of CL_ClassSlot_motive _ => (let c = LENGTH (FILTER (\s'. case CL_List_getD g.slots s' CL_instInhabitedClassSlot of CL_ClassSlot_motive _ => T | _ => F) (COUNT_LIST s)) in CL_ClassGen_motiveTyC g c d) | CL_ClassSlot_minor c CC _ => (case FIND (\(x:CL_ClassCtor). x.cv.name = CC) (CL_List_getD g.ctors c []) of NONE => NONE | SOME x => CL_ClassGen_minorTyC g c x d)) (COUNT_LIST (LENGTH g.slots)) of
      NONE => NONE
    | SOME slotBs => SOME (MAP (CL_ClassGen_binder g) g.params ++ slotBs)
End

(* Lean: ConLeche.Cached.genRecCheckC  ConLeche/Cached/IndRec.lean:432-467 *)
Definition CL_Cached_genRecCheckC_def:
  CL_Cached_genRecCheckC mode (fe:CL_FEnv) (p:CL_BlockShape) nestedBit params (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    block =
    CL_StateT_bind (CL_targetRecPins p block) (\xr.
    CL_StateT_bind (CL_Cached_classStreamRecsC mode fe p.recs) (\(cvRis:CL_ConstantVal list).
    let xdo_jp = (\xr1.
             let xdo_jp = (\xr2.
                      let formerTys = MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p) in
                      CL_StateT_bind (CL_Cached_classesNfsC mode fe p formerTys tbl Ms) (\(Ms1:CL_TargetMajor list).
                      CL_StateT_bind (CL_Cached_classesCtorsC mode fe p formerTys rd Ms1 0 Ms1) (\(ctors:CL_ClassCtor list list).
                      let xdo_jp = (\xr3.
                               CL_StateT_bind (CL_List_mapM_st
                                    (CL_Cached_classFormerTyC mode fe (CL_BlockShape_formers p))
                                    Ms1) (\formerTysC.
                               let elim = CL_structElimLevel p.elim p.large in
                               let g0 = (<| nP := p.nP ; params := params ; cls := Ms1 ; formerTys := formerTysC ; slots := rd.slots ; ctors := ctors ; elim := elim ; pre := [] |> : CL_ClassGen) in
                               CL_StateT_bind (CL_unwrapOr (CL_ClassGen_prefixBindersC g0)
                                    (CL_CheckError_internal (CL_Str "generated recursor: recursor prefix"))) (\pre.
                               let g = (<| nP := g0.nP ; params := g0.params ; cls := g0.cls ; formerTys := g0.formerTys ; slots := g0.slots ; ctors := g0.ctors ; elim := g0.elim ; pre := pre |> : CL_ClassGen) in
                               CL_StateT_bind (CL_Cached_classRecTysOkC mode fe g (CL_BlockShape_k p) p.recs cvRis
                                    rd.recCls) (\(cvGs:CL_ConstantVal list).
                               let feR = CL_Cached_classFeROvl p Ms1 cvGs rd.recCls fe in
                               CL_StateT_bind CL_Cached_flushC (\xr4.
                               CL_StateT_bind (CL_Cached_classRecsRulesOkC mode fe feR g (CL_classRecOf rd.recCls cvGs)
                                    cvGs
                                    rd.recCls) (\(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
                               CL_StateT_bind CL_Cached_flushC (\xr5. CL_StateT_pure out))))))) in
                      if LENGTH (FILTER CL_ClassSlot_isMinor rd.slots) = SUM (MAP (\x. LENGTH x) ctors) then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (CL_Str
                                   "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))) (\xr3.
                        xdo_jp xr3)))) in
             if p.large /\
                ~CL_blockLargeElimAllowed p (nestedBit \/ EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) Ms) then
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))) (\xr2.
               xdo_jp xr2)
             else
               xdo_jp ()) in
    if 0 < CL_BlockShape_k p then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "generated recursor: the block declares no family"))) (\xr1.
      xdo_jp xr1)))
End
