Theory CLT3_Cached_IndTail
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_IndPass CLT3_Cached_StateC CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.auxRuleFireC  ConLeche/Cached/IndTail.lean:34-37 *)
Definition CL_Cached_auxRuleFireC_def:
  CL_Cached_auxRuleFireC (M:CL_TargetMajor) rP =
    CL_RecRuleFire_nested M.lvls (MAP (CL_Expr_abstractPrefixC rP 0) M.ds)
End

(* Lean: ConLeche.Cached.generatedRulesC  ConLeche/Cached/IndTail.lean:39-46 *)
Definition CL_Cached_generatedRulesC_def:
  CL_Cached_generatedRulesC rP (M:CL_TargetMajor) rhss =
    let rules = CL_sumRules M.ctors rhss in
    case M.member of
      NONE =>
          (let fire = CL_Cached_auxRuleFireC M rP in
           MAP
             (\(rl:CL_RecRule).
                (<| ctor := rl.ctor ; nfields := rl.nfields ; fire := fire ; rhs := rl.rhs |> : CL_RecRule))
             rules)
    | SOME _ => rules
End

(* Lean: ConLeche.Cached.blockRecInfosTC  ConLeche/Cached/IndTail.lean:48-56 *)
Definition CL_Cached_blockRecInfosTC_def:
  CL_Cached_blockRecInfosTC (p:CL_BlockShape) _ [] = [] /\
  CL_Cached_blockRecInfosTC (p:CL_BlockShape) m
    (((cv:CL_ConstantVal), ((M:CL_TargetMajor), rhss)) ::
       (rest:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    CL_ConstantInfo_recInfo cv (CL_BlockShape_majorIdxAt p m) (CL_BlockShape_rulePrefixAt p m)
      (CL_recKExpected p M)
      (CL_Cached_generatedRulesC (CL_BlockShape_rulePrefixAt p m) M rhss) ::
      CL_Cached_blockRecInfosTC p (m + 1) rest
End

(* Lean: ConLeche.Cached.checkStructProjTableC  ConLeche/Cached/IndTail.lean:193-203 *)
Definition CL_Cached_checkStructProjTableC_def:
  (CL_Cached_checkStructProjTableC : CL_ProjTable -> CL_FEnv -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (t:CL_ProjTable)
    (fe:CL_FEnv) =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      if IS_NONE (CL_FEnv_findTableQ fe t.structName) then
                        CL_StateT_pure ()
                      else
                        CL_StateT_throw (CL_CheckError_invalid (CL_Str "projection table taken"))) in
             if IS_SOME (CL_FEnv_findQ fe t.structName) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_internal
                       (CL_Str "direct structure: projection table before its structure"))) (\xr1.
               xdo_jp xr1)) in
    if LENGTH t.bodies = t.numFields /\
       EVERY
         (\b.
            ((~CL_Expr_hasFvar b /\ CL_Expr_allLevelParamsDefinedC t.levelParams b) /\
             CL_Cached_constsResolveFC fe b) /\
            CL_Expr_looseBVarsBounded (t.numParams + 1) b)
         t.bodies then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_CheckError_internal (CL_Str "direct structure: projection body scoping"))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.checkBlockTablesC  ConLeche/Cached/IndTail.lean:205-210 *)
Definition CL_Cached_checkBlockTablesC_def:
  (CL_Cached_checkBlockTablesC : CL_FEnv -> CL_ProjTable list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    [] =
    CL_StateT_pure () /\
  (CL_Cached_checkBlockTablesC : CL_FEnv -> CL_ProjTable list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    ((t:CL_ProjTable) :: (rest:CL_ProjTable list)) =
    CL_StateT_bind (CL_Cached_checkStructProjTableC t fe) (\xr. CL_Cached_checkBlockTablesC fe rest)
End

(* Lean: ConLeche.Cached.generatedFireC  ConLeche/Cached/IndTail.lean:58-62 *)
Definition CL_Cached_generatedFireC_def:
  CL_Cached_generatedFireC (M:CL_TargetMajor) rP =
    case M.member of NONE => CL_Cached_auxRuleFireC M rP | SOME _ => CL_RecRuleFire_plain
End

(* Lean: ConLeche.Cached.streamNestedOkC  ConLeche/Cached/IndTail.lean:66-80 *)
Definition CL_Cached_streamNestedOkC_def:
  (CL_Cached_streamNestedOkC ty mI rP CL_RecRuleFire_plain <=> T) /\
  (CL_Cached_streamNestedOkC ty mI rP (CL_RecRuleFire_levels _) <=> T) /\
  (CL_Cached_streamNestedOkC ty mI rP (CL_RecRuleFire_nested lvls pins) <=>
     (case CL_Expr_stripPis mI ty of
        SOME (_, CL_Expr_forallE dom _) =>
            (case CL_Expr_getAppFn dom of CL_Expr_const _ us => us = lvls | _ => F) /\
            CL_Expr_getAppArgsC dom =
              MAP (\e. CL_Expr_liftLooseBVarsC (mI - rP) e 0) pins ++
                MAP (\i. CL_Expr_bvar (mI - rP - 1 - i)) (COUNT_LIST (mI - rP))
      | _ => F))
End

(* Lean: ConLeche.Cached.recDomsAtC  ConLeche/Cached/IndTail.lean:82-92 *)
Definition CL_Cached_recDomsAtC_def:
  CL_Cached_recDomsAtC mode (fe:CL_FEnv) rec sfvs gfvs _ 0 = CL_StateT_pure () /\
  CL_Cached_recDomsAtC mode (fe:CL_FEnv) rec sfvs gfvs j (SUC k) =
    CL_StateT_bind (CL_unwrapOr (oEL j sfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index"))) (\a.
    CL_StateT_bind (CL_unwrapOr (oEL j gfvs) (CL_CheckError_internal (CL_Str "stored recursor: domain index"))) (\b.
    CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel j (CL_Expr_fvarTypeD a) (CL_Expr_fvarTypeD b)) (\r.
    let xdo_jp = (\xr. CL_Cached_recDomsAtC mode fe rec sfvs gfvs (j + 1) k) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
                 I (CL_Str " is not the generated one: the domain of binder ") ++
                 CL_Nat_repr j ++
                 I (CL_Str " differs")))) (\xr.
      xdo_jp xr))))
End

(* Lean: ConLeche.Cached.recTyOpenedC  ConLeche/Cached/IndTail.lean:94-106 *)
Definition CL_Cached_recTyOpenedC_def:
  CL_Cached_recTyOpenedC mode (fe:CL_FEnv) rec n (SOME (sfvs, srest)) (SOME (gfvs, grest)) =
    CL_StateT_bind (CL_Cached_recDomsAtC mode fe rec sfvs gfvs 0 n) (\xr.
    CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel n srest grest) (\r.
    if r then
      CL_StateT_pure ()
    else
      CL_StateT_throw
        (CL_CheckError_invalid
           (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
              I (CL_Str " is not the generated one: its body after the major differs"))))) /\
  CL_Cached_recTyOpenedC mode (fe:CL_FEnv) rec n NONE _ =
    CL_StateT_throw
      (CL_CheckError_invalid
         (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " is not the generated one: it has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders"))) /\
  CL_Cached_recTyOpenedC mode (fe:CL_FEnv) rec n (SOME _) NONE =
    CL_StateT_throw
      (CL_CheckError_internal
         (I (CL_Str "the generated type of the recursor ") ++ CL_Name_render rec ++
            I (CL_Str " has fewer than ") ++
            CL_Nat_repr n ++
            I (CL_Str " binders")))
End

(* Lean: ConLeche.Cached.recTyCheckC  ConLeche/Cached/IndTail.lean:108-120 *)
Definition CL_Cached_recTyCheckC_def:
  CL_Cached_recTyCheckC mode (fe:CL_FEnv) rec lps n s g =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 s) (\st.
                               CL_StateT_bind (CL_Cached_ensureSortI mode fe F CL_checkFuel 0 st) (\xx.
                               CL_Cached_recTyOpenedC mode fe rec n (CL_openPisAtFvarsC n s 0)
                                 (CL_openPisAtFvarsC n g 0)))) in
                      if CL_Cached_constsResolveFC fe s then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_Cached_unresolvedConstsErrorLC T
                                (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec)
                                s)) (\xr2.
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefinedC lps s then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "undeclared universe parameter in the type of the recursor ") ++
                          CL_Name_render rec))) (\xr1.
               xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the type of the recursor ") ++ CL_Name_render rec ++ I (CL_Str " is not closed")))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.ruleAgreeC  ConLeche/Cached/IndTail.lean:122-140 *)
Definition CL_Cached_ruleAgreeC_def:
  CL_Cached_ruleAgreeC mode (fe:CL_FEnv) rec ctor lps s g =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 s) (\ts.
                               CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 g) (\tg.
                               CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 ts tg) (\r.
                               let xdo_jp = (\xr3.
                                        CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 s g) (\r1.
                                        if r1 then
                                          CL_StateT_pure ()
                                        else
                                          CL_StateT_throw
                                            (CL_CheckError_invalid
                                               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                                  I (CL_Str "'s rule for ") ++
                                                  CL_Name_render ctor ++
                                                  I
                                                    (CL_Str
                                                       " has a right-hand side that is not definitionally equal to the generated one"))))) in
                               if r then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                            I (CL_Str "'s rule for ") ++
                                            CL_Name_render ctor ++
                                            I
                                              (CL_Str
                                                 " has a right-hand side whose type is not the generated one's")))) (\xr3.
                                 xdo_jp xr3))))) in
                      if CL_Cached_constsResolveFC fe s then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_Cached_unresolvedConstsErrorLC T
                                (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
                                   I (CL_Str "'s rule for ") ++
                                   CL_Name_render ctor)
                                s)) (\xr2.
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefinedC lps s then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                          CL_Name_render ctor ++
                          I (CL_Str " has an undeclared universe parameter")))) (\xr1.
               xdo_jp xr1)) in
    if (CL_Expr_looseBVarsBounded 0 s /\ ~CL_Expr_hasFvar s) /\ ~CL_Expr_hasFvar g then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " has a right-hand side that is not closed")))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.streamRulesCheckC  ConLeche/Cached/IndTail.lean:154-164 *)
Definition CL_Cached_streamRulesCheckC_def:
  CL_Cached_streamRulesCheckC mode (fe:CL_FEnv) rec lps rP ((r:CL_RecRule) :: (rs:CL_RecRule list))
    (g :: gs) =
    CL_StateT_bind (CL_ruleBinds rec rP r) (\xr.
    let xdo_jp = (\xr1. CL_Cached_streamRulesCheckC mode fe rec lps rP rs gs) in
    if r.rhs = g then
      xdo_jp ()
    else
      CL_StateT_bind (CL_Cached_ruleAgreeC mode fe rec r.ctor lps r.rhs g) (\xr1. xdo_jp xr1)) /\
  CL_Cached_streamRulesCheckC mode (fe:CL_FEnv) rec lps rP [] [] = CL_StateT_pure () /\
  CL_Cached_streamRulesCheckC mode (fe:CL_FEnv) rec lps rP _ _ =
    CL_StateT_throw
      (CL_CheckError_internal
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++
            I (CL_Str ": the generated rules are not one per stored rule")))
End

(* Lean: ConLeche.Cached.streamRecCompareC  ConLeche/Cached/IndTail.lean:166-171 *)
Definition CL_Cached_streamRecCompareC_def:
  CL_Cached_streamRecCompareC mode (fe:CL_FEnv) rc (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    let xdo_jp = (\xr.
             CL_Cached_streamRulesCheckC mode fe (FST g).name (FST g).levelParams rc.rP rc.rules
               (SND (SND g))) in
    if rc.cvR.type = (FST g).type then
      xdo_jp ()
    else
      CL_StateT_bind (CL_Cached_recTyCheckC mode fe (FST g).name (FST g).levelParams (rc.mI + 1) rc.cvR.type (FST g).type) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.streamRulesShapeC  ConLeche/Cached/IndTail.lean:142-152 *)
Definition CL_Cached_streamRulesShapeC_def:
  (CL_Cached_streamRulesShapeC : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    rec
    []
    [] =
    CL_StateT_pure () /\
  (CL_Cached_streamRulesShapeC : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    rec
    ((r:CL_RecRule) :: (rs:CL_RecRule list))
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    (let xdo_jp = (\xr. CL_Cached_streamRulesShapeC rec rs cs) in
     if r.ctor = (FST c).name /\ r.nfields = SND c then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_invalid
               (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str "'s rule for ") ++
                  CL_Name_render r.ctor ++
                  I (CL_Str " is not the generated one's (constructor ") ++
                  CL_Name_render (FST c).name ++
                  I (CL_Str ", ") ++
                  CL_Nat_repr (SND c) ++
                  I (CL_Str " fields)")))) (\xr.
       xdo_jp xr)) /\
  (CL_Cached_streamRulesShapeC : CL_Name -> CL_RecRule list -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    rec
    (rs:CL_RecRule list)
    (cs:(CL_ConstantVal # num) list) =
    CL_StateT_throw
      (CL_CheckError_invalid
         (I (CL_Str "the recursor ") ++ CL_Name_render rec ++ I (CL_Str " carries ") ++
            CL_Nat_repr (LENGTH rs) ++
            I (CL_Str " more or fewer rules than the generated one (") ++
            CL_Nat_repr (LENGTH cs) ++
            I (CL_Str " unmatched)")))
End

(* Lean: ConLeche.Cached.streamRecCheckC  ConLeche/Cached/IndTail.lean:173-180 *)
Definition CL_Cached_streamRecCheckC_def:
  CL_Cached_streamRecCheckC mode (fe:CL_FEnv) rc (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    CL_StateT_bind (CL_Cached_streamRulesShapeC rc.cvR.name rc.rules (FST (SND g)).ctors) (\xr.
    let xdo_jp = (\xr1. CL_Cached_streamRecCompareC mode fe rc g) in
    if CL_Cached_streamNestedOkC rc.cvR.type rc.mI rc.rP (CL_Cached_generatedFireC (FST (SND g)) rc.rP) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "the recursor ") ++ CL_Name_render rc.cvR.name ++
                 I
                   (CL_Str "'s stored type does not apply its major's container at the generated firing data")))) (\xr1.
      xdo_jp xr1))
End

(* Lean: ConLeche.Cached.streamRecsCheckC  ConLeche/Cached/IndTail.lean:182-189 *)
Definition CL_Cached_streamRecsCheckC_def:
  CL_Cached_streamRecsCheckC mode (fe:CL_FEnv) (rc :: rcs)
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    CL_StateT_bind (CL_Cached_streamRecCheckC mode fe rc g) (\xr. CL_Cached_streamRecsCheckC mode fe rcs gs) /\
  CL_Cached_streamRecsCheckC mode (fe:CL_FEnv) [] [] = CL_StateT_pure () /\
  CL_Cached_streamRecsCheckC mode (fe:CL_FEnv) _ _ =
    CL_StateT_throw
      (CL_CheckError_internal (CL_Str "stored recursors: the generated family is not the records'"))
End
