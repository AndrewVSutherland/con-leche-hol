Theory FragT_Decl
Ancestors list arithmetic option pair rich_list indexedLists Frag_Prelude FragT_Rules

(* Lean: Fragment.Expr.mkPis  whitepaper/Fragment/Decl.lean:70-73 *)
Definition Expr_mkPis_def:
  Expr_mkPis [] b = b /\
  Expr_mkPis (A :: Gamma) b = Expr_mkPis Gamma (Expr_pi A b)
End

(* Lean: Fragment.Expr.mkLams  whitepaper/Fragment/Decl.lean:75-78 *)
Definition Expr_mkLams_def:
  Expr_mkLams [] b = b /\
  Expr_mkLams (A :: Gamma) b = Expr_mkLams Gamma (Expr_lam A b)
End

(* Lean: Fragment.Expr.varsAt  whitepaper/Fragment/Decl.lean:99-101 *)
Definition Expr_varsAt_def:
  Expr_varsAt (oo : num) (n : num) = MAP (\k. Expr_bvar (oo + n - 1 - k)) (COUNT_LIST n)
End

(* Lean: Fragment.Expr.liftCtx  whitepaper/Fragment/Decl.lean:103-108 *)
Definition Expr_liftCtx_def:
  Expr_liftCtx (f : num -> Expr -> Expr) [] = [] /\
  Expr_liftCtx f (A :: Gamma) = f (LENGTH Gamma) A :: Expr_liftCtx f Gamma
End

(* Lean: Fragment.Expr.atCtx  whitepaper/Fragment/Decl.lean:118-127 *)
Definition Expr_atCtx_def:
  Expr_atCtx (nF : num) (k : num) (l : num) (oo : num) (d : num) (e : Expr) =
    Expr_liftN oo (Expr_liftN (nF - k + l) e d) (nF + l + d)
End

(* Lean: Fragment.IndSpec.nP  whitepaper/Fragment/Decl.lean:137-138 *)
Definition IndSpec_nP_def:
  IndSpec_nP (SS : IndSpec) = LENGTH SS.toIndBase.params
End

(* Lean: Fragment.IndSpec.nI  whitepaper/Fragment/Decl.lean:139-140 *)
Definition IndSpec_nI_def:
  IndSpec_nI (SS : IndSpec) = LENGTH SS.toIndBase.indices
End

(* Lean: Fragment.IndSpec.n  whitepaper/Fragment/Decl.lean:141-142 *)
Definition IndSpec_n_def:
  IndSpec_n (SS : IndSpec) = LENGTH SS.toIndBase.ctors
End

(* Lean: Fragment.IndSpec.lvls  whitepaper/Fragment/Decl.lean:143-144 *)
Definition IndSpec_lvls_def:
  IndSpec_lvls (SS : IndSpec) = MAP Level_param SS.toIndBase.lparams
End

(* Lean: Fragment.IndSpec.ℓ  whitepaper/Fragment/Decl.lean:145-146 *)
Definition IndSpec_ell_def:
  IndSpec_ell (SS : IndSpec) =
    if SS.toIndBase.large then Level_param SS.toIndBase.elim else Level_zero
End

(* Lean: Fragment.IndSpec.recLparams  whitepaper/Fragment/Decl.lean:150-152 *)
Definition IndSpec_recLparams_def:
  IndSpec_recLparams (SS : IndSpec) =
    if SS.toIndBase.large then SS.toIndBase.elim :: SS.toIndBase.lparams else SS.toIndBase.lparams
End

(* Lean: Fragment.IndSpec.recLvls  whitepaper/Fragment/Decl.lean:153-154 *)
Definition IndSpec_recLvls_def:
  IndSpec_recLvls (SS : IndSpec) = MAP Level_param (IndSpec_recLparams SS)
End

(* Lean: Fragment.IndSpec.famAt  whitepaper/Fragment/Decl.lean:156-159 *)
Definition IndSpec_famAt_def:
  IndSpec_famAt (SS : IndSpec) (oo : num) (es : Expr list) =
    Expr_mkAppN (Expr_const SS.toIndBase.name (IndSpec_lvls SS)) (Expr_varsAt oo (IndSpec_nP SS) ++ es)
End

(* Lean: Fragment.IndSpec.famVars  whitepaper/Fragment/Decl.lean:161-163 *)
Definition IndSpec_famVars_def:
  IndSpec_famVars (SS : IndSpec) (e : num) =
    IndSpec_famAt SS (e + IndSpec_nI SS) (Expr_varsAt 0 (IndSpec_nI SS))
End

(* Lean: Fragment.IndSpec.classArgs  whitepaper/Fragment/Decl.lean:167-172 *)
Definition IndSpec_classArgs_def:
  IndSpec_classArgs (SS : IndSpec) (N : NestInfo) (oo : num) =
    MAP (\x. Expr_liftN oo x 0) (TAKE N.p N.args) ++
      [IndSpec_famAt SS oo (MAP (\x. Expr_liftN oo x 0) N.idx)] ++
      MAP (\x. Expr_liftN oo x 0) (DROP N.p N.args)
End

(* Lean: Fragment.IndSpec.classTy  whitepaper/Fragment/Decl.lean:174-177 *)
Definition IndSpec_classTy_def:
  IndSpec_classTy (SS : IndSpec) (N : NestInfo) (oo : num) =
    Expr_mkAppN (Expr_const N.K.name N.lsK) (IndSpec_classArgs SS N oo)
End

(* Lean: Fragment.IndSpec.fieldDom  whitepaper/Fragment/Decl.lean:179-187 *)
Definition IndSpec_fieldDom_def:
  IndSpec_fieldDom (SS : IndSpec) (k : num) (Field_ordinary A) = A /\
  IndSpec_fieldDom SS k (Field_reflexive tele es) =
    Expr_mkPis tele (IndSpec_famAt SS (k + LENGTH tele) es) /\
  IndSpec_fieldDom SS k Field_container =
    (case SS.nest of
       SOME N => IndSpec_classTy SS N k
     | NONE => Expr_sort Level_zero)
End

(* Lean: Fragment.IndSpec.fieldCtx  whitepaper/Fragment/Decl.lean:189-193 *)
Definition IndSpec_fieldCtx_def:
  IndSpec_fieldCtx (SS : IndSpec) [] = [] /\
  IndSpec_fieldCtx SS (f :: fs) = IndSpec_fieldDom SS (LENGTH fs) f :: IndSpec_fieldCtx SS fs
End

(* Lean: Fragment.IndSpec.fieldCtxAt  whitepaper/Fragment/Decl.lean:199-202 *)
Definition IndSpec_fieldCtxAt_def:
  IndSpec_fieldCtxAt (SS : IndSpec) (c : CtorSpec) (oo : num) =
    Expr_liftCtx (\k A. Expr_liftN oo A k) (IndSpec_fieldCtx SS c.fields)
End

(* Lean: Fragment.IndSpec.indicesAt  whitepaper/Fragment/Decl.lean:204-206 *)
Definition IndSpec_indicesAt_def:
  IndSpec_indicesAt (SS : IndSpec) (oo : num) =
    Expr_liftCtx (\t TT. Expr_liftN oo TT t) SS.toIndBase.indices
End

(* Lean: Fragment.IndSpec.indType  whitepaper/Fragment/Decl.lean:210-212 *)
Definition IndSpec_indType_def:
  IndSpec_indType (SS : IndSpec) =
    Expr_mkPis (SS.toIndBase.indices ++ SS.toIndBase.params) (Expr_sort SS.toIndBase.sort)
End

(* Lean: Fragment.IndSpec.ctorType  whitepaper/Fragment/Decl.lean:214-217 *)
Definition IndSpec_ctorType_def:
  IndSpec_ctorType (SS : IndSpec) (c : CtorSpec) =
    Expr_mkPis (IndSpec_fieldCtx SS c.fields ++ SS.toIndBase.params)
      (IndSpec_famAt SS (LENGTH c.fields) c.idx)
End

(* Lean: Fragment.IndSpec.motiveTy  whitepaper/Fragment/Decl.lean:219-221 *)
Definition IndSpec_motiveTy_def:
  IndSpec_motiveTy (SS : IndSpec) =
    Expr_mkPis (IndSpec_famVars SS 0 :: SS.toIndBase.indices) (Expr_sort (IndSpec_ell SS))
End

(* Lean: Fragment.CtorSpec.recFields  whitepaper/Fragment/Decl.lean:223-230 *)
Definition CtorSpec_recFields_def:
  CtorSpec_recFields (c : CtorSpec) =
    List_filterMap (\k.
      case oEL (LENGTH c.fields - 1 - k) c.fields of
        SOME f => if Field_isRec f then SOME (k, f) else NONE
      | NONE => NONE)
      (COUNT_LIST (LENGTH c.fields))
End

(* Lean: Fragment.IndSpec.ihTy  whitepaper/Fragment/Decl.lean:232-244 *)
Definition IndSpec_ihTy_def:
  IndSpec_ihTy (nF : num) (k : num) (l : num) (oo : num) (Field_ordinary _) = Expr_sort Level_zero /\
  IndSpec_ihTy nF k l oo (Field_reflexive tele es) =
    (let m = LENGTH tele in
     Expr_mkPis (Expr_liftCtx (\t TT. Expr_atCtx nF k l oo t TT) tele)
       (Expr_mkAppN (Expr_bvar (nF + l + oo - 1 + m))
         (MAP (Expr_atCtx nF k l oo m) es ++
           [Expr_mkAppN (Expr_bvar (nF - 1 - k + l + m)) (Expr_varsAt 0 m)]))) /\
  IndSpec_ihTy nF k l oo Field_container =
    Expr_mkAppN (Expr_bvar (nF + l + oo - 2)) [Expr_bvar (nF - 1 - k + l)]
End

(* Lean: Fragment.IndSpec.ihCtxAt  whitepaper/Fragment/Decl.lean:246-250 *)
Definition IndSpec_ihCtxAt_def:
  IndSpec_ihCtxAt (c : CtorSpec) (oo : num) =
    REVERSE (MAPi (\l kf. IndSpec_ihTy (LENGTH c.fields) (FST kf) l oo (SND kf)) (CtorSpec_recFields c))
End

(* Lean: Fragment.IndSpec.ihCtx  whitepaper/Fragment/Decl.lean:252-255 *)
Definition IndSpec_ihCtx_def:
  IndSpec_ihCtx (c : CtorSpec) (j : num) =
    REVERSE (MAPi (\l kf. IndSpec_ihTy (LENGTH c.fields) (FST kf) l (j + 1) (SND kf)) (CtorSpec_recFields c))
End

(* Lean: Fragment.IndSpec.minorTy  whitepaper/Fragment/Decl.lean:257-266 *)
Definition IndSpec_minorTy_def:
  IndSpec_minorTy (SS : IndSpec) (c : CtorSpec) (j : num) =
    (let nF = LENGTH c.fields in
     let nIh = LENGTH (CtorSpec_recFields c) in
     Expr_mkPis (IndSpec_ihCtx c j ++ IndSpec_fieldCtxAt SS c (j + 1))
       (Expr_mkAppN (Expr_bvar (nIh + nF + j))
         (MAP (Expr_atCtx nF nF nIh (j + 1) 0) c.idx ++
           [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
              (Expr_varsAt (nIh + nF + j + 1) (IndSpec_nP SS) ++ Expr_varsAt nIh nF)])))
End

(* Lean: Fragment.IndSpec.minorsCtx  whitepaper/Fragment/Decl.lean:268-271 *)
Definition IndSpec_minorsCtx_def:
  IndSpec_minorsCtx (SS : IndSpec) =
    REVERSE (MAP (\j. IndSpec_minorTy SS
                        (List_getD SS.toIndBase.ctors j <| name := "" ; fields := [] ; idx := [] |>) j)
               (COUNT_LIST (IndSpec_n SS)))
End

(* Lean: Fragment.IndSpec.recType  whitepaper/Fragment/Decl.lean:273-278 *)
Definition IndSpec_recType_def:
  IndSpec_recType (SS : IndSpec) =
    Expr_mkPis
      (IndSpec_famVars SS (IndSpec_n SS + 1) :: IndSpec_indicesAt SS (IndSpec_n SS + 1) ++
         IndSpec_minorsCtx SS ++ [IndSpec_motiveTy SS] ++ SS.toIndBase.params)
      (Expr_mkAppN (Expr_bvar (1 + IndSpec_nI SS + IndSpec_n SS))
         (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0]))
End

(* Lean: Fragment.IndSpec.ihVal  whitepaper/Fragment/Decl.lean:280-293 *)
Definition IndSpec_ihVal_def:
  IndSpec_ihVal (SS : IndSpec) (nF : num) (k : num) (Field_ordinary _) = Expr_sort Level_zero /\
  IndSpec_ihVal SS nF k Field_container = Expr_sort Level_zero /\
  IndSpec_ihVal SS nF k (Field_reflexive tele es) =
    (let m = LENGTH tele in
     Expr_mkLams (Expr_liftCtx (\t TT. Expr_atCtx nF k 0 (IndSpec_n SS + 1) t TT) tele)
       (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS))
         (Expr_varsAt (m + nF + IndSpec_n SS + 1) (IndSpec_nP SS) ++ [Expr_bvar (m + nF + IndSpec_n SS)] ++
           Expr_varsAt (m + nF) (IndSpec_n SS) ++
           MAP (Expr_atCtx nF k 0 (IndSpec_n SS + 1) m) es ++
           [Expr_mkAppN (Expr_bvar (m + nF - 1 - k)) (Expr_varsAt 0 m)])))
End

(* Lean: Fragment.IndSpec.ruleCtx  whitepaper/Fragment/Decl.lean:295-298 *)
Definition IndSpec_ruleCtx_def:
  IndSpec_ruleCtx (SS : IndSpec) (c : CtorSpec) =
    IndSpec_fieldCtxAt SS c (IndSpec_n SS + 1) ++ IndSpec_minorsCtx SS ++ [IndSpec_motiveTy SS] ++
      SS.toIndBase.params
End

(* Lean: Fragment.IndSpec.ruleBodyTy  whitepaper/Fragment/Decl.lean:300-306 *)
Definition IndSpec_ruleBodyTy_def:
  IndSpec_ruleBodyTy (SS : IndSpec) (c : CtorSpec) =
    (let nF = LENGTH c.fields in
     Expr_mkAppN (Expr_bvar (nF + IndSpec_n SS))
       (MAP (Expr_atCtx nF nF 0 (IndSpec_n SS + 1) 0) c.idx ++
         [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
            (Expr_varsAt (nF + IndSpec_n SS + 1) (IndSpec_nP SS) ++ Expr_varsAt 0 nF)]))
End

(* Lean: Fragment.IndSpec.ruleType  whitepaper/Fragment/Decl.lean:308-313 *)
Definition IndSpec_ruleType_def:
  IndSpec_ruleType (SS : IndSpec) (c : CtorSpec) =
    Expr_mkPis (IndSpec_ruleCtx SS c) (IndSpec_ruleBodyTy SS c)
End

(* Lean: Fragment.IndSpec.ruleRhs  whitepaper/Fragment/Decl.lean:315-322 *)
Definition IndSpec_ruleRhs_def:
  IndSpec_ruleRhs (SS : IndSpec) (c : CtorSpec) (j : num) =
    (let nF = LENGTH c.fields in
     Expr_mkLams (IndSpec_ruleCtx SS c)
       (Expr_mkAppN (Expr_bvar (nF + IndSpec_n SS - 1 - j))
         (Expr_varsAt 0 nF ++ MAP (\kf. IndSpec_ihVal SS nF (FST kf) (SND kf)) (CtorSpec_recFields c))))
End

(* Lean: Fragment.IndSpec.isK  whitepaper/Fragment/Decl.lean:324-332 *)
Definition IndSpec_isK_def:
  IndSpec_isK (SS : IndSpec) <=>
    IS_NONE SS.nest /\ SS.toIndBase.sort = Level_zero /\
      (case SS.toIndBase.ctors of
         [c] => NULL c.fields
       | _ => F)
End

(* Lean: Fragment.IndSpec.rules  whitepaper/Fragment/Decl.lean:334-339 *)
Definition IndSpec_rules_def:
  IndSpec_rules (SS : IndSpec) =
    MAP (\j.
      let c = List_getD SS.toIndBase.ctors j <| name := "" ; fields := [] ; idx := [] |> in
      <| ctor := c.name ; nfields := LENGTH c.fields ; rhs := IndSpec_ruleRhs SS c j ;
         inst := NONE ; k := IndSpec_isK SS |>)
      (COUNT_LIST (IndSpec_n SS))
End

(* Lean: Fragment.IndSpec.classField  whitepaper/Fragment/Decl.lean:356-363 *)
Definition IndSpec_classField_def:
  IndSpec_classField (SS : IndSpec) (N : NestInfo) (k : num) (Field_ordinary A) =
    (if NestInfo_isMember N k (Field_ordinary A) then
       Field_reflexive [] (MAP (\x. Expr_liftN k x 0) N.idx)
     else Field_ordinary (Expr_instChainAt (Expr_instL N.K.lparams N.lsK A) (IndSpec_classArgs SS N 0) k)) /\
  IndSpec_classField SS N k (Field_reflexive _ _) = Field_container /\
  IndSpec_classField SS N k Field_container = Field_container
End

(* Lean: Fragment.IndSpec.classFields  whitepaper/Fragment/Decl.lean:365-368 *)
Definition IndSpec_classFields_def:
  IndSpec_classFields (SS : IndSpec) (N : NestInfo) [] = [] /\
  IndSpec_classFields SS N (f :: rest) =
    IndSpec_classField SS N (LENGTH rest) f :: IndSpec_classFields SS N rest
End

(* Lean: Fragment.IndSpec.classCtor  whitepaper/Fragment/Decl.lean:388-390 *)
Definition IndSpec_classCtor_def:
  IndSpec_classCtor (SS : IndSpec) (N : NestInfo) (c : CtorSpec) =
    <| name := c.name ; fields := IndSpec_classFields SS N c.fields ; idx := [] |>
End

(* Lean: Fragment.IndSpec.oN  whitepaper/Fragment/Decl.lean:392-394 *)
Definition IndSpec_oN_def:
  IndSpec_oN (SS : IndSpec) (N : NestInfo) = 2 + IndSpec_n SS + NestInfo_nK N
End

(* Lean: Fragment.IndSpec.motiveTy1  whitepaper/Fragment/Decl.lean:396-398 *)
Definition IndSpec_motiveTy1_def:
  IndSpec_motiveTy1 (SS : IndSpec) (N : NestInfo) =
    Expr_mkPis [IndSpec_classTy SS N 1] (Expr_sort (IndSpec_ell SS))
End

(* Lean: Fragment.IndSpec.minorTyN  whitepaper/Fragment/Decl.lean:400-409 *)
Definition IndSpec_minorTyN_def:
  IndSpec_minorTyN (SS : IndSpec) (c : CtorSpec) (j : num) =
    (let nF = LENGTH c.fields in
     let nIh = LENGTH (CtorSpec_recFields c) in
     let oo = 2 + j in
     Expr_mkPis (IndSpec_ihCtxAt c oo ++ IndSpec_fieldCtxAt SS c oo)
       (Expr_mkAppN (Expr_bvar (nIh + nF + oo - 1))
         (MAP (Expr_atCtx nF nF nIh oo 0) c.idx ++
           [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
              (Expr_varsAt (nIh + nF + oo) (IndSpec_nP SS) ++ Expr_varsAt nIh nF)])))
End

(* Lean: Fragment.IndSpec.minorTyK  whitepaper/Fragment/Decl.lean:411-423 *)
Definition IndSpec_minorTyK_def:
  IndSpec_minorTyK (SS : IndSpec) (N : NestInfo) (c : CtorSpec) (j : num) =
    (let c' = IndSpec_classCtor SS N c in
     let nF = LENGTH c'.fields in
     let nIh = LENGTH (CtorSpec_recFields c') in
     let oo = 2 + IndSpec_n SS + j in
     Expr_mkPis (IndSpec_ihCtxAt c' oo ++ IndSpec_fieldCtxAt SS c' oo)
       (Expr_mkAppN (Expr_bvar (nIh + nF + oo - 2))
         [Expr_mkAppN (Expr_const c.name N.lsK)
            (IndSpec_classArgs SS N (nIh + nF + oo) ++ Expr_varsAt nIh nF)]))
End

(* Lean: Fragment.IndSpec.minorsCtxN  whitepaper/Fragment/Decl.lean:425-428 *)
Definition IndSpec_minorsCtxN_def:
  IndSpec_minorsCtxN (SS : IndSpec) =
    REVERSE (MAP (\j. IndSpec_minorTyN SS
                        (List_getD SS.toIndBase.ctors j <| name := "" ; fields := [] ; idx := [] |>) j)
               (COUNT_LIST (IndSpec_n SS)))
End

(* Lean: Fragment.IndSpec.minorsCtxK  whitepaper/Fragment/Decl.lean:430-432 *)
Definition IndSpec_minorsCtxK_def:
  IndSpec_minorsCtxK (SS : IndSpec) (N : NestInfo) =
    REVERSE (MAP (\j. IndSpec_minorTyK SS N
                        (List_getD N.K.ctors j <| name := "" ; fields := [] ; idx := [] |>) j)
               (COUNT_LIST (NestInfo_nK N)))
End

(* Lean: Fragment.IndSpec.extrasN  whitepaper/Fragment/Decl.lean:434-438 *)
Definition IndSpec_extrasN_def:
  IndSpec_extrasN (SS : IndSpec) (N : NestInfo) =
    IndSpec_minorsCtxK SS N ++ IndSpec_minorsCtxN SS ++ [IndSpec_motiveTy1 SS N; IndSpec_motiveTy SS]
End

(* Lean: Fragment.IndSpec.recCtxN  whitepaper/Fragment/Decl.lean:440-443 *)
Definition IndSpec_recCtxN_def:
  IndSpec_recCtxN (SS : IndSpec) (N : NestInfo) =
    IndSpec_famVars SS (IndSpec_oN SS N) :: IndSpec_indicesAt SS (IndSpec_oN SS N) ++
      IndSpec_extrasN SS N ++ SS.toIndBase.params
End

(* Lean: Fragment.IndSpec.recTypeN  whitepaper/Fragment/Decl.lean:445-448 *)
Definition IndSpec_recTypeN_def:
  IndSpec_recTypeN (SS : IndSpec) (N : NestInfo) =
    Expr_mkPis (IndSpec_recCtxN SS N)
      (Expr_mkAppN (Expr_bvar (IndSpec_nI SS + IndSpec_oN SS N))
         (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0]))
End

(* Lean: Fragment.IndSpec.rec1Ctx  whitepaper/Fragment/Decl.lean:450-452 *)
Definition IndSpec_rec1Ctx_def:
  IndSpec_rec1Ctx (SS : IndSpec) (N : NestInfo) =
    IndSpec_classTy SS N (IndSpec_oN SS N) :: IndSpec_extrasN SS N ++ SS.toIndBase.params
End

(* Lean: Fragment.IndSpec.rec1Type  whitepaper/Fragment/Decl.lean:454-457 *)
Definition IndSpec_rec1Type_def:
  IndSpec_rec1Type (SS : IndSpec) (N : NestInfo) =
    Expr_mkPis (IndSpec_rec1Ctx SS N) (Expr_mkAppN (Expr_bvar (IndSpec_oN SS N - 1)) [Expr_bvar 0])
End

(* Lean: Fragment.IndSpec.ihValN  whitepaper/Fragment/Decl.lean:459-473 *)
Definition IndSpec_ihValN_def:
  IndSpec_ihValN (SS : IndSpec) (N : NestInfo) (nF : num) (k : num) (Field_ordinary _) =
    Expr_sort Level_zero /\
  IndSpec_ihValN SS N nF k (Field_reflexive tele es) =
    (let m = LENGTH tele in
     Expr_mkLams (Expr_liftCtx (\t TT. Expr_atCtx nF k 0 (IndSpec_oN SS N) t TT) tele)
       (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS))
         (Expr_varsAt (m + nF + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt (m + nF) (IndSpec_oN SS N) ++
           MAP (Expr_atCtx nF k 0 (IndSpec_oN SS N) m) es ++
           [Expr_mkAppN (Expr_bvar (m + nF - 1 - k)) (Expr_varsAt 0 m)]))) /\
  IndSpec_ihValN SS N nF k Field_container =
    Expr_mkAppN (Expr_const N.aux (IndSpec_recLvls SS))
      (Expr_varsAt (nF + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt nF (IndSpec_oN SS N) ++
        [Expr_bvar (nF - 1 - k)])
End

(* Lean: Fragment.IndSpec.ruleCtxN  whitepaper/Fragment/Decl.lean:475-479 *)
Definition IndSpec_ruleCtxN_def:
  IndSpec_ruleCtxN (SS : IndSpec) (N : NestInfo) (c : CtorSpec) =
    IndSpec_fieldCtxAt SS c (IndSpec_oN SS N) ++ IndSpec_extrasN SS N ++ SS.toIndBase.params
End

(* Lean: Fragment.IndSpec.ruleBodyTyN  whitepaper/Fragment/Decl.lean:481-486 *)
Definition IndSpec_ruleBodyTyN_def:
  IndSpec_ruleBodyTyN (SS : IndSpec) (N : NestInfo) (c : CtorSpec) =
    (let nF = LENGTH c.fields in
     Expr_mkAppN (Expr_bvar (nF + IndSpec_oN SS N - 1))
       (MAP (Expr_atCtx nF nF 0 (IndSpec_oN SS N) 0) c.idx ++
         [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
            (Expr_varsAt (nF + IndSpec_oN SS N) (IndSpec_nP SS) ++ Expr_varsAt 0 nF)]))
End

(* Lean: Fragment.IndSpec.ruleTypeN  whitepaper/Fragment/Decl.lean:488-489 *)
Definition IndSpec_ruleTypeN_def:
  IndSpec_ruleTypeN (SS : IndSpec) (N : NestInfo) (c : CtorSpec) =
    Expr_mkPis (IndSpec_ruleCtxN SS N c) (IndSpec_ruleBodyTyN SS N c)
End

(* Lean: Fragment.IndSpec.rule1BodyTy  whitepaper/Fragment/Decl.lean:491-495 *)
Definition IndSpec_rule1BodyTy_def:
  IndSpec_rule1BodyTy (SS : IndSpec) (N : NestInfo) (c : CtorSpec) =
    (let nF = LENGTH (IndSpec_classCtor SS N c).fields in
     Expr_mkAppN (Expr_bvar (nF + IndSpec_oN SS N - 2))
       [Expr_mkAppN (Expr_const c.name N.lsK)
          (IndSpec_classArgs SS N (nF + IndSpec_oN SS N) ++ Expr_varsAt 0 nF)])
End

(* Lean: Fragment.IndSpec.rule1Type  whitepaper/Fragment/Decl.lean:497-499 *)
Definition IndSpec_rule1Type_def:
  IndSpec_rule1Type (SS : IndSpec) (N : NestInfo) (c : CtorSpec) =
    Expr_mkPis (IndSpec_ruleCtxN SS N (IndSpec_classCtor SS N c)) (IndSpec_rule1BodyTy SS N c)
End

(* Lean: Fragment.IndSpec.ruleRhsN  whitepaper/Fragment/Decl.lean:501-507 *)
Definition IndSpec_ruleRhsN_def:
  IndSpec_ruleRhsN (SS : IndSpec) (N : NestInfo) (c : CtorSpec) (j : num) =
    (let nF = LENGTH c.fields in
     Expr_mkLams (IndSpec_ruleCtxN SS N c)
       (Expr_mkAppN (Expr_bvar (nF + NestInfo_nK N + IndSpec_n SS - 1 - j))
         (Expr_varsAt 0 nF ++
           MAP (\kf. IndSpec_ihValN SS N nF (FST kf) (SND kf)) (CtorSpec_recFields c))))
End

(* Lean: Fragment.IndSpec.rule1Rhs  whitepaper/Fragment/Decl.lean:509-516 *)
Definition IndSpec_rule1Rhs_def:
  IndSpec_rule1Rhs (SS : IndSpec) (N : NestInfo) (c : CtorSpec) (j : num) =
    (let c' = IndSpec_classCtor SS N c in
     let nF = LENGTH c'.fields in
     Expr_mkLams (IndSpec_ruleCtxN SS N c')
       (Expr_mkAppN (Expr_bvar (nF + NestInfo_nK N - 1 - j))
         (Expr_varsAt 0 nF ++
           MAP (\kf. IndSpec_ihValN SS N nF (FST kf) (SND kf)) (CtorSpec_recFields c'))))
End

(* Lean: Fragment.IndSpec.rulesN  whitepaper/Fragment/Decl.lean:518-522 *)
Definition IndSpec_rulesN_def:
  IndSpec_rulesN (SS : IndSpec) (N : NestInfo) =
    MAP (\j.
      let c = List_getD SS.toIndBase.ctors j <| name := "" ; fields := [] ; idx := [] |> in
      <| ctor := c.name ; nfields := LENGTH c.fields ; rhs := IndSpec_ruleRhsN SS N c j ;
         inst := NONE ; k := F |>)
      (COUNT_LIST (IndSpec_n SS))
End

(* Lean: Fragment.IndSpec.rules1  whitepaper/Fragment/Decl.lean:524-530 *)
Definition IndSpec_rules1_def:
  IndSpec_rules1 (SS : IndSpec) (N : NestInfo) =
    MAP (\j.
      let c = List_getD N.K.ctors j <| name := "" ; fields := [] ; idx := [] |> in
      <| ctor := c.name ; nfields := LENGTH c.fields ; rhs := IndSpec_rule1Rhs SS N c j ;
         inst := SOME (N.lsK, IndSpec_classArgs SS N 0) ; k := F |>)
      (COUNT_LIST (NestInfo_nK N))
End

(* Lean: Fragment.IndSpec.indInfo  whitepaper/Fragment/Decl.lean:534-535 *)
Definition IndSpec_indInfo_def:
  IndSpec_indInfo (SS : IndSpec) =
    <| lparams := SS.toIndBase.lparams ; type := IndSpec_indType SS ;
       kind := ConstKind_induct (IndSpec_nP SS) (IndSpec_nI SS)
                 (MAP (\x. x.name) SS.toIndBase.ctors) SS |>
End

(* Lean: Fragment.IndSpec.ctorInfo  whitepaper/Fragment/Decl.lean:537-539 *)
Definition IndSpec_ctorInfo_def:
  IndSpec_ctorInfo (SS : IndSpec) (c : CtorSpec) =
    <| lparams := SS.toIndBase.lparams ; type := IndSpec_ctorType SS c ;
       kind := ConstKind_ctor SS.toIndBase.name (IndSpec_nP SS) (LENGTH c.fields) |>
End

(* Lean: Fragment.IndSpec.recInfo  whitepaper/Fragment/Decl.lean:541-543 *)
Definition IndSpec_recInfo_def:
  IndSpec_recInfo (SS : IndSpec) =
    <| lparams := IndSpec_recLparams SS ; type := IndSpec_recType SS ;
       kind := ConstKind_recursor (IndSpec_nP SS) 1 (IndSpec_n SS) (IndSpec_nI SS) (IndSpec_rules SS) |>
End

(* Lean: Fragment.IndSpec.envInd  whitepaper/Fragment/Decl.lean:545-546 *)
Definition IndSpec_envInd_def:
  IndSpec_envInd (SS : IndSpec) (env : Env) = Env_add env SS.toIndBase.name (IndSpec_indInfo SS)
End

(* Lean: Fragment.IndSpec.envCtors  whitepaper/Fragment/Decl.lean:548-551 *)
Definition IndSpec_envCtors_def:
  IndSpec_envCtors (SS : IndSpec) (env : Env) =
    FOLDL (\e c. Env_add e c.name (IndSpec_ctorInfo SS c)) (IndSpec_envInd SS env) SS.toIndBase.ctors
End

(* Lean: Fragment.IndSpec.recInfoN  whitepaper/Fragment/Decl.lean:553-556 *)
Definition IndSpec_recInfoN_def:
  IndSpec_recInfoN (SS : IndSpec) (N : NestInfo) =
    <| lparams := IndSpec_recLparams SS ; type := IndSpec_recTypeN SS N ;
       kind := ConstKind_recursor (IndSpec_nP SS) 2 (IndSpec_n SS + NestInfo_nK N) (IndSpec_nI SS)
                 (IndSpec_rulesN SS N) |>
End

(* Lean: Fragment.IndSpec.rec1Info  whitepaper/Fragment/Decl.lean:558-560 *)
Definition IndSpec_rec1Info_def:
  IndSpec_rec1Info (SS : IndSpec) (N : NestInfo) =
    <| lparams := IndSpec_recLparams SS ; type := IndSpec_rec1Type SS N ;
       kind := ConstKind_recursor (IndSpec_nP SS) 2 (IndSpec_n SS + NestInfo_nK N) 0
                 (IndSpec_rules1 SS N) |>
End

(* Lean: Fragment.IndSpec.installN  whitepaper/Fragment/Decl.lean:562-565 *)
Definition IndSpec_installN_def:
  IndSpec_installN (SS : IndSpec) (N : NestInfo) (env : Env) =
    Env_add (Env_add (IndSpec_envCtors SS env) SS.toIndBase.recName (IndSpec_recInfoN SS N))
      N.aux (IndSpec_rec1Info SS N)
End

(* Lean: Fragment.IndSpec.install  whitepaper/Fragment/Decl.lean:567-572 *)
Definition IndSpec_install_def:
  IndSpec_install (SS : IndSpec) (env : Env) =
    case SS.nest of
      NONE => Env_add (IndSpec_envCtors SS env) SS.toIndBase.recName (IndSpec_recInfo SS)
    | SOME N => IndSpec_installN SS N env
End

(* Lean: Fragment.Expr.Scoped  whitepaper/Fragment/Decl.lean:580-584 *)
Definition Expr_Scoped_def:
  Expr_Scoped (env : Env) (ps : Name list) (k : num) (e : Expr) <=>
    Expr_closedAt k e /\ (!c. MEM c (Expr_consts e) ==> IS_SOME (Env_findQ env c)) /\
    Expr_lparamsIn ps e
End

(* Lean: Fragment.DefOk  whitepaper/Fragment/Decl.lean:592-606 *)
Definition DefOk_def:
  DefOk (lo : oracle) (env : Env) (c : Name) (ci : ConstInfo) <=>
    Env_findQ env c = NONE /\
    (?s u. Infer lo env [] ci.type s /\ Red lo env [] s (Expr_sort u)) /\
    (?v TT. ci.kind = ConstKind_defn v /\ Infer lo env [] v TT /\ DefEq lo env [] TT ci.type /\
       Expr_lparamsIn ci.lparams v) /\
    Expr_lparamsIn ci.lparams ci.type
End

(* Lean: Fragment.ThmOk  whitepaper/Fragment/Decl.lean:608-618 *)
Definition ThmOk_def:
  ThmOk (lo : oracle) (env : Env) (c : Name) (ci : ConstInfo) (v : Expr) <=>
    ci.kind = ConstKind_assumed /\
    DefOk lo env c (ci with kind := ConstKind_defn v) /\
    (?s u. Infer lo env [] ci.type s /\ Red lo env [] s (Expr_sort u) /\ lo.eq u Level_zero)
End

(* Lean: Fragment.IndSpec.fieldScoped  whitepaper/Fragment/Decl.lean:641-656 *)
Definition IndSpec_fieldScoped_def:
  IndSpec_fieldScoped (SS : IndSpec) (env : Env) (k : num) (Field_ordinary A) =
    Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k) A /\
  IndSpec_fieldScoped SS env k (Field_reflexive tele es) =
    ((!t TT. oEL t tele = SOME TT ==>
        Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + (LENGTH tele - 1 - t)) TT) /\
     LENGTH es = IndSpec_nI SS /\
     (!e. MEM e es ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + k + LENGTH tele) e)) /\
  IndSpec_fieldScoped SS env k Field_container = IS_SOME SS.nest
End

(* Lean: Fragment.IndSpec.fieldNoRecDep  whitepaper/Fragment/Decl.lean:658-669 *)
Definition IndSpec_fieldNoRecDep_def:
  IndSpec_fieldNoRecDep (earlier : Field list) (Field_ordinary A) =
    (!i f. oEL i earlier = SOME f ==> Field_isRec f ==> ~ Expr_usesVar i A) /\
  IndSpec_fieldNoRecDep earlier (Field_reflexive tele es) =
    (!i f. oEL i earlier = SOME f ==> Field_isRec f ==>
       (!t TT. oEL t tele = SOME TT ==> ~ Expr_usesVar (LENGTH tele - 1 - t + i) TT) /\
       !e. MEM e es ==> ~ Expr_usesVar (LENGTH tele + i) e) /\
  IndSpec_fieldNoRecDep earlier Field_container = T
End

(* Lean: Fragment.IndSpec.NestScoped  whitepaper/Fragment/Decl.lean:671-692 *)
Definition IndSpec_NestScoped_def:
  IndSpec_NestScoped (SS : IndSpec) (env : Env) <=>
    !N. SS.nest = SOME N ==>
      IS_SOME (Env_findQ env N.K.name) /\ N.K.name <> SS.toIndBase.name /\
      LENGTH N.lsK = LENGTH N.K.lparams /\ (!l. MEM l N.lsK ==> Level_paramsIn SS.toIndBase.lparams l) /\
      LENGTH N.args + 1 = NestInfo_nPK N /\ LENGTH N.idx = IndSpec_nI SS /\
      (!e. MEM e N.args ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e) /\
      (!e. MEM e N.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS) e) /\
      NestInfo_Positive N /\
      (!c. MEM c N.K.ctors ==> !i f. oEL i c.fields = SOME f ==>
         IndSpec_fieldScoped (NestInfo_KS N) env (LENGTH c.fields - 1 - i) f) /\
      (!c. MEM c N.K.ctors ==> IS_SOME (Env_findQ env c.name))
End

(* Lean: Fragment.IndSpec.Scoped  whitepaper/Fragment/Decl.lean:694-710 *)
Definition IndSpec_Scoped_def:
  IndSpec_Scoped (SS : IndSpec) (env : Env) <=>
    (!i A. oEL i SS.toIndBase.params = SOME A ==>
       Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS - 1 - i) A) /\
    (!t TT. oEL t SS.toIndBase.indices = SOME TT ==>
       Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + (IndSpec_nI SS - 1 - t)) TT) /\
    Level_paramsIn SS.toIndBase.lparams SS.toIndBase.sort /\
    (!c. MEM c SS.toIndBase.ctors ==>
       (!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f) /\
       (!i f. oEL i c.fields = SOME f ==> IndSpec_fieldNoRecDep (DROP (i + 1) c.fields) f) /\
       LENGTH c.idx = IndSpec_nI SS /\
       (!e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH c.fields) e)) /\
    (SS.toIndBase.large ==> ~ MEM SS.toIndBase.elim SS.toIndBase.lparams) /\
    ALL_DISTINCT SS.toIndBase.lparams /\
    IndSpec_NestScoped SS env
End

(* Lean: Fragment.IndSpec.FieldBound  whitepaper/Fragment/Decl.lean:712-717 *)
Definition IndSpec_FieldBound_def:
  IndSpec_FieldBound (lo : oracle) (SS : IndSpec) (v : Level) <=>
    lo.eq SS.toIndBase.sort Level_zero \/ lo.le v SS.toIndBase.sort
End

(* Lean: Fragment.IndSpec.NeverProp  whitepaper/Fragment/Decl.lean:719-721 *)
Definition IndSpec_NeverProp_def:
  IndSpec_NeverProp (lo : oracle) (SS : IndSpec) <=> lo.le (Level_succ Level_zero) SS.toIndBase.sort
End

(* Lean: Fragment.IndSpec.SubsingletonField  whitepaper/Fragment/Decl.lean:723-730 *)
Definition IndSpec_SubsingletonField_def:
  IndSpec_SubsingletonField (lo : oracle) (SS : IndSpec) (v : Level) (i : num) (idx : Expr list) <=>
    SS.toIndBase.large ==> ~ IndSpec_NeverProp lo SS ==> (lo.eq v Level_zero \/ MEM (Expr_bvar i) idx)
End

(* Lean: Fragment.IndSpec.Ok  whitepaper/Fragment/Decl.lean:732-777 *)
Definition IndSpec_Ok_def:
  IndSpec_Ok (lo : oracle) (SS : IndSpec) (env : Env) <=>
    ALL_DISTINCT (SS.toIndBase.name :: SS.toIndBase.recName :: MAP (\x. x.name) SS.toIndBase.ctors) /\
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: MAP (\x. x.name) SS.toIndBase.ctors) ==>
       Env_findQ env m = NONE) /\
    IndSpec_Scoped SS env /\
    (?TT. Infer lo env [] (IndSpec_indType SS) TT) /\
    (!c. MEM c SS.toIndBase.ctors ==>
       (?TT u. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT /\
          Red lo (IndSpec_envInd SS env) [] TT (Expr_sort u)) /\
       (!i A. oEL i (IndSpec_fieldCtx SS c.fields) = SOME A ==>
          ?s v. Infer lo (IndSpec_envInd SS env)
                  (DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params) A s /\
            Red lo (IndSpec_envInd SS env)
              (DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params) s (Expr_sort v) /\
            IndSpec_FieldBound lo SS v /\ IndSpec_SubsingletonField lo SS v i c.idx) /\
       (!i tele es. oEL i c.fields = SOME (Field_reflexive tele es) ==> !t TT. oEL t tele = SOME TT ==>
          ?s w. Infer lo (IndSpec_envInd SS env)
                  (DROP (t + 1) tele ++ DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params) TT s /\
            Red lo (IndSpec_envInd SS env)
              (DROP (t + 1) tele ++ DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params)
              s (Expr_sort w) /\
            IndSpec_FieldBound lo SS w) /\
       (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleType SS c) TT)) /\
    (SS.toIndBase.large ==> ~ IndSpec_NeverProp lo SS ==> LENGTH SS.toIndBase.ctors <= 1) /\
    (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_recType SS) TT)
End

(* Lean: Fragment.IndSpec.OkN  whitepaper/Fragment/Decl.lean:779-823 *)
Definition IndSpec_OkN_def:
  IndSpec_OkN (lo : oracle) (SS : IndSpec) (N : NestInfo) (env : Env) <=>
    SS.nest = SOME N /\
    ALL_DISTINCT (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                    MAP (\x. x.name) SS.toIndBase.ctors) /\
    (!m. MEM m (SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
                  MAP (\x. x.name) SS.toIndBase.ctors) ==>
       Env_findQ env m = NONE) /\
    IndSpec_Scoped SS env /\
    (?TT. Infer lo env [] (IndSpec_indType SS) TT) /\
    (!c. MEM c SS.toIndBase.ctors ==>
       (?TT u. Infer lo (IndSpec_envInd SS env) [] (IndSpec_ctorType SS c) TT /\
          Red lo (IndSpec_envInd SS env) [] TT (Expr_sort u)) /\
       (!i A. oEL i (IndSpec_fieldCtx SS c.fields) = SOME A ==>
          ?s v. Infer lo (IndSpec_envInd SS env)
                  (DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params) A s /\
            Red lo (IndSpec_envInd SS env)
              (DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params) s (Expr_sort v) /\
            IndSpec_FieldBound lo SS v) /\
       (!i tele es. oEL i c.fields = SOME (Field_reflexive tele es) ==> !t TT. oEL t tele = SOME TT ==>
          ?s w. Infer lo (IndSpec_envInd SS env)
                  (DROP (t + 1) tele ++ DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params) TT s /\
            Red lo (IndSpec_envInd SS env)
              (DROP (t + 1) tele ++ DROP (i + 1) (IndSpec_fieldCtx SS c.fields) ++ SS.toIndBase.params)
              s (Expr_sort w) /\
            IndSpec_FieldBound lo SS w) /\
       (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_ruleTypeN SS N c) TT)) /\
    (?ci. Env_findQ env N.K.name = SOME ci /\
       ci.kind = ConstKind_induct (NestInfo_nPK N) 0 (MAP (\x. x.name) N.K.ctors) (IndBase_spec N.K)) /\
    lo.eq (Level_subst N.K.lparams N.lsK N.K.sort) SS.toIndBase.sort /\
    lo.eq (Level_subst N.K.lparams N.lsK (NestInfo_memberLevel N)) SS.toIndBase.sort /\
    (?TT u. Infer lo (IndSpec_envInd SS env) SS.toIndBase.params (IndSpec_classTy SS N 0) TT /\
       Red lo (IndSpec_envInd SS env) SS.toIndBase.params TT (Expr_sort u)) /\
    (SS.toIndBase.large ==> IndSpec_NeverProp lo SS) /\
    (!c. MEM c N.K.ctors ==> ?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rule1Type SS N c) TT) /\
    (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_recTypeN SS N) TT) /\
    (?TT. Infer lo (IndSpec_envCtors SS env) [] (IndSpec_rec1Type SS N) TT)
End

(* Lean: Fragment.IndOk  whitepaper/Fragment/Decl.lean:827-832 *)
Definition IndOk_def:
  IndOk (lo : oracle) (env : Env) (SS : IndSpec) <=>
    case SS.nest of
      NONE => IndSpec_Ok lo SS env
    | SOME N => IndSpec_OkN lo SS N env
End
