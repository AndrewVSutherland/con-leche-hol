Theory CL3_Verify_Inductives_GenDepth_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_ClassRead CLT_Verify_Shift CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CL_Verify_Denote_IndFrame_1 CLT_Kernel_Env CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ClassGen.minorTy_depth  Verify_Inductives_GenDepth.lean:248 *)
Theorem CL_ClassGen_minorTy_depth:
  !(g:CL_ClassGen) (c:num) (x:CL_ClassCtor) (d0:num).
    CL_Expr_fvarsBelow d0 x.tyD ==>
    CL_Expr_fvarsBelow d0 x.tyN ==>
    (!(e:CL_Expr). MEM e (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ==> CL_Expr_fvarsBelow d0 e) ==>
    (!(t:num).
       t = c \/ (?(i:num) (tele:num). MEM (i, (t, tele)) (CL_ClassCtor_recs x)) ==>
       g.nP +
         CL_Option_getD (CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t) 0 <
         d0) ==>
    (!(TT:CL_Expr).
       CL_Expr_fvarsBelow d0 TT ==>
       CL_ClassGen_minorTy g c x d0 = SOME TT ==>
       (!(k:num). CL_ClassGen_minorTy g c x (d0 + k) = SOME TT))
Proof
  rpt strip_tac >> Induct_on `k` >> simp [ADD_CLAUSES] >>
  `d0 <= d0 + k` by decide_tac >>
  `!e. CL_Expr_fvarsBelow d0 e ==> CL_Expr_fvarsBelow (d0 + k) e`
    by metis_tac [CL_Expr_fvarsBelow_mono] >>
  `CL_ClassGen_minorTy g c x (d0 + k + 1) =
     SOME (CL_Expr_shiftFrom (d0 + k) TT)` by
    (irule (Q.SPECL [`g`,`c`,`x`,`d0 + k`,`d0 + k`] CL_ClassGen_minorTy_shiftFrom) >> simp [] >>
     rpt conj_tac >> rpt strip_tac >>
     metis_tac [LESS_LESS_EQ_TRANS]) >>
  fs [GSYM ADD1, CL_Expr_shiftFrom_eq_self]
QED

(* Lean: ConLeche.ClassGen.ihTy  Verify_Inductives_GenDepth.lean:269 *)
Definition CL_ClassGen_ihTy_def:
  (CL_ClassGen_ihTy : CL_ClassGen -> num -> num -> CL_Expr -> CL_Expr -> num -> CL_Expr option)
    (g:CL_ClassGen)
    (t:num)
    (tele:num)
    (w:CL_Expr)
    (f:CL_Expr)
    (e:num) =
    case CL_ClassGen_ihParts g t tele w e of
      NONE => NONE
    | SOME xx =>
          (let ((xs:CL_Expr list), (idx:CL_Expr list)) = xx in
           SOME
             (CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) e
                (CL_Expr_mkAppN (CL_ClassGen_motVar g t) (idx ++ [CL_Expr_mkAppN f xs]))))
End

Theorem ihParts_opened:
  CL_ClassGen_ihParts g t tele w d = SOME (xs, idx) ==>
  ?leaf. CL_openPisAtFvars tele w d = SOME (xs,leaf)
Proof
  simp [CL_ClassGen_ihParts_def] >>
  Cases_on `CL_openPisAtFvars tele w d` >> simp [] >>
  PairCases_on `x` >> simp []
QED

Theorem ih_binders_shift:
  CL_openPisAtFvars tele w d = SOME (xs,leaf) ==>
  MAP (CL_ClassGen_binder g) (MAP (CL_Expr_shiftFrom d) xs) =
  MAP (CL_Expr_shiftFrom d) (MAP (CL_ClassGen_binder g) xs)
Proof
  disch_then (assume_tac o MATCH_MP CL_openPisAtFvars_index) >>
  simp [MAP_MAP_o] >> irule MAP_CONG >> simp [combinTheory.o_DEF] >>
  simp [MEM_EL] >> rpt strip_tac >>
  `oEL n xs = SOME (EL n xs)` by simp [oEL_THM] >>
  first_x_assum (drule_then strip_assume_tac) >>
  irule CL_ClassGen_binder_shiftFrom >> fs []
QED

Theorem ihTy_step:
  CL_Expr_fvarsBelow d w /\ CL_Expr_fvarsBelow d f /\
  g.nP + CL_Option_getD
    (CL_ClassRead_motiveSlot (<| slots := g.slots; recCls := [] |> : CL_ClassRead) t) 0 < d /\
  CL_Expr_fvarsBelow d TT /\ CL_ClassGen_ihTy g t tele w f d = SOME TT ==>
  CL_ClassGen_ihTy g t tele w f (d + 1) = SOME TT
Proof
  strip_tac >>
  Cases_on `CL_ClassGen_ihParts g t tele w d` >> fs [CL_ClassGen_ihTy_def] >>
  PairCases_on `x` >> fs [] >>
  drule_then strip_assume_tac ihParts_opened >>
  drule_then assume_tac ih_binders_shift >>
  `CL_ClassGen_ihParts g t tele w (d + 1) =
     SOME (MAP (CL_Expr_shiftFrom d) x0, MAP (CL_Expr_shiftFrom d) x1)` by
    (mp_tac (Q.SPECL [`g`,`d`,`t`,`tele`,`d`,`w`,`x0`,`x1`] CL_ClassGen_ihParts_shiftFrom) >>
     simp [CL_Expr_shiftFrom_eq_self]) >>
  `CL_Expr_shiftFrom d (CL_ClassGen_motVar g t) = CL_ClassGen_motVar g t` by
    simp [CL_ClassGen_motVar_def, CL_ClassGen_slotVar_def, CL_shiftFrom_fvar_lt] >>
  gvs [] >>
  qpat_x_assum `CL_Expr_fvarsBelow d (CL_closeTelescope _ _ _)`
    (mp_tac o MATCH_MP CL_Expr_shiftFrom_eq_self) >>
  simp [CL_closeTelescope_shiftFrom, CL_Expr_shiftFrom_mkAppN,
        CL_Expr_shiftFrom_eq_self, MAP_APPEND, CL_ClassGen_ihTy_def]
QED

(* Lean: ConLeche.ClassGen.ihTy_depth  Verify_Inductives_GenDepth.lean:278 *)
Theorem CL_ClassGen_ihTy_depth:
  !(g:CL_ClassGen) (t:num) (tele:num) (w:CL_Expr) (f:CL_Expr) (e0:num).
    CL_Expr_fvarsBelow e0 w ==>
    CL_Expr_fvarsBelow e0 f ==>
    g.nP +
      CL_Option_getD (CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t) 0 <
      e0 ==>
    (!(TT:CL_Expr).
       CL_Expr_fvarsBelow e0 TT ==>
       CL_ClassGen_ihTy g t tele w f e0 = SOME TT ==>
       (!(k:num). CL_ClassGen_ihTy g t tele w f (e0 + k) = SOME TT))
Proof
  rpt strip_tac >> Induct_on `k` >> simp [ADD_CLAUSES] >>
  `e0 <= e0 + k` by decide_tac >>
  PURE_REWRITE_TAC [ADD1] >> irule ihTy_step >>
  metis_tac [CL_Expr_fvarsBelow_mono, LESS_LESS_EQ_TRANS]
QED

(* Lean: ConLeche.ClassGen.minorTy_unfold  Verify_Inductives_GenDepth.lean:328 *)
Theorem CL_ClassGen_minorTy_unfold:
  !(g:CL_ClassGen) (c:num) (x:CL_ClassCtor) (d:num) (TT:CL_Expr).
    CL_ClassGen_minorTy g c x d = SOME TT ==>
    (?(fvs:CL_Expr list) (res:CL_Expr) (ws:CL_Expr list) (ihs:CL_Expr list).
       CL_openPisAtFvars x.nF x.tyD d = SOME (fvs, res) /\
       CL_targetPiDomsWith fvs x.tyN = SOME ws /\
       LENGTH ihs = LENGTH (CL_ClassCtor_recs x) /\
       (!(l:num) (i:num) (t:num) (tele:num).
          oEL l (CL_ClassCtor_recs x) = SOME (i, (t, tele)) ==>
          (?(ty:CL_Expr).
             CL_ClassGen_ihTy g t tele (CL_List_getD ws i CL_instInhabitedExpr)
               (CL_List_getD fvs i CL_instInhabitedExpr)
               (d + x.nF + l) =
               SOME ty /\
             oEL l ihs = SOME ty)) /\
       TT =
         CL_closeTelescope (MAP (CL_ClassGen_binder g) fvs ++ ihs) d
           (CL_Expr_mkAppN (CL_ClassGen_motVar g c)
              (DROP (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nPc (CL_Expr_getAppArgs res) ++
                 [CL_Expr_mkAppN
                    (CL_Expr_const x.cv.name (CL_List_getD g.cls c CL_instInhabitedTargetMajor).lvls)
                    ((CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ++ fvs)])))
Proof
  rpt gen_tac >>
  simp [CL_ClassGen_minorTy_def, GSYM CL_ClassCtor_recs_def] >>
  Cases_on `CL_openPisAtFvars x.nF x.tyD d` >> simp [] >>
  PairCases_on `x'` >> rename1 `CL_openPisAtFvars x.nF x.tyD d = SOME (fvs,res)` >>
  Cases_on `CL_targetPiDomsWith fvs x.tyN` >> fs [] >>
  rename1 `CL_targetPiDomsWith fvs x.tyN = SOME ws` >>
  CASE_TAC >> gvs [] >>
  rename1 `CL_List_mapM_opt _ _ = SOME ihs` >>
  strip_tac >> gvs [] >> qexists_tac `ihs` >>
  simp [] >> conj_tac
  >- (drule CL_option_mapM_length >> simp [LENGTH_COUNT_LIST]) >>
  rpt strip_tac >>
  `l < LENGTH (CL_ClassCtor_recs x)` by fs [oEL_THM, AllCaseEqs()] >>
  `oEL l (COUNT_LIST (LENGTH (CL_ClassCtor_recs x))) = SOME l` by
    simp [oEL_THM, LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
  drule_then (qspecl_then [`l`,`l`] mp_tac) CL_option_mapM_getElemQ >>
  simp [CL_List_getD_def, CL_Option_getD_def, CL_ClassGen_ihTy_def]
QED
