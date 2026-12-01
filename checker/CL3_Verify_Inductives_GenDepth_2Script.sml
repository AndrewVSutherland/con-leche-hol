Theory CL3_Verify_Inductives_GenDepth_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_GenRec CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_ClassRead CLT_Kernel_ExprOps CLT_Verify_Shift
  CLT_Kernel_Env CL_Verify_Denote_IndFrame_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_GenDepth_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem minor_open_binders_shift:
  !g p n e d xs leaf.
    p <= d /\ CL_openPisAtFvars n e d = SOME (xs, leaf) ==>
    MAP (CL_ClassGen_binder g) (MAP (CL_Expr_shiftFrom p) xs) =
    MAP (CL_Expr_shiftFrom p) (MAP (CL_ClassGen_binder g) xs)
Proof
  rpt gen_tac >> strip_tac >> simp [MAP_MAP_o] >>
  irule MAP_CONG >> simp [MEM_EL, PULL_EXISTS] >>
  rpt strip_tac >> irule CL_ClassGen_binder_shiftFrom >>
  rpt strip_tac >>
  `oEL n' xs = SOME (EL n' xs)` by simp [oEL_THM] >>
  drule CL_openPisAtFvars_index >>
  disch_then drule >> strip_tac >> gvs [] >> decide_tac
QED

Theorem minor_ih_shift:
  !g p t tele i d ws fvs b.
    p <= d /\ CL_Expr_shiftFrom p (CL_ClassGen_motVar g t) = CL_ClassGen_motVar g t /\
    (case CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr) d of
       NONE => NONE
     | SOME xx => (\(xs,idx). SOME (CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) d
         (CL_Expr_mkAppN (CL_ClassGen_motVar g t)
           (idx ++ [CL_Expr_mkAppN (CL_List_getD fvs i CL_instInhabitedExpr) xs])))) xx) = SOME b ==>
    (case CL_ClassGen_ihParts g t tele
         (CL_List_getD (MAP (CL_Expr_shiftFrom p) ws) i CL_instInhabitedExpr) (d+1) of
       NONE => NONE
     | SOME xx => (\(xs,idx). SOME (CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) (d+1)
         (CL_Expr_mkAppN (CL_ClassGen_motVar g t)
           (idx ++ [CL_Expr_mkAppN (CL_List_getD (MAP (CL_Expr_shiftFrom p) fvs) i CL_instInhabitedExpr) xs])))) xx) =
    SOME (CL_Expr_shiftFrom p b)
Proof
  rpt gen_tac >>
  Cases_on `CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr) d` >>
  simp [] >> PairCases_on `x` >> strip_tac >> gvs [] >>
  `CL_ClassGen_ihParts g t tele (CL_Expr_shiftFrom p (CL_List_getD ws i CL_instInhabitedExpr)) (d+1) =
     SOME (MAP (CL_Expr_shiftFrom p) x0, MAP (CL_Expr_shiftFrom p) x1)` by
     metis_tac [CL_ClassGen_ihParts_shiftFrom] >>
  `?leaf. CL_openPisAtFvars tele (CL_List_getD ws i CL_instInhabitedExpr) d = SOME (x0,leaf)` by
    (qpat_x_assum `CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr) d = _` mp_tac >>
     simp [CL_ClassGen_ihParts_def] >>
     Cases_on `CL_openPisAtFvars tele (CL_List_getD ws i CL_instInhabitedExpr) d` >>
     simp [] >> PairCases_on `x` >> simp []) >>
  drule_all minor_open_binders_shift >> strip_tac >>
  simp [CL_shiftFrom_getD, CL_closeTelescope_shiftFrom, CL_Expr_shiftFrom_mkAppN]
QED

(* Lean: ConLeche.ClassGen.minorTy_shiftFrom  Verify_Inductives_GenDepth.lean:160 *)
Theorem CL_ClassGen_minorTy_shiftFrom:
  !(g:CL_ClassGen) (c:num) (x:CL_ClassCtor) (p:num) (d:num).
    p <= d ==>
    CL_Expr_fvarsBelow p x.tyD ==>
    CL_Expr_fvarsBelow p x.tyN ==>
    (!(e:CL_Expr). MEM e (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ==> CL_Expr_fvarsBelow p e) ==>
    (!(t:num).
       t = c \/ (?(i:num) (tele:num). MEM (i, (t, tele)) (CL_ClassCtor_recs x)) ==>
       g.nP +
         CL_Option_getD (CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t) 0 <
         p) ==>
    (!(TT:CL_Expr).
       CL_ClassGen_minorTy g c x d = SOME TT ==>
       CL_ClassGen_minorTy g c x (d + 1) = SOME (CL_Expr_shiftFrom p TT))
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >>
  simp [CL_ClassGen_minorTy_def, GSYM CL_ClassCtor_recs_def] >>
  Cases_on `CL_openPisAtFvars x.nF x.tyD d` >> simp [] >>
  PairCases_on `x'` >> rename1 `CL_openPisAtFvars _ _ _ = SOME (fvs,res)` >>
  Cases_on `CL_targetPiDomsWith fvs x.tyN` >> simp [] >>
  rename1 `CL_targetPiDomsWith fvs x.tyN = SOME ws` >>
  `CL_openPisAtFvars x.nF x.tyD (d+1) = SOME (MAP (CL_Expr_shiftFrom p) fvs, CL_Expr_shiftFrom p res)` by
    metis_tac [CL_openPisAtFvars_shiftFrom, CL_Expr_shiftFrom_eq_self] >>
  `CL_targetPiDomsWith (MAP (CL_Expr_shiftFrom p) fvs) x.tyN = SOME (MAP (CL_Expr_shiftFrom p) ws)` by
    metis_tac [CL_targetPiDomsWith_shiftFrom, CL_Expr_shiftFrom_eq_self] >>
  simp [] >>
  `!t. (t = c \/ ?i tele. MEM (i,(t,tele)) (CL_ClassCtor_recs x)) ==>
       CL_Expr_shiftFrom p (CL_ClassGen_motVar g t) = CL_ClassGen_motVar g t` by
    (simp [CL_ClassGen_motVar_def, CL_ClassGen_slotVar_def] >> metis_tac [CL_shiftFrom_fvar_lt]) >>
  qmatch_goalsub_abbrev_tac `CL_List_mapM_opt ff (COUNT_LIST _)` >>
  Cases_on `CL_List_mapM_opt ff (COUNT_LIST (LENGTH (CL_ClassCtor_recs x)))` >> simp [] >>
  rename1 `CL_List_mapM_opt ff _ = SOME ihs` >> strip_tac >> gvs [] >>
  qmatch_goalsub_abbrev_tac `CL_List_mapM_opt shifted (COUNT_LIST _)` >>
  `CL_List_mapM_opt shifted (COUNT_LIST (LENGTH (CL_ClassCtor_recs x))) = SOME (MAP (CL_Expr_shiftFrom p) ihs)` by
    (irule CL_option_mapM_rel >> qexists_tac `ff` >> simp [MEM_COUNT_LIST] >>
     rpt strip_tac >>
     Cases_on `CL_List_getD (CL_ClassCtor_recs x) a (0,(0,0))` >> PairCases_on `r` >>
     rename1 `CL_List_getD (CL_ClassCtor_recs x) a _ = (i,t,tele)` >>
     `MEM (i,(t,tele)) (CL_ClassCtor_recs x)` by
       (qpat_x_assum `CL_List_getD _ _ _ = _` mp_tac >>
        simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >> metis_tac [MEM_EL]) >>
     `CL_Expr_shiftFrom p (CL_ClassGen_motVar g t) = CL_ClassGen_motVar g t` by metis_tac [] >>
     fs [Abbr `ff`, Abbr `shifted`] >>
     `p <= a + (d + x.nF)` by decide_tac >>
     `a + (d + (x.nF + 1)) = (a + (d + x.nF)) + 1` by decide_tac >>
     pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
     qspecl_then [`g`,`p`,`t`,`tele`,`i`,`a + (d + x.nF)`,`ws`,`fvs`,`b`] mp_tac minor_ih_shift >>
     asm_rewrite_tac []) >>
  `MAP (CL_ClassGen_binder g) (MAP (CL_Expr_shiftFrom p) fvs) =
   MAP (CL_Expr_shiftFrom p) (MAP (CL_ClassGen_binder g) fvs)` by metis_tac [minor_open_binders_shift] >>
  `MAP (CL_Expr_shiftFrom p) (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds =
   (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds` by
    (CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >> irule MAP_CONG >>
     simp [CL_Expr_shiftFrom_eq_self]) >>
  simp [CL_closeTelescope_shiftFrom, CL_Expr_shiftFrom_mkAppN, CL_Expr_getAppArgs_shiftFrom,
        MAP_DROP, CL_Expr_shiftFrom_def]
QED
