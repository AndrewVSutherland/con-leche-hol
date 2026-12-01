Theory Frag_IotaRead_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5
  Frag_Sound_6 Frag_Sound_7 Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13
  Frag_Sound_14 Frag_Sound_15 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3 Frag_IndRec_1
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_IotaRead_1

(* Lean: Fragment.getElem?_mid  IotaRead.lean:140 *)
Theorem getElemQ_mid:
  !L1 LL L2 j. j < LENGTH LL ==> oEL (LENGTH L1 + j) ((L1 ++ LL) ++ L2) = oEL j LL
Proof
  rpt strip_tac >>
  `LENGTH L1 + j < LENGTH (L1 ++ LL)` by (simp[] >> decide_tac) >>
  `LENGTH L1 + j < LENGTH ((L1 ++ LL) ++ L2)` by (simp[] >> decide_tac) >>
  `LENGTH L1 <= LENGTH L1 + j` by decide_tac >>
  simp[oEL_THM, EL_APPEND1, EL_APPEND2]
QED

(* Lean: Fragment.filter_range_interval  IotaRead.lean:146 *)
Theorem filter_range_interval:
  !p a n e. (!q. q < a ==> ~p q) ==> (!j. j < n ==> p (a + j)) ==>
    (!j. j < e ==> ~p (a + n + j)) ==>
    FILTER p (COUNT_LIST (a + n + e)) = MAP (\x. a + x) (COUNT_LIST n)
Proof
  rpt strip_tac >>
  qspecl_then [`a + n`, `e`] SUBST1_TAC COUNT_LIST_ADD >>
  qspecl_then [`a`, `n`] SUBST1_TAC COUNT_LIST_ADD >>
  simp[FILTER_APPEND, ADD_COMM] >>
  `FILTER p (COUNT_LIST a) = []` by simp[FILTER_EQ_NIL, EVERY_MEM, MEM_COUNT_LIST] >>
  `FILTER p (MAP (\x. a + x) (COUNT_LIST n)) = MAP (\x. a + x) (COUNT_LIST n)` by
    (simp[FILTER_EQ_ID, EVERY_MAP, EVERY_MEM, MEM_COUNT_LIST] >> rpt strip_tac >>
     fs[AC ADD_ASSOC ADD_COMM]) >>
  `FILTER p (MAP (\x. a + (n + x)) (COUNT_LIST e)) = []` by
    (simp[FILTER_EQ_NIL, EVERY_MAP, EVERY_MEM, MEM_COUNT_LIST] >> gen_tac >> disch_tac >>
     qpat_x_assum `!j. j < e ==> ~p (a + n + j)` (qspec_then `x` mp_tac) >> PURE_REWRITE_TAC [ADD_ASSOC] >> simp[]) >>
  simp[]
QED

(* Lean: Fragment.Level.ofNat  IotaRead.lean:160 *)
Definition Level_ofNat_def:
  Level_ofNat 0 = Level_zero /\
  Level_ofNat (SUC k) = Level_succ (Level_ofNat k)
End

(* Lean: Fragment.Level.eval_ofNat  IotaRead.lean:165 *)
Theorem Level_eval_ofNat:
  !phi k. Level_eval phi (Level_ofNat k) = k
Proof
  gen_tac >> Induct >> simp[Level_ofNat_def, Level_eval_def, ADD1]
QED

(* Lean: Fragment.Level.map_eval_ofNat  IotaRead.lean:169 *)
Theorem Level_map_eval_ofNat:
  !phi vals. MAP (Level_eval phi) (MAP Level_ofNat vals) = vals
Proof
  gen_tac >> Induct >> simp[Level_eval_ofNat]
QED

(* Lean: Fragment.Level.substVal_ofNat  IotaRead.lean:173 *)
Theorem Level_substVal_ofNat:
  !ps vals. LENGTH vals = LENGTH ps ==>
    Level_substVal (valOf ps vals) ps (MAP Level_ofNat vals) = valOf ps vals
Proof
  rpt strip_tac >> rw[FUN_EQ_THM] >> Cases_on `MEM x ps`
  >- (sym_tac >>
      mp_tac (Q.SPECL [`valOf ps vals`, `ps`, `MAP Level_ofNat vals`] valOf_map_eval) >>
      simp[Level_map_eval_ofNat]) >>
  simp[Level_substVal_def, Level_lookupLevel_def, lookup_zip_none, Level_eval_def]
QED

(* Lean: Fragment.IndSpec.recCtx_reverse  IotaRead.lean:192 *)
Theorem IndSpec_recCtx_reverse:
  !SS. REVERSE (IndSpec_recCtx SS) =
    ((REVERSE SS.toIndBase.params ++ [IndSpec_motiveTy SS]) ++
     MAP (\j. IndSpec_minorTy SS
       (List_getD SS.toIndBase.ctors j <| name := ""; fields := []; idx := [] |>) j)
       (COUNT_LIST (IndSpec_n SS))) ++
    (REVERSE (IndSpec_indicesAt SS (IndSpec_n SS + 1)) ++ [IndSpec_famVars SS (IndSpec_n SS + 1)])
Proof
  simp[IndSpec_recCtx_def, IndSpec_minorsCtx_def, REVERSE_APPEND, APPEND_ASSOC]
QED

(* Lean: Fragment.IndSpec.recCtx_reverse_minor  IotaRead.lean:200 *)
Theorem IndSpec_recCtx_reverse_minor:
  !SS j. j < IndSpec_n SS ==>
    oEL (IndSpec_nP SS + 1 + j) (REVERSE (IndSpec_recCtx SS)) =
    SOME (IndSpec_minorTy SS
      (List_getD SS.toIndBase.ctors j <| name := ""; fields := []; idx := [] |>) j)
Proof
  rpt strip_tac >> PURE_REWRITE_TAC [IndSpec_recCtx_reverse] >>
  `IndSpec_nP SS + 1 = LENGTH (REVERSE SS.toIndBase.params ++ [IndSpec_motiveTy SS])` by
    simp[IndSpec_nP_def] >>
  pop_assum SUBST1_TAC >>
  asm_simp_tac bool_ss [getElemQ_mid, LENGTH_MAP, LENGTH_COUNT_LIST] >>
  simp[oEL_THM, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST]
QED

(* Lean: Fragment.IndSpec.minorTy_shape  IotaRead.lean:208 *)
Theorem IndSpec_minorTy_shape:
  !SS c j. IndSpec_minorTy SS c j =
    Expr_mkPis (IndSpec_fieldCtxAt SS c (j + 1))
      (Expr_mkPis (IndSpec_ihCtx c j)
        (Expr_mkAppN (Expr_bvar (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + j))
          (MAP (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields) (LENGTH (CtorSpec_recFields c)) (j + 1) 0) c.idx ++
            [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
              (Expr_varsAt (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + j + 1) (IndSpec_nP SS) ++
               Expr_varsAt (LENGTH (CtorSpec_recFields c)) (LENGTH c.fields))])))
Proof
  simp[IndSpec_minorTy_def, Expr_mkPis_append]
QED

(* Lean: Fragment.IndSpec.length_ihCtx  IotaRead.lean:219 *)
Theorem IndSpec_length_ihCtx:
  !c j. LENGTH (IndSpec_ihCtx c j) = LENGTH (CtorSpec_recFields c)
Proof
  simp[IndSpec_ihCtx_def]
QED

(* Lean: Fragment.IndSpec.motivePos_recType  IotaRead.lean:223 *)
Theorem IndSpec_motivePos_recType:
  !SS. Expr_motivePos (IndSpec_recType SS) = SOME (IndSpec_nP SS)
Proof
  simp[IndSpec_recType_eq, Expr_motivePos_def, Expr_piConcl_mkPis, Expr_piCount_mkPis,
       Expr_piConcl_mkAppN_bvar, Expr_piCount_mkAppN_bvar, Expr_headVarQ_mkAppN_bvar,
       IndSpec_length_recCtx] >> decide_tac
QED

(* Lean: Fragment.IndSpec.minorsOf_recType  IotaRead.lean:233 *)
Theorem IndSpec_minorsOf_recType:
  !SS. minorsOf (IndSpec_recType SS) (IndSpec_nP SS + 1 + IndSpec_n SS) (IndSpec_nP SS) =
    MAP (\x. IndSpec_nP SS + 1 + x) (COUNT_LIST (IndSpec_n SS))
Proof
  gen_tac >> PURE_REWRITE_TAC [minorsOf_def] >>
  qmatch_goalsub_abbrev_tac `FILTER p _` >>
  mp_tac (Q.SPECL [`p`, `IndSpec_nP SS + 1`, `IndSpec_n SS`, `0`] filter_range_interval) >>
  simp[] >> impl_tac
  >- (unabbrev_all_tac >> gen_tac >> strip_tac >> `~(IndSpec_nP SS < q)` by decide_tac >> simp[]) >>
  disch_then irule >> unabbrev_all_tac >> rpt strip_tac >>
  `IndSpec_nP SS + 1 + j < LENGTH (IndSpec_recCtx SS)` by
    (simp[IndSpec_length_recCtx] >> decide_tac) >>
  `j + (IndSpec_nP SS + 1) = IndSpec_nP SS + 1 + j` by decide_tac >>
  pop_assum SUBST1_TAC >>
  asm_simp_tac bool_ss [option_case_def, IndSpec_recType_eq, Expr_piDomQ_mkPis_lt, IndSpec_recCtx_reverse_minor,
       IndSpec_minorTy_shape, Expr_piConcl_mkPis, Expr_piCount_mkPis,
       Expr_piConcl_mkAppN_bvar, Expr_piCount_mkAppN_bvar, Expr_headVarQ_mkAppN_bvar,
       IndSpec_length_ihCtx, IndSpec_length_fieldCtxAt] >> simp[] >> decide_tac
QED
